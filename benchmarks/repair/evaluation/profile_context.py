import argparse
import time
from pathlib import Path

import torch

from data.schemas import RepairCase
from evaluation.schemas import (
    ContextMeasurement,
    ContextProfile,
    LoadedModel,
    SamplingConfig,
)
from models.infilling import load_model, masked_predictions
from models.prompting import template_tokens


def measure_context(
    loaded: LoadedModel,
    case: RepairCase,
    system: str,
    config: SamplingConfig,
    headroom_gib: float,
    passes: int,
) -> ContextMeasurement:
    template = template_tokens(loaded.tokenizer, loaded.spec, case, system, config)
    tokens = torch.tensor([template.token_ids], dtype=torch.long, device="cuda")
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats()
    timings: list[float] = []
    status = "fit"
    try:
        with torch.inference_mode():
            for iteration in range(passes):
                torch.cuda.synchronize()
                begin = time.perf_counter()
                positions, predictions, confidence = masked_predictions(
                    loaded,
                    tokens,
                    template.reasoning_start,
                    template.reasoning_stop,
                    config.logit_chunk_size,
                )
                assert positions.numel() == predictions.numel() == confidence.numel()
                assert bool(torch.isfinite(confidence).all())
                torch.cuda.synchronize()
                timings.append(time.perf_counter() - begin)
                print(
                    f"{len(template.token_ids)} tokens: pass {iteration + 1} {timings[-1]:.3f}s",
                    flush=True,
                )
                del positions, predictions, confidence
    except torch.OutOfMemoryError:
        status = "oom"
        torch.cuda.empty_cache()
    free_bytes, total_bytes = torch.cuda.mem_get_info()
    free_gib = free_bytes / 1024**3
    if status == "fit" and free_gib < headroom_gib:
        status = "headroom"
    return ContextMeasurement(
        sequence_length=len(template.token_ids),
        status=status,
        forward_seconds=timings,
        peak_allocated_gib=torch.cuda.max_memory_allocated() / 1024**3,
        peak_reserved_gib=torch.cuda.max_memory_reserved() / 1024**3,
        free_gib=free_gib,
        total_gib=total_bytes / 1024**3,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", choices=["illada", "llada21"], required=True)
    parser.add_argument("--lengths", type=int, nargs="+", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--headroom-gib", type=float, default=2.0)
    parser.add_argument("--passes", type=int, default=2)
    arguments = parser.parse_args()
    config = SamplingConfig(model=arguments.model, output=arguments.output)
    case = RepairCase.model_validate_json(config.cases.read_text().splitlines()[0])
    system = config.prompt.read_text()
    loaded = load_model(config)
    measurements: list[ContextMeasurement] = []
    for length in arguments.lengths:
        sampling = SamplingConfig.model_validate(
            {**config.model_dump(), "max_seq_len": length, "reasoning_tokens": length}
        )
        measurement = measure_context(
            loaded, case, system, sampling, arguments.headroom_gib, arguments.passes
        )
        measurements.append(measurement)
        print(measurement.model_dump_json(), flush=True)
    fitting = [
        measurement.sequence_length
        for measurement in measurements
        if measurement.status == "fit"
    ]
    profile = ContextProfile(
        model=config.model,
        gpu=torch.cuda.get_device_name(),
        native_context_limit=loaded.spec.context_length,
        selected_context_limit=max(fitting) if fitting else None,
        headroom_gib=arguments.headroom_gib,
        measurements=measurements,
    )
    config.output.parent.mkdir(parents=True, exist_ok=True)
    config.output.write_text(profile.model_dump_json(indent=2) + "\n")
    assert profile.selected_context_limit is not None


if __name__ == "__main__":
    main()
