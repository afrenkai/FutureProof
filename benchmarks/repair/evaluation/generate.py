import argparse
from pathlib import Path

from data.schemas import RepairCase
from evaluation.schemas import ContextProfile, SamplingConfig
from models.infilling import load_model, repair


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", choices=["illada", "llada21"], required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cases", type=Path, default=Path("cases.jsonl"))
    parser.add_argument("--mask-tokens", type=int)
    parser.add_argument("--steps", type=int)
    parser.add_argument("--reasoning-tokens", type=int)
    parser.add_argument("--reasoning-steps", type=int)
    parser.add_argument("--max-seq-len", type=int)
    parser.add_argument("--context-profile", type=Path)
    parser.add_argument("--tokens-per-step", type=int, default=8)
    parser.add_argument("--logit-chunk-size", type=int, default=128)
    arguments = parser.parse_args()
    config = SamplingConfig.model_validate(vars(arguments))
    if config.context_profile is not None:
        profile = ContextProfile.model_validate_json(config.context_profile.read_text())
        if profile.model != config.model or profile.selected_context_limit is None:
            raise ValueError(
                "Context profile must contain a fitting measurement for this model"
            )
        limit = min(
            config.max_seq_len or profile.selected_context_limit,
            profile.selected_context_limit,
        )
        config = config.model_copy(update={"max_seq_len": limit})
    cases = [
        RepairCase.model_validate_json(line)
        for line in config.cases.read_text().splitlines()
        if line.strip()
    ]
    config.output.parent.mkdir(parents=True, exist_ok=True)
    if not cases:
        config.output.write_text("")
        return
    system = config.prompt.read_text()
    loaded = load_model(config)
    with config.output.open("w") as output:
        for case in cases:
            print(f"repairing {case.id}", flush=True)
            result = repair(loaded, case, system, config)
            output.write(result.model_dump_json() + "\n")
            output.flush()
            print(
                f"{case.id}: {result.replacement!r} ({result.elapsed_seconds:.2f}s)",
                flush=True,
            )


if __name__ == "__main__":
    main()
