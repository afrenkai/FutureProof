import argparse
import json
from pathlib import Path
from time import perf_counter

import torch
from transformers import AutoProcessor, DiffusionGemmaForBlockDiffusion, set_seed


@torch.inference_mode()
def generate(requests: Path, output: Path, batch_size: int, checkpoint: str) -> None:
    set_seed(1729)
    device = "cuda:0" if torch.cuda.is_available() else "cpu"
    processor = AutoProcessor.from_pretrained(checkpoint)
    processor.tokenizer.padding_side = "left"
    model = DiffusionGemmaForBlockDiffusion.from_pretrained(
        checkpoint, device_map=device, dtype=torch.bfloat16
    ).eval()
    rows = [json.loads(line) for line in requests.read_text().splitlines()]
    print(device, model.config.name_or_path, flush=True)
    with output.open("x") as stream:
        for start in range(0, len(rows), batch_size):
            batch = rows[start : start + batch_size]
            messages = [
                [{"role": "user", "content": [{"type": "text", "text": row["prompt"]}]}]
                for row in batch
            ]
            began = perf_counter()
            inputs = processor.apply_chat_template(
                messages,
                tokenize=True,
                processor_kwargs={"padding": True},
                return_dict=True,
                return_tensors="pt",
                add_generation_prompt=True,
            ).to(model.device)
            generated = model.generate(**inputs, max_new_tokens=256)
            completions = processor.batch_decode(
                generated.sequences[:, inputs["input_ids"].shape[1] :],
                skip_special_tokens=True,
            )
            elapsed = perf_counter() - began
            for index, row in enumerate(batch):
                result = {
                    "id": row["id"],
                    "text": completions[index],
                    "batch": start,
                    "batch_seconds": elapsed,
                }
                stream.write(json.dumps(result) + "\n")
            stream.flush()
            print(start, elapsed, completions[0][:180], flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--requests", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--checkpoint", default="google/diffusiongemma-26B-A4B-it")
    generate(**vars(parser.parse_args()))


if __name__ == "__main__":
    main()
