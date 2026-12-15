import argparse
from pathlib import Path

import torch
from transformers import AutoConfig, AutoModel, AutoModelForCausalLM, AutoTokenizer

from data.schemas import RepairCase
from evaluation.schemas import SamplingConfig, model_spec
from models.prompting import template_tokens


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", choices=["illada", "llada21"], required=True)
    arguments = parser.parse_args()
    sampling = SamplingConfig(
        model=arguments.model, output=Path("results/preflight.jsonl")
    )
    spec = model_spec(sampling.model)
    config = AutoConfig.from_pretrained(spec.repository, trust_remote_code=True)
    tokenizer = AutoTokenizer.from_pretrained(spec.repository, trust_remote_code=True)
    system = sampling.prompt.read_text()
    cases = [
        RepairCase.model_validate_json(line)
        for line in sampling.cases.read_text().splitlines()
        if line.strip()
    ]
    assert cases
    maximum_length = 0
    for case in cases:
        template = template_tokens(tokenizer, spec, case, system, sampling)
        assert template.proof_stop > template.proof_start
        assert template.reasoning_stop > template.reasoning_start
        assert len(template.token_ids) <= config.max_position_embeddings
        assert max(template.token_ids) < config.vocab_size
        maximum_length = max(maximum_length, len(template.token_ids))
    with torch.device("meta"):
        factory = AutoModel if sampling.model == "illada" else AutoModelForCausalLM
        model = factory.from_config(
            config, trust_remote_code=True, attn_implementation="sdpa"
        )
    print(
        f"{type(model).__name__}: constructed; all {len(cases)} prompts rendered "
        f"(maximum {maximum_length} tokens, mask {tokenizer.decode([spec.mask_id])!r})",
        flush=True,
    )


if __name__ == "__main__":
    main()
