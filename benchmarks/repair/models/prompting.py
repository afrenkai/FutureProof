import math

from transformers import PreTrainedTokenizerBase

from data.prompts import repair_request
from data.schemas import RepairCase
from evaluation.schemas import ModelSpec, RepairTemplate, SamplingConfig


def template_tokens(
    tokenizer: PreTrainedTokenizerBase,
    spec: ModelSpec,
    case: RepairCase,
    system: str,
    config: SamplingConfig,
) -> RepairTemplate:
    request = repair_request(case)
    if spec.supports_system_role:
        messages = [
            {"role": "system", "content": system},
            {"role": "user", "content": request},
        ]
    else:
        messages = [{"role": "user", "content": system + "\n\n" + request}]
    rendered = tokenizer.apply_chat_template(
        messages, tokenize=False, add_generation_prompt=True
    )
    prefix = tokenizer.encode(rendered + "<reasoning>\n", add_special_tokens=False)
    middle = tokenizer.encode("\n</reasoning>\n<proof>\n", add_special_tokens=False)
    suffix = tokenizer.encode("\n</proof>", add_special_tokens=False)
    context_limit = config.max_seq_len or spec.context_length
    if context_limit > spec.context_length:
        raise ValueError(
            f"Requested {context_limit} tokens; {spec.repository} supports {spec.context_length}"
        )
    prompt_tokens = len(prefix) + len(middle) + len(suffix)
    proof_tokens = config.mask_tokens or spec.default_proof_tokens
    reasoning_room = context_limit - prompt_tokens - proof_tokens
    if reasoning_room < 1:
        raise ValueError(
            f"Fixed prompt ({prompt_tokens}) and proof budget ({proof_tokens}) exceed context ({context_limit})"
        )
    reasoning_tokens = min(
        config.reasoning_tokens or spec.default_reasoning_tokens, reasoning_room
    )
    token_ids = (
        prefix
        + [spec.mask_id] * reasoning_tokens
        + middle
        + [spec.mask_id] * proof_tokens
        + suffix
    )
    reasoning_start = len(prefix)
    reasoning_stop = reasoning_start + reasoning_tokens
    proof_start = reasoning_stop + len(middle)
    proof_stop = proof_start + proof_tokens
    return RepairTemplate(
        token_ids=token_ids,
        reasoning_start=reasoning_start,
        reasoning_stop=reasoning_stop,
        proof_start=proof_start,
        proof_stop=proof_stop,
        context_limit=context_limit,
        prompt_tokens=prompt_tokens,
        reasoning_steps=config.reasoning_steps
        or math.ceil(reasoning_tokens / config.tokens_per_step),
        proof_steps=config.steps or math.ceil(proof_tokens / config.tokens_per_step),
    )
