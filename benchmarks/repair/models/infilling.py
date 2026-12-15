import math
import time

import torch
from beartype import beartype
from jaxtyping import Float, Int, jaxtyped
from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer

from data.schemas import RepairCase
from evaluation.schemas import (
    LoadedModel,
    RepairResult,
    SamplingConfig,
    model_spec,
)
from models.attention import InfillingAttention
from models.prompting import template_tokens


def load_model(config: SamplingConfig) -> LoadedModel:
    spec = model_spec(config.model)
    if config.model == "illada":
        model = AutoModel.from_pretrained(
            spec.repository,
            trust_remote_code=True,
            torch_dtype=torch.bfloat16,
            attn_implementation="sdpa",
        )
        model = model.to("cuda").eval()
        for layer in model.model.layers:
            layer.self_attn = InfillingAttention(layer.self_attn)
    else:
        model = (
            AutoModelForCausalLM.from_pretrained(
                spec.repository,
                trust_remote_code=True,
                torch_dtype=torch.bfloat16,
                attn_implementation="flex_attention",
            )
            .to("cuda")
            .eval()
        )
    tokenizer = AutoTokenizer.from_pretrained(spec.repository, trust_remote_code=True)
    return LoadedModel(model=model, tokenizer=tokenizer, spec=spec)


@jaxtyped(typechecker=beartype)
def masked_predictions(
    loaded: LoadedModel,
    tokens: Int[torch.Tensor, "1 sequence"],
    start: int,
    stop: int,
    chunk_size: int,
) -> tuple[
    Int[torch.Tensor, " active"],
    Int[torch.Tensor, " active"],
    Float[torch.Tensor, " active"],
]:
    positions = (
        torch.nonzero(tokens[0, start:stop] == loaded.spec.mask_id).flatten() + start
    )
    assert positions.numel() > 0
    hidden_states = loaded.model.base_model(
        input_ids=tokens, use_cache=False, return_dict=True
    ).last_hidden_state
    output_head = loaded.model.get_output_embeddings()
    assert output_head is not None
    predictions = torch.empty(positions.numel(), dtype=torch.long, device=tokens.device)
    confidence = torch.empty(
        positions.numel(), dtype=torch.float32, device=tokens.device
    )
    for offset in range(0, positions.numel(), chunk_size):
        limit = min(offset + chunk_size, positions.numel())
        logits = output_head(hidden_states[0, positions[offset:limit]]).float()
        logits[:, loaded.spec.mask_id] = -torch.inf
        maximum, predicted = logits.max(dim=-1)
        predictions[offset:limit] = predicted
        confidence[offset:limit] = (maximum - torch.logsumexp(logits, dim=-1)).exp()
        del logits
    return positions, predictions, confidence


@jaxtyped(typechecker=beartype)
def denoise(
    loaded: LoadedModel,
    tokens: Int[torch.Tensor, "1 sequence"],
    start: int,
    stop: int,
    steps: int,
    chunk_size: int,
) -> tuple[torch.Tensor, list[int]]:
    committed = []
    iterations = min(steps, stop - start)
    with torch.inference_mode():
        for step in range(iterations):
            count = int((tokens[0, start:stop] == loaded.spec.mask_id).sum().item())
            if count == 0:
                break
            if step % 16 == 0:
                print(
                    f"Denoising {stop - start} positions: pass {step + 1}/{iterations}, {count} masked",
                    flush=True,
                )
            positions, predictions, confidence = masked_predictions(
                loaded, tokens, start, stop, chunk_size
            )
            transfer = min(count, math.ceil(count / (iterations - step)))
            selected = confidence.topk(transfer).indices
            tokens[0, positions[selected]] = predictions[selected]
            committed.append(transfer)
    return tokens[:, start:stop], committed


def repair(
    loaded: LoadedModel, case: RepairCase, system: str, config: SamplingConfig
) -> RepairResult:
    torch.manual_seed(config.seed)
    template = template_tokens(loaded.tokenizer, loaded.spec, case, system, config)
    tokens = torch.tensor([template.token_ids], dtype=torch.long, device="cuda")
    torch.cuda.reset_peak_memory_stats()
    torch.cuda.synchronize()
    begin = time.perf_counter()
    reasoning, reasoning_committed = denoise(
        loaded,
        tokens,
        template.reasoning_start,
        template.reasoning_stop,
        template.reasoning_steps,
        config.logit_chunk_size,
    )
    span, proof_committed = denoise(
        loaded,
        tokens,
        template.proof_start,
        template.proof_stop,
        template.proof_steps,
        config.logit_chunk_size,
    )
    torch.cuda.synchronize()
    elapsed = time.perf_counter() - begin
    raw = loaded.tokenizer.decode(span[0].tolist(), skip_special_tokens=False)
    replacement = raw.split("</proof>", 1)[0]
    if loaded.tokenizer.eos_token is not None:
        replacement = replacement.split(loaded.tokenizer.eos_token, 1)[0]
    replacement = replacement.strip()
    return RepairResult(
        id=case.id,
        model=loaded.spec.repository,
        replacement=replacement,
        raw_span=raw,
        reasoning_span=loaded.tokenizer.decode(
            reasoning[0].tolist(), skip_special_tokens=False
        ),
        reasoning_tokens=template.reasoning_stop - template.reasoning_start,
        sequence_length=len(template.token_ids),
        context_limit=template.context_limit,
        prompt_tokens=template.prompt_tokens,
        reasoning_forward_passes=len(reasoning_committed),
        proof_forward_passes=len(proof_committed),
        elapsed_seconds=elapsed,
        forward_passes=len(reasoning_committed) + len(proof_committed),
        committed_tokens=reasoning_committed + proof_committed,
        attention=loaded.spec.attention,
        mask_tokens=template.proof_stop - template.proof_start,
        seed=config.seed,
        gpu=torch.cuda.get_device_name(),
        peak_memory_gib=torch.cuda.max_memory_allocated() / 1024**3,
    )
