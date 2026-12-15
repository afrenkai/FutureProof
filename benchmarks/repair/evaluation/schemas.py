from pathlib import Path
from typing import Literal, Protocol

import torch
from pydantic import BaseModel, Field
from transformers import PreTrainedModel, PreTrainedTokenizerBase

ModelName = Literal["illada", "llada21"]


class SamplingConfig(BaseModel):
    model: ModelName
    mask_tokens: int | None = Field(default=None, ge=1)
    steps: int | None = Field(default=None, ge=1)
    reasoning_tokens: int | None = Field(default=None, ge=1)
    reasoning_steps: int | None = Field(default=None, ge=1)
    max_seq_len: int | None = Field(default=None, ge=1)
    context_profile: Path | None = None
    tokens_per_step: int = Field(default=8, ge=1)
    logit_chunk_size: int = Field(default=128, ge=1)
    seed: int = 0
    cases: Path = Path("cases.jsonl")
    output: Path
    prompt: Path = Path("system.txt")


class RepairTemplate(BaseModel):
    token_ids: list[int]
    reasoning_start: int
    reasoning_stop: int
    proof_start: int
    proof_stop: int
    context_limit: int
    prompt_tokens: int
    reasoning_steps: int
    proof_steps: int


class ModelSpec(BaseModel):
    repository: str
    mask_id: int
    context_length: int
    attention: Literal["fa2", "flex"]
    supports_system_role: bool
    default_reasoning_tokens: int
    default_proof_tokens: int


class LoadedModel(BaseModel):
    model_config = {"arbitrary_types_allowed": True}
    model: PreTrainedModel
    tokenizer: PreTrainedTokenizerBase
    spec: ModelSpec


class RepairResult(BaseModel):
    id: str
    model: str
    replacement: str
    raw_span: str
    sequence_length: int
    context_limit: int
    prompt_tokens: int
    reasoning_span: str
    reasoning_tokens: int
    reasoning_forward_passes: int
    proof_forward_passes: int
    elapsed_seconds: float
    forward_passes: int
    committed_tokens: list[int]
    attention: str
    mask_tokens: int
    seed: int
    gpu: str
    peak_memory_gib: float


class AttentionSource(Protocol):
    q_proj: torch.nn.Linear
    k_proj: torch.nn.Linear
    v_proj: torch.nn.Linear
    o_proj: torch.nn.Linear
    resid_dropout: torch.nn.Module
    num_heads: int
    num_key_value_heads: int
    head_dim: int


def model_spec(name: ModelName) -> ModelSpec:
    if name == "illada":
        return ModelSpec(
            repository="GSAI-ML/iLLaDA-8B-Instruct",
            mask_id=5,
            context_length=8192,
            attention="fa2",
            supports_system_role=False,
            default_reasoning_tokens=4096,
            default_proof_tokens=1024,
        )
    return ModelSpec(
        repository="inclusionAI/LLaDA2.1-mini",
        mask_id=156895,
        context_length=32768,
        attention="flex",
        supports_system_role=True,
        default_reasoning_tokens=32768,
        default_proof_tokens=2048,
    )


class ContextMeasurement(BaseModel):
    sequence_length: int
    status: Literal["fit", "headroom", "oom"]
    forward_seconds: list[float]
    peak_allocated_gib: float
    peak_reserved_gib: float
    free_gib: float
    total_gib: float


class ContextProfile(BaseModel):
    model: ModelName
    gpu: str
    native_context_limit: int
    selected_context_limit: int | None
    headroom_gib: float
    measurements: list[ContextMeasurement]
