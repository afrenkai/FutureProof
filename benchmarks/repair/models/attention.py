import torch
from beartype import beartype
from einops import rearrange
from flash_attn import flash_attn_func
from jaxtyping import Float, jaxtyped

from evaluation.schemas import AttentionSource


class InfillingAttention(torch.nn.Module):
    def __init__(self, source: AttentionSource) -> None:
        super().__init__()
        self.q_proj = source.q_proj
        self.k_proj = source.k_proj
        self.v_proj = source.v_proj
        self.o_proj = source.o_proj
        self.resid_dropout = source.resid_dropout
        self.num_heads = source.num_heads
        self.key_value_heads = source.num_key_value_heads
        self.head_dim = source.head_dim

    @jaxtyped(typechecker=beartype)
    def forward(
        self,
        hidden_states: Float[torch.Tensor, "batch sequence hidden"],
        attention_mask: torch.Tensor | None = None,
        output_attentions: bool = False,
        position_embeddings: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, None]:
        assert attention_mask is None and not output_attentions
        assert position_embeddings is not None
        cosine, sine = position_embeddings
        cosine = rearrange(cosine, "batch sequence width -> batch sequence 1 width")
        sine = rearrange(sine, "batch sequence width -> batch sequence 1 width")
        query = rearrange(
            self.q_proj(hidden_states),
            "batch sequence (heads width) -> batch sequence heads width",
            heads=self.num_heads,
        )
        key = rearrange(
            self.k_proj(hidden_states),
            "batch sequence (heads width) -> batch sequence heads width",
            heads=self.key_value_heads,
        )
        value = rearrange(
            self.v_proj(hidden_states),
            "batch sequence (heads width) -> batch sequence heads width",
            heads=self.key_value_heads,
        )
        query_first, query_second = query.chunk(2, dim=-1)
        key_first, key_second = key.chunk(2, dim=-1)
        query = query * cosine + torch.cat((-query_second, query_first), dim=-1) * sine
        key = key * cosine + torch.cat((-key_second, key_first), dim=-1) * sine
        attended = flash_attn_func(query, key, value, dropout_p=0.0, causal=False)
        attended = rearrange(
            attended, "batch sequence heads width -> batch sequence (heads width)"
        )
        return self.resid_dropout(self.o_proj(attended)), None
