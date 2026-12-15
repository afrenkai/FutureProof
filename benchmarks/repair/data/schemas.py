from typing import Literal

from pydantic import BaseModel, Field, JsonValue


class LocalFact(BaseModel):
    name: str
    type: str
    node: int | None = None
    is_recursive: bool = Field(default=False, alias="isRecursive")


class RepairCheck(BaseModel):
    case_index: int = Field(alias="caseIndex")
    prerequisites: list[int] = Field(default_factory=list)
    goal: str
    status: Literal["open", "failed", "waiting", "checked"]
    context: list[LocalFact]
    waiting_on: list[int] = Field(default_factory=list, alias="waitingOn")
    diagnostic: dict[str, JsonValue] | None = None


class RepairNode(BaseModel):
    index: int
    name: str
    path: list[int]
    goal: str
    status: Literal["open", "failed", "waiting", "checked"]
    context: list[LocalFact]
    waiting_on: list[int] = Field(default_factory=list, alias="waitingOn")
    diagnostic: dict[str, JsonValue] | None = None
    checks: list[RepairCheck] = Field(default_factory=list)
    repair_kind: str | None = Field(default=None, alias="repairKind")


class ProofDraft(BaseModel):
    name: str
    goal: str
    complete: bool
    declaration_kind: str = Field(default="theorem", alias="declarationKind")
    nodes: list[RepairNode]
    is_local: bool = Field(default=False, alias="isLocal")


class RepairCase(BaseModel):
    id: str
    prefix: str
    suffix: str
    broken: str
    diagnostics: str = ""
    replacement_kind: Literal["recipe", "replacements"] = "recipe"
    draft: ProofDraft | None = None
    audit: str | None = None
