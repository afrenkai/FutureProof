from typing import Literal

from pydantic import BaseModel, Field

SplitName = Literal["train", "val", "test"]
ErrorType = Literal["lme", "mlme", "tme", "thme"]


class PublishedProvenance(BaseModel):
    dataset: str
    revision: str
    revision_url: str = Field(alias="revisionUrl")
    card_url: str = Field(alias="cardUrl")
    license_declared: str = Field(alias="licenseDeclaredByDatasetCard")
    counts_declared: dict[str, int] = Field(alias="countsDeclaredByCard")


class AprilRecord(BaseModel):
    correct_proof: str
    incorrect_proof: str
    src_hash: str | None = None
    path: str | None = None
    source: str
    error_type: ErrorType
    split: SplitName


class PublishedFileAudit(BaseModel):
    rows: int = 0
    valid_records: int = 0
    invalid_records: int = 0
    label_mismatches: int = 0
    identical_pairs: int = 0
    split_counts: dict[str, int] = Field(default_factory=dict)
    error_type_counts: dict[str, int] = Field(default_factory=dict)
    validation_examples: list[str] = Field(default_factory=list)


class PublishedRowLocation(BaseModel):
    archive_file: str
    line_number: int
    source_id: str | None
    path: str | None
    split: SplitName
    error_type: ErrorType


class SplitAudit(BaseModel):
    distinct_keys: int
    keys_in_multiple_splits: int
    pair_counts: dict[str, int]
    examples: list[str]


class PublishedAudit(BaseModel):
    dataset: str
    revision: str
    license_declared: str
    archive_bytes: int
    total_rows: int
    valid_records: int
    files: dict[str, PublishedFileAudit]
    split_counts: dict[str, int]
    error_type_counts: dict[str, int]
    source_counts: dict[str, int]
    declared_counts: dict[str, int]
    count_differences: dict[str, int]
    missing_source_ids: int
    missing_paths: int
    identical_proof_pairs: int
    identical_pair_counts: dict[str, int]
    identical_pair_examples: list[PublishedRowLocation]
    source_id_splits: SplitAudit
    exact_correct_proof_splits: SplitAudit
    path_splits: SplitAudit
    interpretation: str
