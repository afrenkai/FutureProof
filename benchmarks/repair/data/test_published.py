from pathlib import Path
from zipfile import ZipFile

from data.audit_published import audit_archive
from data.published_schemas import AprilRecord, PublishedProvenance


def test_counts_keep_invalid_rows_and_detect_cross_split_keys(tmp_path: Path) -> None:
    archive_path = tmp_path / "fixture.zip"
    first = AprilRecord(
        correct_proof="fixed theorem",
        incorrect_proof="broken theorem",
        src_hash="supplied-source-id",
        path="Original.theorem.lean",
        source="fixture",
        error_type="lme",
        split="train",
    )
    second = first.model_copy(update={"split": "test"})
    mislabeled = first.model_copy(
        update={
            "split": "val",
            "src_hash": "other-supplied-id",
            "path": "Other.theorem.lean",
            "correct_proof": "another theorem",
        }
    )
    identical = first.model_copy(
        update={
            "split": "test",
            "src_hash": None,
            "path": None,
            "correct_proof": "identical",
            "incorrect_proof": "identical",
        }
    )
    with ZipFile(archive_path, "w") as archive:
        archive.writestr(
            "train/lme_train.jsonl",
            first.model_dump_json() + "\n{}\n" + mislabeled.model_dump_json() + "\n",
        )
        archive.writestr(
            "test/lme_test.jsonl",
            second.model_dump_json() + "\n" + identical.model_dump_json() + "\n",
        )
    provenance = PublishedProvenance.model_validate(
        {
            "dataset": "fixture",
            "revision": "fixture-revision",
            "revisionUrl": "https://example.invalid/revision",
            "cardUrl": "https://example.invalid/card",
            "licenseDeclaredByDatasetCard": "fixture",
            "countsDeclaredByCard": {
                "total": 4,
                "train": 1,
                "validation": 1,
                "test": 2,
            },
        }
    )
    audit = audit_archive(archive_path, provenance)
    assert audit.total_rows == 5
    assert audit.valid_records == 4
    assert audit.count_differences == {
        "total": 1,
        "train": 0,
        "validation": 0,
        "test": 0,
    }
    assert audit.split_counts == {"test": 2, "train": 1, "val": 1}
    assert audit.files["train/lme_train.jsonl"].invalid_records == 1
    assert audit.files["train/lme_train.jsonl"].label_mismatches == 1
    assert audit.source_id_splits.keys_in_multiple_splits == 1
    assert audit.exact_correct_proof_splits.keys_in_multiple_splits == 1
    assert audit.path_splits.keys_in_multiple_splits == 1
    assert audit.missing_paths == 1
    assert audit.missing_source_ids == 1
    assert audit.identical_proof_pairs == 1
    assert audit.identical_pair_counts == {"test/lme": 1}
    assert audit.identical_pair_examples[0].line_number == 2
