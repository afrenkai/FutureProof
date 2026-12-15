import argparse
from collections import Counter
from pathlib import Path
from zipfile import ZipFile

from pydantic import ValidationError

from data.published_schemas import (
    AprilRecord,
    PublishedAudit,
    PublishedFileAudit,
    PublishedProvenance,
    PublishedRowLocation,
    SplitAudit,
)


def split_membership(memberships: dict[str, set[str]]) -> SplitAudit:
    pairs: Counter[str] = Counter()
    examples: list[str] = []
    shared = 0
    for identity, splits in memberships.items():
        if len(splits) < 2:
            continue
        shared += 1
        ordered = sorted(splits)
        for first_index, first in enumerate(ordered):
            for second in ordered[first_index + 1 :]:
                pairs[first + "/" + second] += 1
        if len(examples) < 5:
            examples.append(identity[:160])
    return SplitAudit(
        distinct_keys=len(memberships),
        keys_in_multiple_splits=shared,
        pair_counts=dict(pairs),
        examples=examples,
    )


def audit_archive(
    archive_path: Path, provenance: PublishedProvenance
) -> PublishedAudit:
    files: dict[str, PublishedFileAudit] = {}
    split_counts: Counter[str] = Counter()
    error_counts: Counter[str] = Counter()
    source_counts: Counter[str] = Counter()
    source_splits: dict[str, set[str]] = {}
    proof_splits: dict[str, set[str]] = {}
    path_splits: dict[str, set[str]] = {}
    missing_source_ids = 0
    missing_paths = 0
    identical_pairs = 0
    identical_counts: Counter[str] = Counter()
    identical_examples: list[PublishedRowLocation] = []
    with ZipFile(archive_path) as archive:
        for entry in sorted(archive.infolist(), key=lambda item: item.filename):
            if not entry.filename.endswith(".jsonl"):
                continue
            parts = Path(entry.filename).parts
            expected_split = parts[-2]
            expected_error = Path(entry.filename).stem.split("_")[0]
            file_audit = PublishedFileAudit()
            files[entry.filename] = file_audit
            file_splits: Counter[str] = Counter()
            file_errors: Counter[str] = Counter()
            with archive.open(entry) as source:
                for line_number, line in enumerate(source, start=1):
                    if not line.strip():
                        continue
                    file_audit.rows += 1
                    try:
                        record = AprilRecord.model_validate_json(line)
                    except ValidationError as error:
                        file_audit.invalid_records += 1
                        if len(file_audit.validation_examples) < 5:
                            file_audit.validation_examples.append(
                                f"line {line_number}: {error}"
                            )
                        continue
                    file_audit.valid_records += 1
                    if (
                        record.split != expected_split
                        or record.error_type != expected_error
                    ):
                        file_audit.label_mismatches += 1
                    file_splits[record.split] += 1
                    file_errors[record.error_type] += 1
                    split_counts[record.split] += 1
                    error_counts[record.error_type] += 1
                    source_counts[record.source] += 1
                    if record.src_hash:
                        source_splits.setdefault(record.src_hash, set()).add(
                            record.split
                        )
                    else:
                        missing_source_ids += 1
                    proof_splits.setdefault(record.correct_proof, set()).add(
                        record.split
                    )
                    if record.path:
                        path_splits.setdefault(record.path, set()).add(record.split)
                    else:
                        missing_paths += 1
                    if record.correct_proof == record.incorrect_proof:
                        identical_pairs += 1
                        file_audit.identical_pairs += 1
                        identical_counts[record.split + "/" + record.error_type] += 1
                        if len(identical_examples) < 12:
                            identical_examples.append(
                                PublishedRowLocation(
                                    archive_file=entry.filename,
                                    line_number=line_number,
                                    source_id=record.src_hash,
                                    path=record.path,
                                    split=record.split,
                                    error_type=record.error_type,
                                )
                            )
            file_audit.split_counts = dict(file_splits)
            file_audit.error_type_counts = dict(file_errors)
    total_rows = sum(file.rows for file in files.values())
    actual = {"total": total_rows, **dict(split_counts)}
    actual["validation"] = split_counts["val"]
    return PublishedAudit(
        dataset=provenance.dataset,
        revision=provenance.revision,
        license_declared=provenance.license_declared,
        archive_bytes=archive_path.stat().st_size,
        total_rows=total_rows,
        valid_records=sum(file.valid_records for file in files.values()),
        files=files,
        split_counts=dict(split_counts),
        error_type_counts=dict(error_counts),
        source_counts=dict(source_counts),
        declared_counts=provenance.counts_declared,
        count_differences={
            name: actual.get(name, 0) - count
            for name, count in provenance.counts_declared.items()
        },
        missing_source_ids=missing_source_ids,
        missing_paths=missing_paths,
        identical_proof_pairs=identical_pairs,
        identical_pair_counts=dict(identical_counts),
        identical_pair_examples=identical_examples,
        source_id_splits=split_membership(source_splits),
        exact_correct_proof_splits=split_membership(proof_splits),
        path_splits=split_membership(path_splits),
        interpretation=(
            "Split checks use supplied source IDs, exact correct-proof text and "
            "supplied paths, without computing new fingerprints. They do not "
            "establish semantic theorem uniqueness or compiler correctness. "
            "Every row is counted; invalid records remain in the denominator."
        ),
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--manifest", type=Path, default=Path("data/published-benchmarks.json")
    )
    arguments = parser.parse_args()
    provenance = PublishedProvenance.model_validate_json(arguments.manifest.read_text())
    audit = audit_archive(arguments.archive, provenance)
    arguments.output.parent.mkdir(parents=True, exist_ok=True)
    arguments.output.write_text(audit.model_dump_json(indent=2) + "\n")
    print(
        f"{audit.total_rows} rows; {audit.valid_records} valid records; "
        f"{audit.source_id_splits.keys_in_multiple_splits} source IDs cross splits"
    )


if __name__ == "__main__":
    main()
