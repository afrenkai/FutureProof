import json
import subprocess
from pathlib import Path

import pytest

from data.prompts import diagnostic_text, repair_request
from data.schemas import RepairCase


def test_existing_cases_have_readable_feedback() -> None:
    case = RepairCase.model_validate_json(
        Path("cases.jsonl").read_text().splitlines()[0]
    )
    request = repair_request(case)
    assert "exactly one FutureProof proof recipe" in request
    assert "The goal cannot be closed by reflexivity" in request
    assert "Available: digit:" in request
    assert '"fileName"' not in request
    assert r"\"actualType" not in request


def test_replacement_prompt_uses_typed_contexts() -> None:
    case = RepairCase(
        id="typed",
        prefix="proof_fill fn next(value : nat) returns(nat) { return hole; } with {",
        suffix="}",
        broken="at [0] from hole;",
        replacement_kind="replacements",
        draft={
            "name": "next",
            "goal": "nat",
            "complete": False,
            "declarationKind": "function",
            "nodes": [
                {
                    "index": 0,
                    "name": "return",
                    "path": [0],
                    "goal": "nat",
                    "status": "open",
                    "context": [
                        {"name": "value", "type": "nat"},
                        {
                            "name": "next",
                            "type": "fn(nat) returns(nat)",
                            "isRecursive": True,
                        },
                    ],
                }
            ],
        },
    )
    request = repair_request(case)
    assert "Target [0]: nat (open)" in request
    assert "Available: value: nat" in request
    assert "recursive call; termination must be checked" in request
    assert "derive { recipe }" in request
    assert "exactly one FutureProof proof recipe" not in request


def test_missing_draft_and_unrelated_logs() -> None:
    case = RepairCase(
        id="missing", prefix="", suffix="", broken="", replacement_kind="replacements"
    )
    with pytest.raises(ValueError, match="typed DSL draft"):
        repair_request(case)
    diagnostic = {"code": "dsl.type_mismatch", "message": "Wrong type."}
    wrapped = json.dumps({"data": json.dumps(diagnostic)})
    assert diagnostic_text(wrapped) == "[dsl.type_mismatch] Wrong type."
    assert "Traceback" not in diagnostic_text("Traceback: backend detail")


def test_missing_implementation_feedback_preserves_return_type() -> None:
    diagnostic = {
        "code": "dsl.missing_implementation",
        "message": "No matching interface implementation is available.",
        "expectedType": "str",
        "requiredInterface": "Display(list[optional[nat]])",
        "hint": "Add an impl returning the required interface.",
        "backend": "failed to synthesize",
    }
    case = RepairCase(
        id="interface",
        prefix="",
        suffix="",
        broken="",
        diagnostics=json.dumps({"data": json.dumps(diagnostic)}),
    )
    request = repair_request(case)
    assert "Expected: str" in request
    assert "Required implementation: Display(list[optional[nat]])" in request
    assert "Add an impl returning the required interface." in request
    assert "failed to synthesize" not in request


@pytest.mark.parametrize("node_status", ["open", "waiting"])
@pytest.mark.parametrize("repair_kind", ["proofHole", "FutureProof.missingEvidence"])
def test_shared_replacement_preserves_every_check(
    node_status: str, repair_kind: str
) -> None:
    case = RepairCase(
        id="shared-evidence",
        prefix="",
        suffix="",
        broken="at [1] from hole;",
        replacement_kind="replacements",
        draft={
            "name": "fork",
            "goal": "nat",
            "complete": False,
            "nodes": [
                {
                    "index": 0,
                    "name": "body",
                    "path": [0],
                    "goal": "nat",
                    "status": "open",
                    "context": [],
                    "repairKind": "proofHole",
                },
                {
                    "index": 1,
                    "name": "decrease",
                    "path": [1],
                    "goal": "((value - 1) < value)",
                    "status": node_status,
                    "context": [],
                    "waitingOn": [0],
                    "repairKind": repair_kind,
                    "checks": [
                        {
                            "caseIndex": 0,
                            "goal": "((value - 1) < value)",
                            "status": "checked",
                            "context": [{"name": "firstBound", "type": "1 < value"}],
                        },
                        {
                            "caseIndex": 1,
                            "goal": "((value - 2) < value)",
                            "status": "waiting",
                            "context": [{"name": "secondBound", "type": "2 < value"}],
                            "waitingOn": [0],
                            "prerequisites": [0],
                            "diagnostic": {
                                "code": "dsl.type_mismatch",
                                "message": "The supplied value has the wrong type.",
                                "expectedType": "((value - 2) < value)",
                                "backend": "PRIVATE_BACKEND_DETAIL",
                            },
                        },
                    ],
                },
                {
                    "index": 2,
                    "name": "declaration",
                    "path": [],
                    "goal": "Check final declaration",
                    "status": "failed",
                    "context": [],
                    "repairKind": "",
                },
            ],
        },
    )
    request = repair_request(case)
    assert request.count("Target [1]:") == 1
    assert "One replacement is reused in all 2 checks" in request
    assert "Recursive check 0: ((value - 1) < value) (checked)" in request
    assert "Recursive check 1: ((value - 2) < value) (waiting)" in request
    assert "Available: firstBound: 1 < value" in request
    assert "Available: secondBound: 2 < value" in request
    assert "Requires recursive checks: [0]" in request
    assert "Depends on unfinished steps: [0]" in request
    assert "[dsl.type_mismatch]" in request
    assert "PRIVATE_BACKEND_DETAIL" not in request
    assert "Required declaration check: Check final declaration" in request
    assert "Target []:" not in request
    assert ("adds using(...) after decreases(...)" in request) == (
        repair_kind == "FutureProof.missingEvidence"
    )


def test_fixture_prompts_use_current_futureproof_types() -> None:
    cases = [
        RepairCase.model_validate_json(line)
        for line in Path("cases.jsonl").read_text().splitlines()
        if line.strip()
    ]
    assert len(cases) == 8
    assert len({case.id for case in cases}) == len(cases)
    expected_codes = {
        "reflexive": "dsl.not_reflexive",
        "assumption": "dsl.missing_evidence",
    }
    for case in cases:
        request = repair_request(case)
        assert "→" not in request
        assert '"fileName"' not in request
        assert "No additional DSL diagnostic" not in request
        assert "ProofDSL" not in request
        assert f"[{expected_codes[case.broken]}]" in request
    callbacks = [case for case in cases if "digit" in case.prefix]
    assert callbacks
    assert all("fn(nat) returns(bool)" in case.prefix for case in callbacks)


def test_exported_fixtures_render_typed_prompts(tmp_path: Path) -> None:
    project = Path.cwd().parents[1]
    exported = tmp_path / "cases.jsonl"
    subprocess.run(
        [
            "node",
            "prepare.mjs",
            str(project),
            "fixtures/TypedHoles.lean",
            str(exported),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=120,
    )
    cases = [
        RepairCase.model_validate_json(line)
        for line in exported.read_text().splitlines()
        if line.strip()
    ]
    assert len(cases) == 40
    for case in cases:
        assert case.draft is not None
        request = repair_request(case)
        assert "Typed repair targets:" in request
        assert "PRIVATE_BACKEND_DETAIL" not in request
        for node in case.draft.nodes:
            assert "→" not in node.goal
            assert "∀" not in node.goal
            for fact in node.context:
                assert "→" not in fact.type
                assert "∀" not in fact.type
