import json
from pathlib import Path
from sys import argv

from pydantic import JsonValue

from data.schemas import LocalFact, RepairCase


def dsl_diagnostics(value: JsonValue) -> list[dict[str, JsonValue]]:
    if isinstance(value, str):
        try:
            nested: JsonValue = json.loads(value)
        except json.JSONDecodeError:
            if not value.startswith(r"{\""):
                return []
            try:
                nested = json.loads('"' + value + '"')
            except json.JSONDecodeError:
                return []
        return dsl_diagnostics(nested)
    if isinstance(value, list):
        return [diagnostic for item in value for diagnostic in dsl_diagnostics(item)]
    if isinstance(value, dict):
        code = value.get("code")
        if isinstance(code, str) and code.startswith("dsl."):
            return [value]
        return dsl_diagnostics(value.get("data"))
    return []


def diagnostic_text(source: str) -> str:
    diagnostics = dsl_diagnostics(source)
    if not diagnostics:
        diagnostics = [
            diagnostic
            for line in source.splitlines()
            for diagnostic in dsl_diagnostics(line)
        ]
    lines: list[str] = []
    for diagnostic in diagnostics:
        lines.append(f"[{diagnostic['code']}] {diagnostic.get('message', '')}")
        for label, field in [
            ("Expected", "expectedType"),
            ("Received", "actualType"),
            ("Required implementation", "requiredInterface"),
        ]:
            value = diagnostic.get(field)
            if isinstance(value, str):
                lines.append(f"{label}: {value}")
        context = diagnostic.get("context")
        if isinstance(context, list):
            for fact in context:
                if isinstance(fact, dict):
                    lines.append(f"Available: {fact.get('name')}: {fact.get('type')}")
        hint = diagnostic.get("hint")
        if isinstance(hint, str):
            lines.append(f"Hint: {hint}")
    return (
        "\n".join(lines) or "No additional DSL diagnostic. Use the typed goals below."
    )


def context_lines(
    facts: list[LocalFact], status: dict[int, str], indent: str
) -> list[str]:
    lines: list[str] = []
    for fact in facts:
        detail = ""
        if fact.is_recursive:
            detail = " (recursive call; termination must be checked)"
        elif fact.node is not None and status[fact.node] != "checked":
            detail = " (unfinished)"
        lines.append(f"{indent}Available: {fact.name}: {fact.type}{detail}")
    return lines


def repair_request(case: RepairCase) -> str:
    if case.replacement_kind == "recipe":
        instruction = (
            "Repair the HOLE in this FutureProof theorem. First think through the goal "
            "and compiler feedback inside <reasoning>. Then return exactly one "
            "FutureProof proof recipe inside <proof>. Do not repeat the theorem."
        )
        targets = ""
    else:
        if case.draft is None:
            raise ValueError("Replacement cases require a typed DSL draft")
        instruction = (
            "Repair the unfinished FutureProof declaration. Think inside <reasoning>, "
            "then put only replacement statements inside <proof>. Write each as "
            "at [path] from expression; using a target path listed below. "
            "Use derive { recipe } when a proof recipe is needed as an expression. "
            "Data holes need values of their stated type. Fix every remaining hole "
            "and failed step; a failed dependent step may check once its inputs are repaired. "
            "Choose non-overlapping targets: replacing an outer expression replaces "
            "its inner holes too. Keep the final declaration kind and scope."
        )
        status = {node.index: node.status for node in case.draft.nodes}
        scope = "local " if case.draft.is_local else ""
        lines = [f"Declaration: {scope}{case.draft.declaration_kind} {case.draft.name}"]
        for node in case.draft.nodes:
            pending = node.status in {"open", "failed"} or (
                node.status == "waiting" and bool(node.checks)
            )
            if not pending:
                continue
            if node.repair_kind == "":
                lines.append(f"Required declaration check: {node.goal} ({node.status})")
                if node.diagnostic:
                    lines.append(diagnostic_text(json.dumps(node.diagnostic)))
            else:
                lines.append(
                    f"Target {json.dumps(node.path)}: {node.goal} ({node.status})"
                )
            if node.repair_kind == "FutureProof.missingEvidence":
                lines.append(
                    "This target supplies a proof and adds using(...) after decreases(...)."
                )
            if node.waiting_on:
                lines.append(f"Depends on unfinished steps: {node.waiting_on}")
            if node.checks:
                lines.append(
                    f"One replacement is reused in all {len(node.checks)} checks below; "
                    "it must satisfy every check."
                )
                for check in node.checks:
                    lines.append(
                        f"  Recursive check {check.case_index}: {check.goal} ({check.status})"
                    )
                    if check.waiting_on:
                        lines.append(
                            f"    Depends on unfinished steps: {check.waiting_on}"
                        )
                    if check.prerequisites:
                        lines.append(
                            f"    Requires recursive checks: {check.prerequisites}"
                        )
                    lines.extend(context_lines(check.context, status, "    "))
                    if check.diagnostic:
                        lines.extend(
                            f"    {feedback}"
                            for feedback in diagnostic_text(
                                json.dumps(check.diagnostic)
                            ).splitlines()
                        )
            else:
                lines.extend(context_lines(node.context, status, "  "))
        targets = "\n\nTyped repair targets:\n" + "\n".join(lines)
    return (
        instruction
        + " Use DSL syntax without raw Lean tactic blocks, new declarations, "
        "Markdown fences, or prose in <proof>. End with </proof>; unused positions "
        "may contain whitespace or EOS.\n\nFixed DSL program:\n\n"
        + case.prefix
        + "HOLE"
        + case.suffix
        + targets
        + "\n\nCurrent broken replacement:\n"
        + case.broken
        + "\n\nDSL compiler feedback:\n"
        + diagnostic_text(case.diagnostics)
    )


def write_requests(system: str, cases: list[RepairCase]) -> None:
    for case in cases:
        prompt = system + "\n\n" + repair_request(case)
        prompt += "\nKeep reasoning under 20 words and finish with <proof>the replacement</proof>."
        print(json.dumps({"id": case.id, "prompt": prompt}))


if __name__ == "__main__":
    write_requests(
        Path("system.txt").read_text(),
        [
            RepairCase.model_validate_json(line)
            for source in argv[1:]
            for line in Path(source).read_text().splitlines()
            if line.strip()
        ],
    )
