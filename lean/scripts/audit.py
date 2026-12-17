#!/usr/bin/env python3
"""SubexpSUnit claim audit: generates Audit.lean, verifies #print axioms for every
numbered paper claim in SubexpSUnit/Paper/Statements.lean, and writes AUDIT.md.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""
from pathlib import Path
import re
import subprocess
import sys

PROJECT = Path(__file__).resolve().parent.parent
LIB = "SubexpSUnit"
NAMESPACE = f"{LIB}.Paper"
STATEMENTS = PROJECT / LIB / "Paper" / "Statements.lean"
AUDIT_LEAN = PROJECT / LIB / "Audit.lean"
AUDIT_MD = PROJECT / "AUDIT.md"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def parse_claims(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    return re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, flags=re.M)


def main() -> None:
    claims = parse_claims(STATEMENTS)
    if not claims:
        raise SystemExit("AUDIT FAILED: no claims found in Statements.lean")

    lines = [
        "-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.",
        f"import {NAMESPACE}.Statements",
        "",
    ]
    for name in claims:
        lines.append(f"#print axioms {NAMESPACE}.{name}")
    content = "\n".join(lines) + "\n"
    if not AUDIT_LEAN.exists() or AUDIT_LEAN.read_text(encoding="utf-8") != content:
        AUDIT_LEAN.write_text(content, encoding="utf-8")

    proc = subprocess.run(
        ["lake", "env", "lean", str(AUDIT_LEAN)],
        cwd=PROJECT,
        capture_output=True,
        text=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(out, file=sys.stderr)
        raise SystemExit(f"AUDIT FAILED: lean exited {proc.returncode}")

    # Parse `#print axioms` output (supports multi-line wrapping).
    results: dict[str, set[str]] = {}
    cur_name: str | None = None
    for raw_line in out.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", raw_line.strip())
        if m_none:
            results[m_none.group(1)] = set()
            cur_name = None
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw_line.strip())
        if m_dep:
            axs = {x.strip() for x in m_dep.group(2).split(",") if x.strip()}
            results[m_dep.group(1)] = axs
            cur_name = None
            continue
        m_start = re.match(r"^'([^']+)' depends on axioms:\s*\[(.*)$", raw_line.strip())
        if m_start:
            cur_name = m_start.group(1)
            results[cur_name] = {x.strip() for x in m_start.group(2).split(",") if x.strip()}
            continue
        if cur_name is not None:
            chunk = raw_line.strip()
            end = "]" in chunk
            chunk = chunk.split("]", 1)[0]
            results[cur_name].update(x.strip() for x in chunk.split(",") if x.strip())
            if end:
                cur_name = None

    rows = []
    counts = {"PROVED": 0, "OPEN": 0, "VIOLATION": 0}
    for name in claims:
        fq = f"{NAMESPACE}.{name}"
        if fq not in results:
            raise SystemExit(f"AUDIT FAILED: missing #print axioms output for {fq}")
        axs = results[fq]
        extra = sorted(axs - STANDARD)
        if "sorryAx" in axs:
            status = "OPEN"
        elif extra:
            status = "VIOLATION"
        else:
            status = "PROVED"
        counts[status] += 1
        rows.append((name, status, ", ".join(sorted(axs)) or "(none)"))

    md = [
        "# SubexpSUnit Lean Audit",
        "",
        f"- Total claims: {len(claims)}",
        f"- PROVED (standard Lean axioms only): {counts['PROVED']}",
        f"- OPEN (`sorryAx`): {counts['OPEN']}",
        f"- VIOLATION (non-standard axioms): {counts['VIOLATION']}",
        "",
        "| Claim | Status | Axioms |",
        "|---|---|---|",
    ]
    for name, status, ax_str in rows:
        md.append(f"| `{name}` | {status} | {ax_str} |")
    AUDIT_MD.write_text("\n".join(md) + "\n", encoding="utf-8")
    print(f"AUDIT SUMMARY: total={len(claims)} PROVED={counts['PROVED']} OPEN={counts['OPEN']} VIOLATION={counts['VIOLATION']}")
    if counts["VIOLATION"] > 0 or counts["OPEN"] > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
