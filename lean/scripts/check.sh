#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$project_dir"

forbidden='sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp'
if rg --hidden --no-ignore -n -w --glob '*.lean' --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' --glob '!SubexpSUnit/Audit.lean' "$forbidden" SubexpSUnit PrintAxioms.lean 2>/dev/null; then
  echo "ERROR: forbidden construct found" >&2
  exit 1
fi

if rg --hidden --no-ignore -n -w --glob '*.lean' --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' --glob '!SubexpSUnit/Audit.lean' 'axiom' SubexpSUnit 2>/dev/null; then
  echo "ERROR: custom axiom word found in SubexpSUnit/" >&2
  exit 1
fi

if rg -n '^import Mathlib$' SubexpSUnit 2>/dev/null; then
  echo "ERROR: bare import Mathlib found" >&2
  exit 1
fi

if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
  sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
fi

lake build
python3 scripts/audit.py
echo "CHECK PASSED"
