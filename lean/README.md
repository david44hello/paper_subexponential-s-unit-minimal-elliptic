# Lean 4 Formalization: Subexponential S-Unit Counts and Uniform Elliptic Integral Points

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic).

This folder contains a Lean 4.35.0 formalization (`SubexpSUnit`) covering the core combinatorial, algebraic, and conditional counting arguments behind all 28 numbered results of the paper (`Theorems 1.1–1.3`, `Lemmas 2.2–2.7`, `Lemmas 3.1–3.3`, `Proposition 3.4`, `Lemmas 4.1–4.5`, `Proposition 4.6`, `Lemmas 5.1–5.2`, `Proposition 5.3`, `Corollaries 5.4–5.6`, `Lemmas 6.1–6.2`, and `Lemma 6.4`). All 28 formalized declarations are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axiom declarations and zero `sorry`s; external inputs (notably Premise `(V_A)` of OpenAI 2026 Theorem A and classical algebraic-geometry / number-theory inputs) enter transparently as explicit hypothesis structures.

For exact per-claim scope, assumptions, and verification details, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

With Lean 4 (`leanprover/lean4:v4.35.0`) and the pinned Mathlib dependencies in `.lake/packages`:

```bash
./scripts/check.sh
```

Expected final output lines:

```text
AUDIT SUMMARY: total=28 PROVED=28 OPEN=0 VIOLATION=0
CHECK PASSED
```

To inspect the main theorem types and axioms directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
