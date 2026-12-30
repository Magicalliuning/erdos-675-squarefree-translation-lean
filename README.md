# Translation Property for the Squarefree Numbers

Unconditional pure-Mathlib Lean 4 formalization of `Erdos675.erdos_675.variants.squarefree` from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/675.lean).

- **Repository**: `https://github.com/Magicalliuning/erdos-675-squarefree-translation-lean`
- **Lean toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Permitted axioms**: `propext`, `Quot.sound`, `Classical.choice`
- **Verification**: `lake build`, strict `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, and 3-kernel `lake comparator` (`lean4 v4.35.0`, `nanoda_bin`, `con-ron`) via `./scripts/verify-comparator.sh`.
