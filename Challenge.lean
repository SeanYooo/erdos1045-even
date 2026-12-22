/-
Copyright 2026 The Formal Conjectures Authors.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm

/-!
# Erdős Problem 1045, even case: reference statement

Do not edit. The definitions `Δ` and `M` and the theorem `erdos_1045.variants.even` are copied
from `FormalConjectures/ErdosProblems/1045.lean` in `google-deepmind/formal-conjectures` at commit
`d4399c9`. The `@[category research solved, AMS 30 52]` attribute, which is defined
in that repository, is left out, and Mathlib is imported directly. Nothing else in them is changed.

The `sorry` is intentional: `lake comparator` checks the theorem in `Solution.lean` against this one.
-/

@[expose] public section

namespace Erdos1045

/-- $\Delta(z_1, \ldots, z_n) = \prod_{i \ne j} \lvert z_i - z_j\rvert$, over ordered pairs. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- The maximum of $\Delta$ over $z_1, \ldots, z_n$ with $\lvert z_i - z_j\rvert \le 2$. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

/--
Is the maximum attained by the vertices of a regular polygon? For even $n$ these give
$\Delta = n^n$. Cambie, Hu and Tang showed on the problem page that for every even $n \ge 4$
the regular polygon is not a maximiser (see [So25] and [CDDHT26]).
-/
theorem erdos_1045.variants.even (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    (n : ℝ) ^ n < M n := by
  sorry

end Erdos1045
