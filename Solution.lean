/-
Copyright 2026 The Formal Conjectures Authors.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Erdős Problem 1045, even case

For every even `n ≥ 4` the regular `n`-gon of diameter `2` does not maximise the product of
distances. `Δ`, `M` and the final theorem repeat `Challenge.lean` word for word.

## Proof

Let `n = 2m`. Start from the `n`-th roots of unity and move the opposite pair `1, -1` to
`1 + t, -1 + t` for a small `t > 0`.

* The two moved points stay at distance `2` from each other, and all their other distances were
  below `2`, so the configuration is still admissible for small `t`.
* With `h x = ∑_{k < m} x ^ (2k) = (x ^ n - 1) / (x ^ 2 - 1)`, the product of the distances from
  a real point `x` to the other `n - 2` roots is `h x`. So the move multiplies `Δ` by
  `(h (1 + t) * h (1 - t) / m ^ 2) ^ 2`.
* That factor is above `1`. Since `((1 + t) ^ 2 - 1) * ((1 - t) ^ 2 - 1) = -t ^ 2 * (4 - t ^ 2)`,
  this reduces to a lower bound for `(1 + t) ^ n + (1 - t) ^ n` and an upper bound for
  `(1 - t ^ 2) ^ n`.
-/

@[expose] public section

namespace Erdos1045

/-! ### Reference definitions (identical to `Challenge.lean`) -/

/-- $\Delta(z_1, \ldots, z_n) = \prod_{i \ne j} \lvert z_i - z_j\rvert$, over ordered pairs. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- The maximum of $\Delta$ over $z_1, \ldots, z_n$ with $\lvert z_i - z_j\rvert \le 2$. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

/-! ### The construction -/

/-- The `k`-th of the `n`-th roots of unity. -/
noncomputable def root (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The roots of unity with the opposite pair `1, -1` (indices `0` and `n / 2`) moved by `t`. -/
noncomputable def shifted (n : ℕ) (t : ℝ) (k : Fin n) : ℂ :=
  root n k + if (k : ℕ) = 0 ∨ 2 * (k : ℕ) = n then (t : ℂ) else 0

/-- `h n x = 1 + x ^ 2 + ⋯ + x ^ (n - 2)`, which is `(x ^ n - 1) / (x ^ 2 - 1)` for even `n`. -/
def h (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (n / 2), x ^ (2 * k)

/-! ### Facts about the roots of unity -/

/-- The indices `0` and `n / 2`, whose roots are `1` and `-1`. -/
def IsSpecial (n : ℕ) (k : Fin n) : Prop := k.val = 0 ∨ 2 * k.val = n

instance (n : ℕ) : DecidablePred (IsSpecial n) := fun k => by unfold IsSpecial; infer_instance

lemma root_eq_pow (n : ℕ) (k : Fin n) :
    root n k = Complex.exp (2 * Real.pi * Complex.I / n) ^ k.val := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma root_pow_self (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : root n k ^ n = 1 := by
  rw [root_eq_pow, pow_right_comm, (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one, one_pow]

lemma norm_root (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : ‖root n k‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root_pow_self n hn k) (by omega)

lemma root_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (root n) := by
  intro i j hij
  rw [root_eq_pow, root_eq_pow] at hij
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n (by omega)).pow_inj i.isLt j.isLt hij)

lemma isSpecial_iff (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : IsSpecial n k ↔ root n k ^ 2 = 1 := by
  rw [root_eq_pow, ← pow_mul, (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one_iff_dvd]
  have hk := k.isLt
  unfold IsSpecial
  constructor
  · rintro (h | h)
    · simp [h]
    · exact ⟨1, by omega⟩
  · rintro ⟨c, hc⟩
    have : c < 2 := by
      by_contra hc2
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left n (by omega)
      omega
    interval_cases c <;> omega

open Polynomial in
lemma prod_X_sub_root (n : ℕ) (hn : 1 ≤ n) :
    ∏ k : Fin n, (X - C (root n k)) = (X ^ n - 1 : ℂ[X]) := by
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have himg : Finset.univ.image (root n) = nthRootsFinset n (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
      exact (mem_nthRootsFinset (by omega) _).2 (root_pow_self n hn k)
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ (root_injective n hn)]
      simp
  rw [X_pow_sub_one_eq_prod (by omega) hζ, ← himg,
    Finset.prod_image (root_injective n hn).injOn]

lemma shifted_of_special {n : ℕ} {k : Fin n} (hk : IsSpecial n k) (t : ℝ) :
    shifted n t k = root n k + t := by
  rw [shifted, ite_eq_left (show k.val = 0 ∨ 2 * k.val = n from hk)]

lemma shifted_of_not_special {n : ℕ} {k : Fin n} (hk : ¬IsSpecial n k) (t : ℝ) :
    shifted n t k = root n k := by
  rw [shifted, ite_eq_right (show ¬(k.val = 0 ∨ 2 * k.val = n) from hk), add_zero]

/-- For even `n` the special indices are exactly two, with roots `1` and `-1`. -/
lemma exists_special_pair (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    ∃ a b : Fin n, a ≠ b ∧ root n a = 1 ∧ root n b = -1 ∧ ∀ k, IsSpecial n k ↔ k = a ∨ k = b := by
  obtain ⟨m, hm⟩ := heven
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨m, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp only [a, b] at this
    omega
  have ha : root n a = 1 := by simp [root, a]
  have hb2 : root n b ^ 2 = 1 := (isSpecial_iff n (by omega) b).1 (Or.inr (by simp only [b]; omega))
  refine ⟨a, b, hab, ha, ?_, ?_⟩
  · rcases (mul_self_eq_one_iff (a := root n b)).1 (by rw [← sq]; exact hb2) with h | h
    · exact absurd (root_injective n (by omega) (ha.trans h.symm)) hab
    · exact h
  · intro k
    simp only [IsSpecial, Fin.ext_iff, a, b]
    omega

/-- Two unit complex numbers that are not opposite are less than `2` apart. -/
lemma norm_sub_lt_two {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u + v ≠ 0) :
    ‖u - v‖ < 2 := by
  have hp := parallelogram_law_with_norm ℝ u v
  rw [hu, hv] at hp
  have := norm_pos_iff.2 huv
  nlinarith [norm_nonneg (u - v)]

/-! ### Lemmas -/

/-- **L1.** The set defining `M n` is bounded above, so `M n` is a genuine supremum. -/
lemma bddAbove_values (n : ℕ) :
    BddAbove {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d} := by
  refine ⟨∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (2 : ℝ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  unfold Δ
  gcongr with i _ j _
  exact hz i j

open Filter Topology in
/-- **L2.** Some shift `t` with `0 < t < 1` keeps the diameter at most `2`. -/
lemma exists_shifted_admissible (n : ℕ) (hn : 4 ≤ n) :
    ∃ t : ℝ, (0 < t ∧ t < 1) ∧ ∀ i j, ‖shifted n t i - shifted n t j‖ ≤ 2 := by
  have hn1 : 1 ≤ n := by omega
  have base (i j : Fin n) : ‖root n i - root n j‖ ≤ 2 := by
    have := norm_sub_le (root n i) (root n j)
    rw [norm_root n hn1, norm_root n hn1] at this
    linarith
  -- a moved and an unmoved point start strictly less than `2` apart
  have mixed (i j : Fin n) (hi : IsSpecial n i) (hj : ¬IsSpecial n j) :
      ∀ᶠ t : ℝ in 𝓝 0, ‖root n i + t - root n j‖ < 2 := by
    have hlt : ‖root n i - root n j‖ < 2 := by
      refine norm_sub_lt_two (norm_root n hn1 i) (norm_root n hn1 j) fun h => hj ?_
      rw [isSpecial_iff n hn1] at hi ⊢
      rw [eq_neg_of_add_eq_zero_right h, neg_sq, hi]
    have hc : Continuous fun t : ℝ => ‖root n i + t - root n j‖ := by fun_prop
    exact hc.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hlt))
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, ‖shifted n t i - shifted n t j‖ ≤ 2 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hi : IsSpecial n i <;> by_cases hj : IsSpecial n j
    · refine Eventually.of_forall fun t => ?_
      rw [shifted_of_special hi, shifted_of_special hj, add_sub_add_right_eq_sub]
      exact base i j
    · filter_upwards [mixed i j hi hj] with t ht
      rw [shifted_of_special hi, shifted_of_not_special hj]
      exact ht.le
    · filter_upwards [mixed j i hj hi] with t ht
      rw [shifted_of_not_special hi, shifted_of_special hj, norm_sub_rev]
      exact ht.le
    · refine Eventually.of_forall fun t => ?_
      rw [shifted_of_not_special hi, shifted_of_not_special hj]
      exact base i j
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
  exact (hIoo.and (all.filter_mono nhdsWithin_le_nhds)).exists

open Polynomial in
/-- **L3.** The regular polygon has `Δ = n ^ n`. -/
lemma Δ_root (n : ℕ) (hn : 1 ≤ n) : Δ (root n) = (n : ℝ) ^ n := by
  have key (i : Fin n) : ∏ j ∈ Finset.univ.erase i, ‖root n i - root n j‖ = n := by
    have hpoly : ∏ j ∈ Finset.univ.erase i, (X - C (root n j)) =
        ∑ k ∈ Finset.range n, X ^ k * C (root n i) ^ (n - 1 - k) := by
      apply mul_right_cancel₀ (X_sub_C_ne_zero (root n i))
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), prod_X_sub_root n hn, geom_sum₂_mul,
        ← C_pow, root_pow_self n hn i, C_1]
    have heval := congrArg (eval (root n i)) hpoly
    simp only [eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_mul, eval_pow] at heval
    rw [← norm_prod, heval, Finset.sum_congr rfl (g := fun _ => root n i ^ (n - 1))]
    · simp [norm_root n hn]
    · intro k hk
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega
  simp [Δ, key]

open Polynomial in
/-- **L4.** The product over all roots of unity except `1` and `-1` is `h`. -/
lemma prod_sub_root (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (x : ℝ) :
    ∏ k : Fin n with ¬IsSpecial n k, ((x : ℂ) - root n k) = (h n x : ℂ) := by
  obtain ⟨a, b, hab, ha, hb, hs⟩ := exists_special_pair n hn heven
  have hspec : Finset.univ.filter (IsSpecial n) = {a, b} := by
    ext k
    simp [hs]
  have hpoly : ∏ k : Fin n with ¬IsSpecial n k, (X - C (root n k)) =
      ∑ k ∈ Finset.range (n / 2), (X ^ 2) ^ k := by
    have hne : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) 1
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' heven.two_dvd,
      ← prod_X_sub_root n (by omega),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (IsSpecial n), hspec,
      Finset.prod_pair hab, ha, hb, C_neg, C_1]
    ring
  have heval := congrArg (eval (x : ℂ)) hpoly
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_pow] at heval
  rw [heval, h]
  push_cast
  simp only [pow_mul]

lemma h_nonneg (n : ℕ) (x : ℝ) : 0 ≤ h n x :=
  Finset.sum_nonneg fun k _ => by rw [pow_mul]; positivity

lemma h_neg (n : ℕ) (x : ℝ) : h n (-x) = h n x := by simp [h, pow_mul]

/-- `Δ` of the shifted configuration, up to a factor that does not depend on `t`. -/
lemma exists_Δ_shifted_eq (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    ∃ c : ℝ, ∀ t : ℝ, Δ (shifted n t) = c * (h n (1 + t) * h n (1 - t)) ^ 2 := by
  obtain ⟨a, b, hab, ha, hb, hs⟩ := exists_special_pair n hn heven
  set N : Finset (Fin n) := Finset.univ.filter (fun k => ¬IsSpecial n k) with hN
  have hmem (k : Fin n) : k ∈ N ↔ k ≠ a ∧ k ≠ b := by simp [hN, hs]
  have haN : a ∉ N := by simp [hmem]
  have hbN : b ∉ N := by simp [hmem]
  have huniv : (Finset.univ : Finset (Fin n)) = insert a (insert b N) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, hmem, true_iff]
    tauto
  have herase_a : Finset.univ.erase a = insert b N := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_insert, hmem]
    constructor
    · rintro ⟨h, -⟩
      by_cases h1 : k = b
      · exact Or.inl h1
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h)
      · exact ⟨h ▸ hab.symm, trivial⟩
      · exact ⟨h.1, trivial⟩
  have herase_b : Finset.univ.erase b = insert a N := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_insert, hmem]
    constructor
    · rintro ⟨h, -⟩
      by_cases h1 : k = a
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | h)
      · exact ⟨h ▸ hab, trivial⟩
      · exact ⟨h.2, trivial⟩
  have herase (i : Fin n) (hi : i ∈ N) :
      Finset.univ.erase i = insert a (insert b (N.erase i)) := by
    have hi' := (hmem i).1 hi
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_insert, hmem]
    by_cases h1 : k = a
    · simp [h1, hi'.1.symm]
    · by_cases h2 : k = b
      · simp [h2, hi'.2.symm]
      · simp [h1, h2]
  have hprod (x : ℝ) : ∏ k ∈ N, ‖(x : ℂ) - root n k‖ = h n x := by
    rw [← norm_prod, hN, prod_sub_root n hn heven x, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (h_nonneg n x)]
  refine ⟨4 * ∏ i ∈ N, ∏ j ∈ N.erase i, ‖root n i - root n j‖, fun t => ?_⟩
  have hza : shifted n t a = ((1 + t : ℝ) : ℂ) := by
    rw [shifted_of_special ((hs a).2 (Or.inl rfl)), ha]; push_cast; ring
  have hzb : shifted n t b = ((-(1 - t) : ℝ) : ℂ) := by
    rw [shifted_of_special ((hs b).2 (Or.inr rfl)), hb]; push_cast; ring
  have hzN (k : Fin n) (hk : k ∈ N) : shifted n t k = root n k :=
    shifted_of_not_special (by simpa [hN] using hk) t
  have hdist : ‖shifted n t a - shifted n t b‖ = 2 := by
    rw [hza, hzb, ← Complex.ofReal_sub, Complex.norm_real,
      show 1 + t - -(1 - t) = 2 by ring]
    norm_num
  have hrow_a : ∏ j ∈ Finset.univ.erase a, ‖shifted n t a - shifted n t j‖ =
      2 * h n (1 + t) := by
    rw [herase_a, Finset.prod_insert hbN, hdist, ← hprod (1 + t), hza]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [hzN k hk]
  have hrow_b : ∏ j ∈ Finset.univ.erase b, ‖shifted n t b - shifted n t j‖ =
      2 * h n (1 - t) := by
    rw [herase_b, Finset.prod_insert haN, norm_sub_rev, hdist, ← h_neg, ← hprod (-(1 - t)), hzb]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [hzN k hk]
  have hrow (i : Fin n) (hi : i ∈ N) :
      ∏ j ∈ Finset.univ.erase i, ‖shifted n t i - shifted n t j‖ =
        ‖((1 + t : ℝ) : ℂ) - root n i‖ * (‖((-(1 - t) : ℝ) : ℂ) - root n i‖ *
          ∏ j ∈ N.erase i, ‖root n i - root n j‖) := by
    have hbE : b ∉ N.erase i := fun h => hbN (Finset.mem_of_mem_erase h)
    have haE : a ∉ insert b (N.erase i) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hab, fun h => haN (Finset.mem_of_mem_erase h)⟩
    rw [herase i hi, Finset.prod_insert haE, Finset.prod_insert hbE, hzN i hi, hza, hzb,
      norm_sub_rev (root n i), norm_sub_rev (root n i)]
    congr 2
    exact Finset.prod_congr rfl fun k hk => by rw [hzN k (Finset.mem_of_mem_erase hk)]
  have haI : a ∉ insert b N := by simp [hab, haN]
  unfold Δ
  rw [show (∏ i, ∏ j ∈ Finset.univ.erase i, ‖shifted n t i - shifted n t j‖) =
      ∏ i ∈ insert a (insert b N), ∏ j ∈ Finset.univ.erase i, ‖shifted n t i - shifted n t j‖ by
      rw [← huniv],
    Finset.prod_insert haI, Finset.prod_insert hbN, hrow_a, hrow_b, Finset.prod_congr rfl hrow,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod, hprod, h_neg]
  ring

lemma shifted_zero (n : ℕ) : shifted n 0 = root n := by
  ext k
  simp [shifted]

/-- **L5.** How `Δ` changes under the shift (uses L4). -/
lemma Δ_shifted (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (t : ℝ) :
    Δ (shifted n t) * h n 1 ^ 4 = Δ (root n) * (h n (1 + t) * h n (1 - t)) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_Δ_shifted_eq n hn heven
  rw [← shifted_zero n, hc t, hc 0, add_zero, sub_zero]
  ring

/-- **L6.** The first three terms of `(1 + t) ^ n + (1 - t) ^ n` bound it from below. The last
coefficient is `2 * n.choose 4`. The bound for the difference is what makes the induction work. -/
lemma le_pow_add_pow (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    2 + (n : ℝ) * (n - 1) * t ^ 2 + (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 12 * t ^ 4 ≤
        (1 + t) ^ n + (1 - t) ^ n ∧
      2 * (n : ℝ) * t + (n : ℝ) * (n - 1) * (n - 2) / 3 * t ^ 3 ≤ (1 + t) ^ n - (1 - t) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hc : 0 ≤ (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 12 := by
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · interval_cases n <;> norm_num
      · have : (3 : ℝ) ≤ n := by exact_mod_cast h3
        have h1 : (0 : ℝ) ≤ n - 1 := by linarith
        have h2 : (0 : ℝ) ≤ n - 2 := by linarith
        have h3 : (0 : ℝ) ≤ n - 3 := by linarith
        positivity
    have hA := mul_le_mul_of_nonneg_left ihA ht
    have hB := mul_le_mul_of_nonneg_left ihB ht
    have h5 := mul_nonneg hc (pow_nonneg ht 5)
    push_cast
    constructor
    · linear_combination ihA + hB
    · linear_combination ihB + hA + h5

/-- **L7, weak form.** The first three terms of `(1 - s) ^ n` bound it from above. -/
lemma one_sub_pow_le (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1 - s) ^ n ≤ 1 - n * s + (n : ℝ) * (n - 1) / 2 * s ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 hs')
    have hc : 0 ≤ (n : ℝ) * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | h1
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
        exact mul_nonneg (by linarith) (by linarith)
    have h3 := mul_nonneg hc (pow_nonneg hs 3)
    push_cast
    rw [pow_succ]
    nlinarith

/-- **L7.** The bound is strict for `n ≥ 3` and `0 < s ≤ 1`. -/
lemma one_sub_pow_lt (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    (1 - s) ^ n < 1 - n * s + (n : ℝ) * (n - 1) / 2 * s ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hstep := mul_le_mul_of_nonneg_right (one_sub_pow_le m s hs.le hs') (sub_nonneg.2 hs')
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3 : 0 < (m : ℝ) * (m - 1) * s ^ 3 :=
    mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hs 3)
  push_cast
  rw [pow_succ]
  nlinarith

lemma h_mul (n : ℕ) (heven : Even n) (x : ℝ) : h n x * (x ^ 2 - 1) = x ^ n - 1 := by
  simp only [h, pow_mul]
  rw [geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' heven.two_dvd]

/-- **L8.** The shift strictly increases the affected factor (uses L6 and L7). -/
lemma lt_h_mul_h (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ((n : ℝ) / 2) ^ 2 < h n (1 + t) * h n (1 - t) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht2 : 0 < t ^ 2 := by positivity
  have ht21 : t ^ 2 < 1 := by nlinarith
  have hD : 0 < t ^ 2 * (4 - t ^ 2) := mul_pos ht2 (by linarith)
  have hprod : h n (1 + t) * h n (1 - t) * (t ^ 2 * (4 - t ^ 2)) =
      (1 + t) ^ n + (1 - t) ^ n - 1 - (1 - t ^ 2) ^ n := by
    have h1 := h_mul n heven (1 + t)
    have h2 := h_mul n heven (1 - t)
    have h3 : (1 - t ^ 2) ^ n = (1 + t) ^ n * (1 - t) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    calc _ = -((h n (1 + t) * ((1 + t) ^ 2 - 1)) * (h n (1 - t) * ((1 - t) ^ 2 - 1))) := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  have h6 := (le_pow_add_pow n t ht.le).1
  have h7 := one_sub_pow_lt n (by omega) (t ^ 2) ht2 ht21.le
  have hcoef : 0 ≤ (n : ℝ) ^ 2 * (n - 2) * (n - 4) / 12 * t ^ 4 := by
    have h2 : (0 : ℝ) ≤ n - 2 := by linarith
    have h4 : (0 : ℝ) ≤ n - 4 := by linarith
    positivity
  refine lt_of_mul_lt_mul_right ?_ hD.le
  rw [hprod]
  linear_combination h6 + h7 + hcoef

/-! ### Assembly -/

lemma h_one (n : ℕ) (heven : Even n) : h n 1 = (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have : (m + m) / 2 = m := by omega
  simp [h, this]

/-- Moving the pair strictly increases `Δ`. -/
lemma pow_lt_Δ_shifted (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (n : ℝ) ^ n < Δ (shifted n t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key := Δ_shifted n hn heven t
  rw [Δ_root n (by omega), h_one n heven] at key
  have gain := lt_h_mul_h n hn heven t ht ht'
  have hsq : ((n : ℝ) / 2) ^ 4 < (h n (1 + t) * h n (1 - t)) ^ 2 := by
    calc ((n : ℝ) / 2) ^ 4 = (((n : ℝ) / 2) ^ 2) ^ 2 := by ring
      _ < _ := pow_lt_pow_left₀ gain (by positivity) (by norm_num)
  have : (n : ℝ) ^ n * ((n : ℝ) / 2) ^ 4 < Δ (shifted n t) * ((n : ℝ) / 2) ^ 4 := by
    rw [key]
    exact mul_lt_mul_of_pos_left hsq (by positivity)
  exact lt_of_mul_lt_mul_right this (by positivity)

/--
Is the maximum attained by the vertices of a regular polygon? For even $n$ these give
$\Delta = n^n$. Cambie, Hu and Tang showed on the problem page that for every even $n \ge 4$
the regular polygon is not a maximiser (see [So25] and [CDDHT26]).
-/
theorem erdos_1045.variants.even (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    (n : ℝ) ^ n < M n := by
  obtain ⟨t, ⟨ht, ht'⟩, hadm⟩ := exists_shifted_admissible n hn
  exact (pow_lt_Δ_shifted n hn heven t ht ht').trans_le
    (le_csSup (bddAbove_values n) ⟨_, hadm, rfl⟩)

end Erdos1045
