import Mathlib

/-!
# Quasi-Assouad dimension of self-similar sets on the real line

Source: https://arxiv.org/pdf/2606.28830#page=7
Credit: @SkylerIreland

Let `m ≥ 1` and `f_i(x) = a_i x + b_i` with `a_i, b_i ∈ ℝ` and `0 < |a_i| < 1` for `1 ≤ i ≤ m`.
Let `K` be the unique nonempty compact set with `K = ⋃ f_i(K)` and put `s = dim_H K`. For bounded
`A ⊂ ℝ`, let `N_r(A)` be the fewest closed intervals of length `2r` covering `A`. Is it true that
for every `δ, ε > 0` there is `C < ∞` such that `N_r(K ∩ [x - R, x + R]) ≤ C (R/r)^(s + ε)` for all
`x ∈ K` and `0 < r ≤ R^(1+δ) < R < 1`? Exact overlaps and unequal contraction ratios are allowed.

The maps are indexed by `Fin m`. The statement is made for every nonempty compact `K` with
`K = ⋃ f_i(K)`, that is for the unique one. `N_r(A)` is the least `k` such that `k` intervals
`[c - r, c + r]` cover `A`, and `s` is the Hausdorff dimension `dimH K` as a real number.
-/

namespace OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080

/-- `N_r(A)`: the fewest closed intervals of length `2r` covering `A`. -/
noncomputable def N (r : ℝ) (A : Set ℝ) : ℕ :=
  sInf {k | ∃ c : Fin k → ℝ, A ⊆ ⋃ j, Set.Icc (c j - r) (c j + r)}

theorem main : ∀ m : ℕ, 1 ≤ m → ∀ a b : Fin m → ℝ, (∀ i, 0 < |a i| ∧ |a i| < 1) →
    ∀ K : Set ℝ, IsCompact K → K.Nonempty → K = ⋃ i, (fun x => a i * x + b i) '' K →
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x ∈ K, ∀ r R : ℝ, 0 < r → r ≤ R ^ (1 + δ) →
        R ^ (1 + δ) < R → R < 1 →
          (N r (K ∩ Set.Icc (x - R) (x + R)) : ℝ) ≤ C * (R / r) ^ ((dimH K).toReal + ε) := by
  sorry

end OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080
