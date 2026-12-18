import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2
import Mathlib

/-!
# Reduction of 100%-Distinct Zeta Zeros Integer Core to Simple Zeros (`Ns ≤ Nd`)

Refines `riemannZeta.distinct_prop_one_hundred.R2.H2` by:
1. Unconditionally discharging the trivial boundary case `j = 1` (`0 * N ≤ 1 * Nd`).
2. Eliminating truncated `ℕ` subtraction `j - 1` by reindexing `j = k + 2` (`k : ℕ`).
3. Separating the structural count monotonicity `Ns riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T)`
   (`H1`, every simple zero is a distinct zero) from the subtraction-free 100%-simple-zeros
   integer core `(k + 1) * N ≤ (k + 2) * Ns` (`H2`).
-/

open ZetaZeros

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2

/-- Every simple zero of `riemannZeta` in `[T, 2 * T]` is a distinct zero (`Ns ≤ Nd`). -/
def H1 : Prop :=
  ∀ T : ℝ, 1 ≤ T → Ns riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T)

/-- Subtraction-free 100%-simple-zeros integer core: for every `k : ℕ`, eventually
`(k + 1) * N(T, 2T) ≤ (k + 2) * Ns(T, 2T)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R2.H2 := by
  intro h1 h2 j hj
  rcases eq_or_lt_of_le hj with rfl | hj2
  · refine ⟨1, fun T _ => ?_⟩
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
    obtain ⟨T₀, hT₀⟩ := h2 k
    refine ⟨max T₀ 1, fun T hT => ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_right T₀ 1) hT
    have hT0 : T₀ ≤ T := le_trans (le_max_left T₀ 1) hT
    have hns := hT₀ T hT0
    have hle := h1 T hT1
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    exact le_trans hns (Nat.mul_le_mul_left (k + 2) hle)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2
