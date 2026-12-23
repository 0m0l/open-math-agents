import OMAReductions.R_Green36_green_36_R1

-- Credit: @Oceanswave
/-! Automatic group-order lower bound and `1 / d` precision bridge (`Green36.green_36.R1.H1`). -/

open Filter
open scoped Pointwise Classical

theorem OMA.solution : OMA.R_Green36_green_36_R1.H1 := by
  intro h2 ε hε
  let d : ℕ := ⌈1 / ε⌉₊ + 1
  have z8 : 1 ≤ d := by omega
  have z4 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have z7 : (1 : ℝ) / (d : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ d by omega))
    rw [div_le_iff₀ z4]
    have z5 := (div_le_iff₀ hε).mp h1
    linarith
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hn1, H, hGrp, hFin, A, B, hHup, hABlo, hprop⟩ := h2 d (max N 1) z8
  have z1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have z0 : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le z1 (by linarith)
  have z3 : (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ≤ (n : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le z1 (by linarith)
  haveI : Fintype H := Fintype.ofFinite H
  let i0 : Fin n := ⟨0, hn1⟩
  have z2 : (A i0).card * (B i0).card ≤ Nat.card H := by
    rw [← hprop.1 i0, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ (A i0 + B i0)
  have z6 : (n : ℝ) ^ (2 - ε) ≤ (Nat.card H : ℝ) := by
    have h1 : (n : ℝ) ^ (2 - ε) ≤ ((A i0).card : ℝ) * ((B i0).card : ℝ) :=
      z0.trans (hABlo i0)
    have z5 : ((A i0).card : ℝ) * ((B i0).card : ℝ) ≤ (Nat.card H : ℝ) := by
      exact_mod_cast z2
    exact h1.trans z5
  refine ⟨n, (le_max_left N 1).trans hnN, H, hGrp, hFin, A, B, z6, hHup.trans z3, ?_, hprop⟩
  intro i
  exact z0.trans (hABlo i)
