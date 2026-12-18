import OMAStatements.S_mo_123085
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR l u
  have hL : ∀ i, (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    have hdu : diagonal d *ᵥ u = fun j => d j * u j := funext (mulVec_diagonal d u)
    rw [hdu]
    simp only [mulVec, dotProduct, hR]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have hdj : d j ≠ 0 := (hd j).ne'
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, hL]
  constructor
  · intro h i
    have hdi : d i ≠ 0 := (hd i).ne'
    have hi := (div_eq_iff hdi).mp (h i)
    rw [hi]
    ring
  · intro h i
    have hdi : d i ≠ 0 := (hd i).ne'
    apply (div_eq_iff hdi).mpr
    rw [h i]
    ring
