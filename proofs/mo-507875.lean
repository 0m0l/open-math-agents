import OMAStatements.S_mo_507875
import Mathlib

open OMA.S_mo_507875 in
theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y hdet hx hy
  have key : ∀ σ : Equiv.Perm (Fin n), ∏ i, (mob a b c d (x i) - mob a b c d (y (σ i))) =
      (∏ i, (x i - y (σ i))) / ((∏ i, (c * x i + d)) * ∏ i, (c * y i + d)) := by
    intro σ
    have h1 : ∀ i, mob a b c d (x i) - mob a b c d (y (σ i)) =
        (x i - y (σ i)) / ((c * x i + d) * (c * y (σ i) + d)) := by
      intro i; unfold mob; have := hx i; have := hy (σ i)
      rw [div_sub_div _ _ (hx i) (hy (σ i))]; congr 1; linear_combination (x i - y (σ i)) * hdet
    simp only [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    congr 2
    exact Equiv.prod_comp σ (fun j => c * y j + d)
  have hD : (∏ i, (c * x i + d)) * ∏ i, (c * y i + d) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i) (Finset.prod_ne_zero_iff.mpr fun i _ => hy i)
  unfold Harmonic
  simp only [key, ← Finset.sum_div, div_eq_zero_iff, hD, or_false]
