import OMAStatements.S_arxiv_1805_12261
import Mathlib

open OMA.S_arxiv_1805_12261 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 hv0 hv1 hu1 hv2 p q hpq
  have Dadd : ∀ a b : A, adjoint E (a + b) = adjoint E a + adjoint E b := by
    intro a b; unfold adjoint; noncomm_ring
  have Dzero : adjoint E (0 : A) = 0 := by unfold adjoint; noncomm_ring
  have Dmul : ∀ a b : A, adjoint E (a * b) = adjoint E a * b + a * adjoint E b := by
    intro a b; unfold adjoint; noncomm_ring
  let D : A →+ A := { toFun := adjoint E, map_zero' := Dzero, map_add' := Dadd }
  have Dsum : ∀ f : ι → A, adjoint E (∑ α, f α) = ∑ α, adjoint E (f α) := by
    intro f
    exact map_sum D f Finset.univ
  have term : ∀ x y : L, adjoint E (adjoint E (symmetricProduct (v p x) (v q y))) =
      (2 : ℕ) • symmetricProduct (u p x) (u q y) := by
    intro x y
    have hu0 : ∀ x, adjoint E (u 0 x) = 0 := by
      intro x; rw [← h0]; exact hv0 x
    have hp : p ≤ 2 := by omega
    interval_cases p
    · obtain rfl : q = 2 := by omega
      simp only [symmetricProduct, Dadd, Dmul, hv0, hv2, Dzero, zero_mul, mul_zero, add_zero,
        zero_add, h0, hu0, smul_zero]
      simp only [two_nsmul, mul_add, add_mul]
      abel
    · obtain rfl : q = 1 := by omega
      simp only [symmetricProduct, Dadd, Dmul, hv1, hu1, Dzero, zero_mul, mul_zero, add_zero,
        zero_add]
      simp only [two_nsmul]
      abel
    · obtain rfl : q = 0 := by omega
      simp only [symmetricProduct, Dadd, Dmul, hv0, hv2, Dzero, zero_mul, mul_zero, add_zero,
        zero_add, h0, hu0, smul_zero]
      simp only [two_nsmul, mul_add, add_mul]
      abel
  rw [Dsum, Dsum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun α _ => term _ _)
