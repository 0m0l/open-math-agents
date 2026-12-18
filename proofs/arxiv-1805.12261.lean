import OMAStatements.S_arxiv_1805_12261
import Mathlib

namespace OMA.P1805

open OMA.S_arxiv_1805_12261

variable {A : Type*} [Ring A]

theorem ad_add (E a b : A) : adjoint E (a + b) = adjoint E a + adjoint E b := by
  unfold adjoint; noncomm_ring

theorem ad_zero (E : A) : adjoint E 0 = 0 := by
  unfold adjoint; simp

theorem ad_mul (E a b : A) : adjoint E (a * b) = adjoint E a * b + a * adjoint E b := by
  unfold adjoint; noncomm_ring

theorem ad_nsmul (E a : A) (n : ℕ) : adjoint E (n • a) = n • adjoint E a := by
  unfold adjoint
  rw [smul_sub, mul_smul_comm, smul_mul_assoc]

theorem ad_sum {ι : Type*} (E : A) (s : Finset ι) (f : ι → A) :
    adjoint E (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint E (f i) := by
  unfold adjoint
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem ad2_mul (E a b : A) : adjoint E (adjoint E (a * b)) =
    adjoint E (adjoint E a) * b + 2 • (adjoint E a * adjoint E b) +
      a * adjoint E (adjoint E b) := by
  rw [ad_mul, ad_add, ad_mul, ad_mul, two_smul]
  abel

theorem ad2_sym (E a b : A) : adjoint E (adjoint E (symmetricProduct a b)) =
    symmetricProduct (adjoint E (adjoint E a)) b + 2 • symmetricProduct (adjoint E a) (adjoint E b) +
      symmetricProduct a (adjoint E (adjoint E b)) := by
  unfold symmetricProduct
  rw [ad_add, ad_add, ad2_mul, ad2_mul, smul_add]
  abel

theorem main' {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [Algebra ℂ A]
    (rootVector : ι → L) (opposite : ι → ι) (h : L)
    (u v : ℕ → L →ₗ[ℂ] A) (E : A)
    (h0 : ∀ x, v 0 x = u 0 x)
    (h0' : ∀ x, adjoint E (v 0 x) = 0)
    (h1 : ∀ x, adjoint E (v 1 x) = u 1 x)
    (h1' : ∀ x, adjoint E (u 1 x) = 0)
    (h2 : ∀ x, adjoint E (adjoint E (v 2 x)) = (2 : ℕ) • u 2 x)
    (p q : ℕ) (hpq : p + q = 2) :
      adjoint E (adjoint E (∑ α : ι,
        symmetricProduct (v p ⁅h, rootVector α⁆) (v q ⁅rootVector (opposite α), h⁆))) =
      (2 : ℕ) • ∑ α : ι,
        symmetricProduct (u p ⁅h, rootVector α⁆) (u q ⁅rootVector (opposite α), h⁆) := by
  have term : ∀ x y : L, adjoint E (adjoint E (symmetricProduct (v p x) (v q y))) =
      (2 : ℕ) • symmetricProduct (u p x) (u q y) := by
    intro x y
    rw [ad2_sym]
    have hp : p = 0 ∧ q = 2 ∨ p = 1 ∧ q = 1 ∨ p = 2 ∧ q = 0 := by omega
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0' x, ad_zero, h2 y, h0 x]
      unfold symmetricProduct
      simp only [zero_mul, mul_zero, add_zero, zero_add, smul_zero, mul_smul_comm,
        smul_mul_assoc, smul_add]
    · rw [h1 x, h1 y, h1' x, h1' y]
      unfold symmetricProduct
      simp only [zero_mul, mul_zero, add_zero, zero_add]
    · rw [h0' y, ad_zero, h2 x, h0 y]
      unfold symmetricProduct
      simp only [zero_mul, mul_zero, add_zero, zero_add, smul_zero, mul_smul_comm,
        smul_mul_assoc, smul_add]
  rw [ad_sum, ad_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => term _ _

end OMA.P1805

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 h0' h1 h1' h2 p q hpq
  exact OMA.P1805.main' rootVector opposite h u v E h0 h0' h1 h1' h2 p q hpq
