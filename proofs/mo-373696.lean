import OMAStatements.S_mo_373696
import Mathlib

namespace OMA_H_S
open Polynomial

lemma co {K : Type} [CommRing K] {ι : Type} (s : Finset ι) (α : ι → K) :
    (∏ j ∈ s, (1 - C (α j) * X)).coeff 0 = 1 ∧ (∏ j ∈ s, (1 - C (α j) * X)).coeff 1 = -∑ j ∈ s, α j := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · simp [mul_coeff_zero, ih.1]
    · rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, ih.1, ih.2]
      ring

lemma main1 (K : Type) [CommRing K] [IsDomain K] (b : ℕ) (α : Fin b → K) (h : ∀ j, α j ≠ 0) :
    (∏ j : Fin b, (1 - C (α j) * X)).natDegree = b := by
  have h1 : ∀ j, (1 - C (α j) * X).natDegree = 1 := by
    intro j
    have : (1 - C (α j) * X) = C (-α j) * X + C 1 := by
      rw [C_neg, C_1]; ring
    rw [this, natDegree_linear (neg_ne_zero.mpr (h j))]
  rw [natDegree_prod]
  · simp [h1]
  · intro j _ h0
    have := h1 j
    rw [h0] at this
    simp at this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_373696.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ b α h
    exact ⟨OMA_H_S.main1 K b α h, (OMA_H_S.co _ α).1, (OMA_H_S.co _ α).2⟩
  · intro K _ _ b₁ b₂ α β hα hβ h
    refine ⟨?_, ?_⟩
    · have := congrArg Polynomial.natDegree h
      rwa [OMA_H_S.main1 K b₁ α hα, OMA_H_S.main1 K b₂ β hβ] at this
    · have := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [(OMA_H_S.co _ α).2, (OMA_H_S.co _ β).2] at this
      exact neg_injective this
  · intro g hg
    exact ⟨Int.alternating_sum_range_choose_of_ne (by omega), Nat.choose_one_right _⟩
  · intro g
    exact Nat.sum_range_choose _
