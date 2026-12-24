import OMAStatements.S_mo_244587
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_244587.main := by
  refine ⟨?_, ?_⟩
  · intro k _ _
    refine ⟨?_, ?_⟩
    · intro f
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb⟩ := hq
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
      | monomial n a =>
        refine ⟨monomial (n+1) (a / (n+1)), ?_⟩
        rw [derivative_monomial]
        have h : ((n:k)+1) ≠ 0 := Nat.cast_add_one_ne_zero n
        simp [h]
    · intro f
      constructor
      · intro h
        exact ⟨_, eq_C_of_derivative_eq_zero h⟩
      · rintro ⟨c, rfl⟩
        exact derivative_C
  · intro k _ p _ hp
    have h2 : ∀ f : Polynomial k, ∀ n : ℕ, f.derivative.coeff (p * n + (p - 1)) = 0 := by
      intro f n
      have e : p * n + (p - 1) + 1 = p * (n+1) := by
        have := hp.pos
        rw [Nat.mul_add]; omega
      have c : (((p * n + (p - 1) : ℕ) : k) + 1) = 0 := by
        rw [← Nat.cast_add_one, e, CharP.cast_eq_zero_iff k p]
        exact dvd_mul_right _ _
      rw [coeff_derivative, c, mul_zero]
    refine ⟨?_, h2, ?_, ?_⟩
    · intro f
      constructor
      · intro h m hm
        cases m with
        | zero => exact absurd (dvd_zero p) hm
        | succ m =>
          have := congrArg (fun q => q.coeff m) h
          simp only [coeff_derivative, coeff_zero] at this
          rcases mul_eq_zero.1 this with h' | h'
          · exact h'
          · rw [← Nat.cast_add_one, CharP.cast_eq_zero_iff k p] at h'
            exact absurd h' hm
      · intro h
        ext m
        rw [coeff_derivative, coeff_zero]
        by_cases hm : p ∣ m+1
        · rw [← Nat.cast_add_one, (CharP.cast_eq_zero_iff k p _).2 hm, mul_zero]
        · rw [h _ hm, zero_mul]
    · apply LinearIndependent.of_comp (LinearMap.ker (derivative : Polynomial k →ₗ[k] Polynomial k)).subtype
      have := (basisMonomials k).linearIndependent.comp (fun n => p * n)
        (fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h)
      convert this using 1
      funext n
      simp [X_pow_eq_monomial]
    · rw [linearIndependent_iff']
      intro s g hg i hi
      have hg' : Submodule.Quotient.mk (p := LinearMap.range (derivative : Polynomial k →ₗ[k] Polynomial k))
          (∑ j ∈ s, g j • (X : Polynomial k) ^ (p * j + (p - 1))) = 0 := by
        rw [← hg, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply]
      rw [Submodule.Quotient.mk_eq_zero] at hg'
      obtain ⟨f, hf⟩ := hg'
      have := congrArg (fun q => q.coeff (p * i + (p - 1))) hf
      simp only [h2, finset_sum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this.symm
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        exact hj (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h)).symm
      · exact fun h => absurd hi h
