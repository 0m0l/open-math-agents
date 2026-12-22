import OMAStatements.S_mo_102819
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_102819.main := by
  intro p _ f
  have hc (n : ℕ) : ((n : ZMod p) = 0) ↔ p ∣ n := CharP.cast_eq_zero_iff _ _ _
  constructor
  · constructor
    · intro h n hn
      obtain _ | m := n
      · simp at hn
      · have e := congrArg (fun q => q.coeff m) h
        simp only [coeff_derivative, coeff_zero] at e
        exact (mul_eq_zero.mp e).resolve_right (by simpa using mt (hc (m+1)).mp hn)
    · intro h
      ext n
      rw [coeff_derivative, coeff_zero, ← Nat.cast_succ]
      by_cases hd : p ∣ n+1
      · rw [(hc _).mpr hd, mul_zero]
      · simp [h _ hd]
  · constructor
    · rintro ⟨g, rfl⟩ n hn
      rw [coeff_derivative, ← Nat.cast_succ, (hc _).mpr hn, mul_zero]
    · intro h
      classical
      use ∑ n ∈ f.support, monomial (n+1) (f.coeff n / (n+1 : ℕ))
      rw [map_sum]
      conv_rhs => rw [f.as_sum_support]
      apply Finset.sum_congr rfl
      intro n hn
      rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀]
      intro e
      exact mem_support_iff.mp hn (h n ((hc _).mp e))
