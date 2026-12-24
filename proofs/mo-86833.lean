import OMAStatements.S_mo_86833

open OMA.S_mo_86833

namespace OMA.P_mo_86833

open MeasureTheory intervalIntegral

lemma integral_char (m : ℤ) :
    ∫ α in (0:ℝ)..1, addChar (α * m) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [addChar]
  · have hc : (2 * Real.pi * Complex.I * m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, h]
    have hf : (fun α : ℝ => addChar (α * m)) =
        fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * m) * (α : ℂ)) := by
      funext α; simp only [addChar]; push_cast; ring_nf
    rw [hf, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * m * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; push_cast; ring
    rw [h1]; simp

end OMA.P_mo_86833

open OMA.P_mo_86833

theorem OMA.solution : type_of% @OMA.S_mo_86833.main := by
  intro k s P n
  refine ⟨?_, ?_⟩
  · have hexp : ∀ α : ℝ, (genFun P k α) ^ s * addChar (-α * n) =
        ∑ t : Fin s → Finset.Icc 1 P,
          addChar (α * (((∑ i, ((t i).val) ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ)) := by
      intro α
      have h1 : genFun P k α = ∑ x : Finset.Icc 1 P, addChar (α * ((x.val : ℕ) : ℝ) ^ k) := by
        unfold genFun
        exact (Finset.sum_coe_sort _ (fun x : ℕ => addChar (α * (x : ℝ) ^ k))).symm
      rw [h1, Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [addChar, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      simp only [mul_sub, Finset.mul_sum]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [integral_char, sub_eq_zero]
      rw [Finset.sum_boole]
      unfold reprCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 2
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact_mod_cast Iff.rfl
    · intro t _
      apply Continuous.intervalIntegrable
      unfold addChar
      fun_prop
  · intro ε _
    exact ⟨0, 1, one_pos, fun a q β hq hq0 _ _ => absurd (Nat.le_zero.mp hq) hq0⟩
