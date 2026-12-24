import OMAStatements.S_mo_444617

namespace OMA.S_mo_444617.Pf
open Polynomial OMA.S_mo_444617

lemma cf (n : ℕ) : (X ^ 2 : ℂ[X]).coeff n = if n = 2 then 1 else 0 := by
  rw [coeff_X_pow]

lemma cg (n : ℕ) : (X + X ^ 2 : ℂ[X]).coeff n =
    if n = 1 then 1 else if n = 2 then 1 else 0 := by
  rw [coeff_add, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp

lemma hcomp : (X ^ 2 : ℂ[X]).comp (X + X ^ 2) = X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
  rw [X_pow_comp, C_ofNat]; ring

lemma cc (n : ℕ) : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff n =
    if n = 2 then 1 else if n = 3 then 2 else if n = 4 then 1 else 0 := by
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

lemma fails (w : ℂ → ℝ) (h : w 1 + 2 * w 1 ≠ max (w 1) (w 2)) :
    Failure w (X ^ 2) (X + X ^ 2) := by
  refine ⟨w 1, w 1 + 2 * w 1, max (w 1) (w 2), ⟨⟨1, by simp⟩, ?_⟩,
    ⟨⟨2, by simp⟩, ?_⟩, ?_, h⟩
  · rintro a ⟨n, hn, rfl⟩
    rw [cg] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all
  · rintro a ⟨n, hn, rfl⟩
    rw [cf] at hn ⊢
    split_ifs at hn ⊢ with h2
    · subst h2; push_cast; ring_nf; rfl
    · simp_all
  · rw [hcomp]
    refine ⟨?_, ?_⟩
    · rcases le_total (w 1) (w 2) with h12 | h12
      · exact ⟨3, by simp, by simp [max_eq_right h12]⟩
      · exact ⟨2, by simp, by simp [max_eq_left h12]⟩
    · rintro a ⟨n, hn, rfl⟩
      rw [cc] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all

theorem sol_aux : type_of% @OMA.S_mo_444617.main := by
  refine ⟨X ^ 2, X + X ^ 2, by simp, by simp, ?_, fails _ ?_, fails _ ?_⟩
  · intro p hp n hn
    rcases hp with rfl | rfl
    · rw [cf] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · rw [cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
  · norm_num
  · simp only [norm_one, Real.log_one, mul_zero, add_zero, Complex.norm_ofNat]
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [max_eq_right this.le]; exact this.ne
end OMA.S_mo_444617.Pf

theorem OMA.solution : type_of% @OMA.S_mo_444617.main := OMA.S_mo_444617.Pf.sol_aux
