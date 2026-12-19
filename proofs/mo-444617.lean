import OMAStatements.S_mo_444617
import Mathlib

namespace OMA.W258

open Polynomial

lemma cg (n : ℕ) : ((X + X ^ 2 : ℂ[X])).coeff n = if n = 1 ∨ n = 2 then 1 else 0 := by
  rcases n with _ | _ | _ | n <;> simp [coeff_X, coeff_X_pow]

lemma cf (n : ℕ) : ((X ^ 2 : ℂ[X])).coeff n = if n = 2 then 1 else 0 := by
  simp [coeff_X_pow]

lemma comp_eq : ((X ^ 2 : ℂ[X])).comp (X + X ^ 2) = X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  simp only [pow_comp, X_comp]; ring

lemma cfg (n : ℕ) : (((X ^ 2 : ℂ[X])).comp (X + X ^ 2)).coeff n =
    if n = 2 ∨ n = 4 then 1 else if n = 3 then 2 else 0 := by
  rw [comp_eq]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals simp [coeff_X_pow, coeff_X]

end OMA.W258

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  refine ⟨X ^ 2, X + X ^ 2, by simp [OMA.W258.cf], by simp [OMA.W258.cg], ?_, ?_, ?_⟩
  · intro p hp n hn
    rcases hp with rfl | hp
    · rw [OMA.W258.cf] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · rw [Set.mem_singleton_iff] at hp; subst hp
      rw [OMA.W258.cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
  · refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · refine ⟨⟨1, by simp [OMA.W258.cg], by simp [OMA.W258.cg]⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · refine ⟨⟨2, by simp [OMA.W258.cf], by simp [OMA.W258.cf]; norm_num⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cf] at hn ⊢; split_ifs at hn ⊢ with h <;> simp_all; norm_num
    · refine ⟨⟨3, by rw [OMA.W258.cfg]; norm_num, by rw [OMA.W258.cfg]; norm_num⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cfg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
  · refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨1, by simp [OMA.W258.cg], by simp [OMA.W258.cg]⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cg] at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    · refine ⟨⟨2, by simp [OMA.W258.cf], by simp [OMA.W258.cf]⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cf] at hn ⊢; split_ifs at hn ⊢ with h <;> simp_all
    · refine ⟨⟨3, by rw [OMA.W258.cfg]; norm_num, by rw [OMA.W258.cfg]; norm_num⟩, ?_⟩
      rintro a ⟨n, hn, rfl⟩
      rw [OMA.W258.cfg] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
      exact Real.log_nonneg (by norm_num)
    · exact (Real.log_pos (by norm_num)).ne

