import OMAStatements.S_mo_455194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  intro ι _ _ hcard
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι from hcard)
  refine ⟨fun p i => if i = i₁ then 1 + 3 * ((p i₁ - p i₀) ^ 2) ^ ((3 : ℝ)⁻¹) else 1, ?_, ?_,
    fun t _ => t, fun t i => if i = i₁ then t + t ^ 3 else t, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases h : i = i₁
    · simp only [if_pos h]
      exact continuous_const.add (continuous_const.mul
        ((((continuous_apply i₁).sub (continuous_apply i₀)).pow 2).rpow_const
          (fun _ => Or.inr (by positivity))))
    · simp only [if_neg h]
      exact continuous_const
  · intro p i
    show (if i = i₁ then 1 + 3 * ((p i₁ - p i₀) ^ 2) ^ ((3 : ℝ)⁻¹) else (1 : ℝ)) ≠ 0
    split_ifs
    · positivity
    · exact one_ne_zero
  · rfl
  · funext i
    show (if i = i₁ then (0 : ℝ) + 0 ^ 3 else 0) = 0
    split_ifs <;> norm_num
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hv : (if i = i₁ then 1 + 3 * ((t - t) ^ 2) ^ ((3 : ℝ)⁻¹) else (1 : ℝ)) = 1 := by
      split_ifs
      · rw [sub_self, zero_pow two_ne_zero, Real.zero_rpow (by norm_num)]
        ring
      · rfl
    exact (hasDerivAt_id' t).congr_deriv hv.symm
  · intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = i₁
    · have hv : (if i = i₁ then
          1 + 3 * (((if i₁ = i₁ then t + t ^ 3 else t) - (if i₀ = i₁ then t + t ^ 3 else t)) ^ 2) ^
            ((3 : ℝ)⁻¹)
          else (1 : ℝ)) = 1 + 3 * t ^ 2 := by
        rw [if_pos h, if_pos rfl, if_neg hne]
        have e : ((t + t ^ 3 - t) ^ 2 : ℝ) = (t ^ 2) ^ 3 := by ring
        have k : ((t ^ 2) ^ 3 : ℝ) ^ ((3 : ℝ)⁻¹) = t ^ 2 := by
          rw [← Real.rpow_natCast (t ^ 2) 3, ← Real.rpow_mul (sq_nonneg t)]
          norm_num
        rw [e, k]
      have hd : HasDerivAt (fun x : ℝ => x + x ^ 3) (1 + 3 * t ^ 2) t := by
        refine ((hasDerivAt_id' t).add (hasDerivAt_pow 3 t)).congr_deriv ?_
        norm_num
      have hf : (fun x : ℝ => (if i = i₁ then x + x ^ 3 else x)) = fun x => x + x ^ 3 := by
        funext x
        rw [if_pos h]
      show HasDerivAt (fun x : ℝ => (if i = i₁ then x + x ^ 3 else x)) _ t
      rw [hf]
      exact hd.congr_deriv hv.symm
    · have hv : (if i = i₁ then
          1 + 3 * (((if i₁ = i₁ then t + t ^ 3 else t) - (if i₀ = i₁ then t + t ^ 3 else t)) ^ 2) ^
            ((3 : ℝ)⁻¹)
          else (1 : ℝ)) = 1 := if_neg h
      have hf : (fun x : ℝ => (if i = i₁ then x + x ^ 3 else x)) = fun x => x := by
        funext x
        rw [if_neg h]
      show HasDerivAt (fun x : ℝ => (if i = i₁ then x + x ^ 3 else x)) _ t
      rw [hf]
      exact (hasDerivAt_id' t).congr_deriv hv.symm
  · intro h
    have h1 : (1 : ℝ) = if i₁ = i₁ then 1 + 1 ^ 3 else 1 := congrFun (congrFun h 1) i₁
    rw [if_pos rfl] at h1
    norm_num at h1
