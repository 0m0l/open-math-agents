import OMAStatements.S_mo_455194

open OMA.S_mo_455194

namespace OMA.P_mo_455194

lemma pow_identity (t : ℝ) : |t ^ (3 : ℕ)| ^ (2 / 3 : ℝ) = t ^ (2 : ℕ) := by
  rw [abs_pow]
  calc
    (|t| ^ (3 : ℕ)) ^ (2 / 3 : ℝ) = |t| ^ ((3 : ℝ) * (2 / 3)) := by
      simpa using (Real.rpow_natCast_mul (abs_nonneg t) 3 (2 / 3 : ℝ)).symm
    _ = |t| ^ (2 : ℝ) := by norm_num
    _ = t ^ (2 : ℕ) := by rw [Real.rpow_two]; exact sq_abs t

end OMA.P_mo_455194

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  intro ι _ _ hcard
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
  let f : (ι → ℝ) → (ι → ℝ) := fun p i =>
    if i = b then 1 + 3 * |p b - p a| ^ (2 / 3 : ℝ) else 1
  let g₁ : ℝ → (ι → ℝ) := fun t _ => t
  let g₂ : ℝ → (ι → ℝ) := fun t i => if i = b then t + t^3 else t
  have hz : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  refine ⟨f, ?_, ?_, g₁, g₂, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    by_cases hi : i = b
    · simp only [f, hi, if_true]
      exact continuous_const.add (continuous_const.mul
        ((Real.continuous_rpow_const (by norm_num : 0 ≤ (2 / 3 : ℝ))).comp
          ((continuous_apply b).sub (continuous_apply a)).abs))
    · simpa [f, hi] using (continuous_const : Continuous (fun _ : ι → ℝ => (1 : ℝ)))
  · intro p i
    by_cases hi : i = b
    · simp only [f, hi, if_true]
      have hp := Real.rpow_nonneg (abs_nonneg (p b - p a)) (2 / 3 : ℝ)
      linarith
    · simp [f, hi]
  · rfl
  · funext i
    simp [g₂]
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    simpa [f, g₁, hz] using (hasDerivAt_id' (𝕜 := ℝ) (x := t))
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = b
    · have he : t + t^3 - t = t^3 := by ring
      simp only [f, g₂, hi, if_true, hab, if_false, he, OMA.P_mo_455194.pow_identity]
      convert (hasDerivAt_id' (𝕜 := ℝ) (x := t)).add
        ((hasDerivAt_id' (𝕜 := ℝ) (x := t)).pow 3) using 1 <;> first | rfl | norm_num
    · simpa [g₂, f, hi] using (hasDerivAt_id' (𝕜 := ℝ) (x := t))
  · intro h
    have he := congrFun (congrFun h 1) b
    norm_num [g₁, g₂] at he
