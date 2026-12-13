import OMAStatements.S_mo_413518

open OMA.S_mo_413518
open scoped InnerProductSpace BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hbound htrace n m
  let E := fun i j => rankOne (e i) (e j)
  change τ (E n m) = 0
  have happ (i j : ℕ) (x : H) : E i j x = ⟪e j, x⟫_ℂ • e i := rfl
  have hinner := orthonormal_iff_ite.mp he
  have hmul (i j k l : ℕ) :
      E i j * E k l = if j = k then E i l else 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change E i j (E k l x) = _
    rw [happ, happ, inner_smul_right, hinner]
    by_cases h : j = k
    · simp [h, happ]
    · simp [h]
  have hdiag (i j : ℕ) : τ (E i i) = τ (E j j) := by
    simpa only [hmul, if_true, eq_self_iff_true] using htrace (E i j) (E j i)
  have hproj (s : Finset ℕ) : ‖∑ i ∈ s, E i i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, sum_apply]
    simp only [happ]
    let c : ℕ → ℂ := fun i => ⟪e i, x⟫_ℂ
    let y : H := ∑ i ∈ s, c i • e i
    change ‖y‖ ≤ ‖x‖
    have hy : ⟪y, y⟫_ℂ = ⟪y, x⟫_ℂ := by
      calc
        ⟪y, y⟫_ℂ = ∑ i ∈ s, star (c i) * c i := he.inner_sum c c s
        _ = ⟪y, x⟫_ℂ := by
          simp only [y, sum_inner, inner_smul_left, starRingEnd_apply, c]
    have h := norm_inner_le_norm (𝕜 := ℂ) y x
    rw [← hy, inner_self_eq_norm_sq_to_K] at h
    change ‖((‖y‖ : ℝ) : ℂ) ^ 2‖ ≤ ‖y‖ * ‖x‖ at h
    have hsq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y)] using h
    by_contra! hlt
    have hpos := mul_pos (lt_of_le_of_lt (norm_nonneg x) hlt) (sub_pos.mpr hlt)
    nlinarith only [hpos, hsq]
  have hall (k : ℕ) : (k : ℝ) * ‖τ (E n n)‖ ≤ max C 0 := by
    let P := ∑ i ∈ Finset.range k, E i i
    have h : ‖τ P‖ ≤ max C 0 * 1 :=
      (hbound P).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg P)).trans
        (mul_le_mul_of_nonneg_left (hproj (Finset.range k)) (le_max_right C 0)))
    change ‖τ (∑ i ∈ Finset.range k, E i i)‖ ≤ max C 0 * 1 at h
    rw [map_sum] at h
    simpa only [hdiag _ n, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast, mul_one] using h
  have hzero : τ (E n n) = 0 := by
    by_contra hne
    have hp := norm_pos_iff.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 / ‖τ (E n n)‖)
    exact (not_lt_of_ge (hall k)) ((div_lt_iff₀ hp).mp hk)
  by_cases h : n = m
  · subst m
    exact hzero
  · simpa only [hmul, eq_self_iff_true, if_true, if_neg (Ne.symm h), map_zero] using htrace (E n n) (E n m)
