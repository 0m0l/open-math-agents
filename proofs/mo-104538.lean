import OMAStatements.S_mo_104538

theorem OMA.solution : type_of% @OMA.S_mo_104538.main := by
  intro V W _ _ _ _ NefV AmpleV EffV NefW AmpleW EffW
    nef_smul ample_smul nef_add_ample _ _ pull pull_nef pull_ample pull_eff
  have ample_sub (D A E : V) (k h : ℚ)
      (hD : D ∈ NefV) (hA : A ∈ AmpleV) (hk : 0 < k) (hkh : k < h)
      (heq : k • D = A + E) : D - (1 / h) • E ∈ AmpleV := by
    have hh : 0 < h := lt_trans hk hkh
    have hs : h • D = (h - k) • D + (A + E) := by
      rw [← heq, ← add_smul, sub_add_cancel]
    have hm : h • D - E ∈ AmpleV := by
      rw [hs, ← add_assoc, add_sub_cancel_right]
      exact nef_add_ample _ _ (nef_smul _ _ (sub_nonneg.mpr hkh.le) hD) hA
    have he : (1 / h : ℚ) • (h • D - E) = D - (1 / h) • E := by
      rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hh.ne', one_smul]
    rw [← he]
    exact ample_smul _ _ (one_div_pos.mpr hh) hm
  refine ⟨?_, ample_sub, ?_⟩
  · intro D hD
    constructor
    · rintro ⟨k, A, E, hk, hA, hE, heq⟩
      have hkh : k < k + 1 := lt_add_of_pos_right k zero_lt_one
      exact ⟨1 / (k + 1), E, one_div_pos.mpr (lt_trans hk hkh), hE,
        ample_sub D A E k (k + 1) hD hA hk hkh heq⟩
    · rintro ⟨ε, E, hε, hE, hA⟩
      refine ⟨ε⁻¹, ε⁻¹ • (D - ε • E), E, inv_pos.mpr hε,
        ample_smul _ _ (inv_pos.mpr hε) hA, hE, ?_⟩
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, sub_add_cancel]
  · rintro D hD ⟨k, A, E, hk, hA, hE, heq⟩
    refine ⟨pull_nef D hD, k, pull A, pull E, hk, pull_ample A hA, pull_eff E hE, ?_⟩
    simpa only [map_smul, map_add] using congrArg (fun x : V => pull x) heq
