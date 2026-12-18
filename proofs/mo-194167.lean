import OMAStatements.S_mo_194167

open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_194167.main := by
  intro 𝕜 X Y _ _ _ _ _ _ _ ⟨A, _, e, he⟩
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨⊥, by simp, ⟨{
      toLinearEquiv := LinearEquiv.ofSubsingleton X (⊥ : Submodule 𝕜 Y)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }⟩⟩
  let φ : (X →L[𝕜] X) →L[𝕜] (Y →L[𝕜] Y) := A.toSubmodule.subtypeL.comp e.toContinuousLinearMap
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  have hmul (a b : X →L[𝕜] X) : φ (a * b) = φ a * φ b := congrArg Subtype.val (he a b)
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  obtain ⟨g, _, hgu⟩ := exists_dual_vector'' 𝕜 u
  have hP : φ (g.smulRight u) ≠ 0 := fun h0 =>
    smul_ne_zero (by simp [hgu, hu]) hu
      (DFunLike.congr_fun (hφ (h0.trans φ.map_zero.symm)) u)
  obtain ⟨w, hw⟩ : ∃ w, φ (g.smulRight u) w ≠ 0 := by
    by_contra! h; exact hP (by ext y; exact h y)
  let y₀ := φ (g.smulRight u) w
  let T : X →L[𝕜] Y := (apply 𝕜 Y w).comp (φ.comp (smulRightL 𝕜 X X g))
  let K : NNReal := ⟨‖φ‖ * ‖u‖ / ‖y₀‖, by positivity⟩
  have hbound (x : X) : ‖x‖ ≤ (K : ℝ) * ‖T x‖ := by
    obtain ⟨ℓ, hℓ, hℓx⟩ := exists_dual_vector'' 𝕜 x
    have hprod : ℓ.smulRight u * g.smulRight x = ℓ x • g.smulRight u := by
      ext z; simp [smul_smul, mul_comm]
    have htest : φ (ℓ.smulRight u) (T x) = ℓ x • y₀ := by
      change (φ (ℓ.smulRight u) * φ (g.smulRight x)) w = _
      rw [← hmul, hprod, map_smul]; rfl
    change ‖x‖ ≤ (‖φ‖ * ‖u‖ / ‖y₀‖) * ‖T x‖
    rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hw)]
    calc ‖x‖ * ‖y₀‖ = ‖ℓ x • y₀‖ := by
          rw [norm_smul, hℓx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
      _ = ‖φ (ℓ.smulRight u) (T x)‖ := by rw [htest]
      _ ≤ ‖φ (ℓ.smulRight u)‖ * ‖T x‖ := (φ _).le_opNorm _
      _ ≤ ‖φ‖ * ‖ℓ.smulRight u‖ * ‖T x‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖φ‖ * ‖u‖ * ‖T x‖ := by
          gcongr; rw [norm_smulRight_apply]; exact mul_le_of_le_one_left (norm_nonneg u) hℓ
  have hanti : AntilipschitzWith K T := AntilipschitzWith.of_le_mul_dist fun x z => by
    simpa [dist_eq_norm, map_sub] using hbound (x - z)
  have hclosed := hanti.isClosed_range T.uniformContinuous
  exact ⟨T.range, hclosed, ⟨T.equivRange hanti.injective hclosed⟩⟩
