import OMAStatements.S_mo_222571

open OMA.S_mo_222571

namespace OMA.P_mo_222571

open scoped MatrixGroups UpperHalfPlane Modular unitInterval Topology
open Complex UpperHalfPlane ModularGroup Set Filter Topology

section OrbitRel

lemma orbitRel_iff (p q : HyperbolicThree) :
    letI := projectiveAction
    (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) p q ↔
      (∃ g : SL(2, ℤ), g • q.1 = p.1) ∧ q.2 = p.2 := by
  letI := projectiveAction
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    refine ⟨⟨γ, rfl⟩, rfl⟩
  · rintro ⟨⟨γ, h1⟩, h2⟩
    refine ⟨QuotientGroup.mk γ, ?_⟩
    exact Prod.ext h1 h2

lemma quot_mk_eq_iff (p q : HyperbolicThree) :
    letI := projectiveAction
    (Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) p : ModularQuotient) =
      Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) q ↔
      (∃ g : SL(2, ℤ), g • q.1 = p.1) ∧ q.2 = p.2 := by
  letI := projectiveAction
  rw [Quotient.eq, orbitRel_iff]

lemma quot_mk_smul (g : SL(2, ℤ)) (z : ℍ) (r : ℝ) :
    letI := projectiveAction
    (Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) (g • z, r) : ModularQuotient) =
      Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) (z, r) := by
  rw [quot_mk_eq_iff]
  exact ⟨⟨g, rfl⟩, rfl⟩

end OrbitRel

section QuotientMap

lemma properlyDiscontinuousSMul_SL2Z : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  constructor
  intro K L hK hL
  have hpd := (properlyDiscontinuousSL2ZRange.finite_disjoint_inter_image hK hL)
  let φ : SL(2, ℤ) → 𝒮ℒ := fun g =>
    ⟨Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g),
      ⟨g, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    have h' : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g₁) =
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g₂) :=
      congrArg Subtype.val h
    ext i j
    have hij := congrFun (congrFun (congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ)) h') i) j
    simpa [Matrix.SpecialLinearGroup.toGL] using hij
  refine hpd.preimage hφ_inj.injOn |>.subset ?_
  intro g hg
  exact hg

lemma im_smul_le_of_bounds {z : ℍ} {m M : ℝ} (hm0 : 0 < m) (hm : m ≤ z.im) (hM : z.im ≤ M)
    (g : SL(2, ℤ)) : (g • z).im ≤ max M (1 / m) := by
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
      simpa [hc, isCoprime_zero_left, Int.isUnit_iff] using bottom_row_coprime g
    have hden : normSq (denom g z) = 1 := by
      rcases hd with hd | hd <;> simp [denom, hc, hd]
    rw [ModularGroup.im_smul_eq_div_normSq, hden, div_one]
    exact le_trans hM (le_max_left _ _)
  · have hc1 : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by
      have : (1 : ℤ) ≤ |g 1 0| := Int.one_le_abs hc
      exact_mod_cast this
    have hc2 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      nlinarith [sq_abs (g 1 0 : ℝ)]
    have hden : z.im ^ 2 ≤ normSq (denom g z) := by
      have h1 := z.c_mul_im_sq_le_normSq_denom g
      have h2 : z.im ^ 2 ≤ ((g 1 0 : ℝ) * z.im) ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg z.im]
      exact le_trans h2 h1
    have hpos : 0 < normSq (denom g z) := normSq_denom_pos g z.im_ne_zero
    have him : (g • z).im ≤ 1 / z.im := by
      rw [ModularGroup.im_smul_eq_div_normSq, div_le_div_iff₀ hpos z.im_pos]
      nlinarith
    have hm' : 1 / z.im ≤ 1 / m := one_div_le_one_div_of_le hm0 hm
    exact le_trans (le_trans him hm') (le_max_right _ _)

lemma locallyFinite_smul_fd : LocallyFinite (fun g : SL(2, ℤ) => (g • ·) '' (𝒟 : Set ℍ)) := by
  haveI : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := properlyDiscontinuousSMul_SL2Z
  intro z
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds z
  have hK_ne : K.Nonempty := ⟨z, mem_of_mem_nhds hK_nhds⟩
  obtain ⟨w₁, hw₁K, hw₁_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_im.continuousOn
  obtain ⟨w₂, hw₂K, hw₂_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_im.continuousOn
  let Y : ℝ := max w₂.im (1 / w₁.im)
  refine ⟨K, hK_nhds, ?_⟩
  have hfin := properlyDiscontinuousSMul_SL2Z.finite_disjoint_inter_image
    (isCompact_truncatedFundamentalDomain Y) hK_comp
  refine hfin.subset ?_
  intro g hg
  rcases hg with ⟨x, ⟨τ, hτ, rfl⟩, hxK⟩
  refine ⟨g • τ, ⟨τ, ⟨hτ, ?_⟩, rfl⟩, hxK⟩
  have hτ_eq : τ = g⁻¹ • (g • τ) := by simp
  rw [hτ_eq]
  exact im_smul_le_of_bounds w₁.im_pos (hw₁_min hxK) (hw₂_max hxK) g⁻¹

noncomputable def fdQuotMap : ↥𝒟 × ℝ → ModularQuotient :=
  letI := projectiveAction
  fun p => Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree) (p.1.1, p.2)

lemma isQuotientMap_fdQuotMap : IsQuotientMap fdQuotMap := by
  letI := projectiveAction
  let π : HyperbolicThree → ModularQuotient :=
    Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree)
  have hsurj : Function.Surjective fdQuotMap := by
    intro x
    obtain ⟨⟨z, r⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, hg⟩ := exists_smul_mem_fd z
    refine ⟨(⟨g • z, hg⟩, r), ?_⟩
    exact quot_mk_smul g z r
  rw [isQuotientMap_iff_isClosed]
  refine ⟨hsurj, fun s => ⟨fun hs => hs.preimage ?_, fun hpre => ?_⟩⟩
  · exact continuous_quot_mk.comp (continuous_subtype_val.prodMap continuous_id)
  · rw [isClosed_coinduced]
    let F : Set HyperbolicThree := π ⁻¹' s
    have hF_inv : ∀ (g : SL(2, ℤ)) (p : HyperbolicThree), (g • p.1, p.2) ∈ F ↔ p ∈ F := by
      intro g p
      simp only [F, mem_preimage]
      have : π (g • p.1, p.2) = π p := quot_mk_smul g p.1 p.2
      rw [this]
    have hF_fd : IsClosed (F ∩ (𝒟 ×ˢ (univ : Set ℝ))) := by
      have hEmb : IsClosedEmbedding (fun p : ↥𝒟 × ℝ => ((p.1 : ℍ), p.2)) :=
        isClosed_fd.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
      have hImg : (fun p : ↥𝒟 × ℝ => ((p.1 : ℍ), p.2)) '' (fdQuotMap ⁻¹' s) =
          F ∩ (𝒟 ×ˢ (univ : Set ℝ)) := by
        ext ⟨z, r⟩
        constructor
        · rintro ⟨⟨⟨z', hz'⟩, r'⟩, hmem, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨hmem, hz', trivial⟩
        · rintro ⟨hmem, hz, -⟩
          exact ⟨(⟨z, hz⟩, r), hmem, rfl⟩
      rw [← hImg]
      exact hEmb.isClosedMap _ hpre
    have hlf : LocallyFinite (fun g : SL(2, ℤ) => ((g • ·) '' (𝒟 : Set ℍ)) ×ˢ (univ : Set ℝ)) := by
      have h1 := locallyFinite_smul_fd.preimage_continuous (continuous_fst : Continuous (Prod.fst : HyperbolicThree → ℍ))
      refine h1.subset ?_
      intro g ⟨z, r⟩ hz
      exact hz.1
    have hF_eq : F = ⋃ g : SL(2, ℤ), (F ∩ (((g • ·) '' (𝒟 : Set ℍ)) ×ˢ (univ : Set ℝ))) := by
      ext ⟨z, r⟩
      constructor
      · intro hzr
        obtain ⟨g, hg⟩ := exists_smul_mem_fd z
        refine mem_iUnion.mpr ⟨g⁻¹, hzr, ⟨g • z, hg, by simp⟩, trivial⟩
      · intro hzr
        rcases mem_iUnion.mp hzr with ⟨g, hmem, -⟩
        exact hmem
    change IsClosed F
    rw [hF_eq]
    refine (hlf.subset (fun g => inter_subset_right)).isClosed_iUnion fun g => ?_
    let φ : HyperbolicThree ≃ₜ HyperbolicThree :=
      (Homeomorph.smul (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g))).prodCongr (Homeomorph.refl ℝ)
    have hEq : F ∩ (((g • ·) '' (𝒟 : Set ℍ)) ×ˢ (univ : Set ℝ)) =
        φ '' (F ∩ (𝒟 ×ˢ (univ : Set ℝ))) := by
      ext ⟨z, r⟩
      constructor
      · rintro ⟨hzr, ⟨τ, hτ, rfl⟩, -⟩
        refine ⟨(τ, r), ⟨(hF_inv g (τ, r)).mp hzr, hτ, trivial⟩, rfl⟩
      · rintro ⟨⟨τ, r'⟩, ⟨hτr, hτ, -⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨(hF_inv g (τ, r')).mpr hτr, ⟨τ, hτ, rfl⟩, trivial⟩
    rw [hEq]
    exact φ.isClosedMap _ hF_fd

end QuotientMap

section Contraction

lemma one_sub_re_sq_pos {z : ℍ} (hz : z ∈ 𝒟) : 0 < 1 - z.re ^ 2 := by
  have h : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    have := hz.2
    nlinarith [abs_nonneg z.re]
  linarith

lemma one_sub_scaled_re_sq_pos {z : ℍ} (hz : z ∈ 𝒟) (t : I) :
    0 < 1 - ((1 - (t : ℝ)) * z.re) ^ 2 := by
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht2 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have ht3 : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have h1 : ((1 - (t : ℝ)) * z.re) ^ 2 ≤ z.re ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg z.re]
  linarith [one_sub_re_sq_pos hz]

lemma im_eq_sqrt_of_norm_eq_one {z : ℍ} (hn : ‖(z : ℂ)‖ = 1) :
    z.im = Real.sqrt (1 - z.re ^ 2) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : normSq (z : ℂ) = 1 := by rw [normSq_eq_norm_sq, hn, one_pow]
    simpa [normSq_apply, sq] using h1
  have him : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
  rw [← him, Real.sqrt_sq z.im_pos.le]

lemma re_abs_eq_of_mem_fd_smul_mem_fd {z : ℍ} {g : SL(2, ℤ)} (hz : z ∈ 𝒟) (hg : g • z ∈ 𝒟) :
    (g • z).re = z.re ∨ (g • z).re = -z.re := by
  have hnorm_half : ∀ w : ℍ, w ∈ 𝒟 → w.im = Real.sqrt 3 / 2 → w.re = 1 / 2 ∨ w.re = -1 / 2 := by
    intro w hw him
    have h1 : 1 ≤ w.re ^ 2 + w.im ^ 2 := by simpa [normSq_apply, sq] using hw.1
    have h2 : w.im ^ 2 = 3 / 4 := by
      rw [him, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h3 : w.re ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [hw.2, abs_nonneg w.re]
    have h4 : w.re ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hSre : ∀ w : ℍ, ‖(w : ℂ)‖ = 1 → (S • w).re = -w.re := by
    intro w hw
    rw [modular_S_smul, ← coe_re, UpperHalfPlane.coe_mk, inv_re, normSq_eq_norm_sq, norm_neg,
      hw, one_pow, div_one, neg_re, coe_re]
  have hS_im : ∀ u : ℍ, ‖(u : ℂ)‖ = 1 → (S • u).im = u.im := by
    intro u hu
    rw [modular_S_smul, ← coe_im, UpperHalfPlane.coe_mk, inv_im, normSq_eq_norm_sq, norm_neg,
      hu, one_pow, div_one, neg_im, neg_neg, coe_im]
  have hnorm_ρ : ‖(ρ : ℂ)‖ = 1 := norm_ρ
  have hnorm_ρ' : ‖(((1 : ℝ) +ᵥ ρ : ℍ) : ℂ)‖ = 1 := by
    have h1 : normSq (((1 : ℝ) +ᵥ ρ : ℍ) : ℂ) = 1 := by
      norm_num [ρ, normSq_apply]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq]
    exact h1
  have hTρ : T • ρ = (1 : ℝ) +ᵥ ρ := modular_T_smul ρ
  have hTinvρ' : T⁻¹ • ((1 : ℝ) +ᵥ ρ) = ρ := by rw [← hTρ, inv_smul_smul]
  have hρim : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]
  have hρ'im : ((1 : ℝ) +ᵥ ρ).im = Real.sqrt 3 / 2 := by simp [ρ]
  have hρre : ρ.re = -1 / 2 := by norm_num [ρ]
  have hρ're : ((1 : ℝ) +ᵥ ρ).re = 1 / 2 := by norm_num [ρ]
  rcases cases_of_mem_fd_smul_mem_fd hz hg with
    (rfl | rfl) | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hnorm⟩ |
    ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ |
    ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩ | ⟨(rfl | rfl), rfl⟩
  · left; simp
  · left; simp
  · right; rw [re_T_smul, hre]; ring
  · right; rw [SL_neg_smul, re_T_smul, hre]; ring
  · right; rw [re_T_inv_smul, hre]; ring
  · right; rw [SL_neg_smul, re_T_inv_smul, hre]; ring
  · right; exact hSre z hnorm
  · right; rw [SL_neg_smul]; exact hSre z hnorm
  all_goals
    rcases hnorm_half _ hg (by
      simp only [SL_neg_smul, mul_smul, im_T_smul, im_T_inv_smul, hTρ, hTinvρ']
      first
      | (rw [hS_im _ hnorm_ρ]; exact hρim)
      | (rw [hS_im _ hnorm_ρ']; exact hρ'im)) with h | h
    all_goals
      rw [h]
      first
      | (rw [hρre]; norm_num)
      | (rw [hρ're]; norm_num)

noncomputable def z1Fun (t : I) (z : ↥𝒟) : ℍ :=
  ⟨⟨z.1.re, (1 - (t : ℝ)) * z.1.im + (t : ℝ) * Real.sqrt (1 - z.1.re ^ 2)⟩, by
    have h1 : 0 ≤ (1 - (t : ℝ)) * z.1.im := mul_nonneg (sub_nonneg.mpr t.2.2) z.1.im_pos.le
    have h2 : 0 ≤ (t : ℝ) * Real.sqrt (1 - z.1.re ^ 2) := mul_nonneg t.2.1 (Real.sqrt_nonneg _)
    have hsq : 0 < Real.sqrt (1 - z.1.re ^ 2) := Real.sqrt_pos.mpr (one_sub_re_sq_pos z.2)
    by_cases ht : (t : ℝ) = 0
    · simp [ht, z.1.im_pos]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      linarith [mul_pos htpos hsq]⟩

lemma z1Fun_eq_self_of_norm_eq_one (t : I) (z : ↥𝒟) (hn : ‖(z.1 : ℂ)‖ = 1) :
    z1Fun t z = z.1 := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rfl
  · change (1 - (t : ℝ)) * z.1.im + (t : ℝ) * Real.sqrt (1 - z.1.re ^ 2) = z.1.im
    rw [← im_eq_sqrt_of_norm_eq_one hn]
    ring

lemma z1Fun_respects (t : I) (z w : ↥𝒟) (g : SL(2, ℤ)) (hg : g • z.1 = w.1) :
    ∃ g' : SL(2, ℤ), g' • z1Fun t z = z1Fun t w := by
  have hnorm_of_im : ∀ u : ℍ, u ∈ 𝒟 → u.im = Real.sqrt 3 / 2 → ‖(u : ℂ)‖ = 1 := by
    intro u hu him
    have h1 : 1 ≤ u.re ^ 2 + u.im ^ 2 := by simpa [normSq_apply, sq] using hu.1
    have h2 : u.im ^ 2 = 3 / 4 := by
      rw [him, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : u.re ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [hu.2, abs_nonneg u.re]
    have h4 : normSq (u : ℂ) = 1 := by
      rw [normSq_apply, ← sq, ← sq]
      change u.re ^ 2 + u.im ^ 2 = 1
      linarith
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq]
    exact h4
  have hnorm_ρ : ‖(ρ : ℂ)‖ = 1 := norm_ρ
  have hnorm_ρ' : ‖(((1 : ℝ) +ᵥ ρ : ℍ) : ℂ)‖ = 1 := by
    apply hnorm_of_im
    · constructor
      · norm_num [ρ, normSq_apply]
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      · norm_num [ρ]
    · simp [ρ]
  have hT_case : ∀ (u v : ↥𝒟), v.1 = T • u.1 → u.1.re = -1 / 2 →
      T • z1Fun t u = z1Fun t v := by
    intro u v hv hre
    have hv_re : v.1.re = 1 / 2 := by rw [hv, re_T_smul, hre]; ring
    have hv_im : v.1.im = u.1.im := by rw [hv, im_T_smul]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (T • z1Fun t u).re = v.1.re
      rw [re_T_smul]
      change u.1.re + 1 = v.1.re
      linarith
    · change (T • z1Fun t u).im = (1 - (t : ℝ)) * v.1.im + (t : ℝ) * Real.sqrt (1 - v.1.re ^ 2)
      rw [im_T_smul]
      change (1 - (t : ℝ)) * u.1.im + (t : ℝ) * Real.sqrt (1 - u.1.re ^ 2) = _
      rw [hv_im, hv_re, hre]
      norm_num
  have hTinv_case : ∀ (u v : ↥𝒟), v.1 = T⁻¹ • u.1 → u.1.re = 1 / 2 →
      T⁻¹ • z1Fun t u = z1Fun t v := by
    intro u v hv hre
    have hv_re : v.1.re = -1 / 2 := by rw [hv, re_T_inv_smul, hre]; ring
    have hv_im : v.1.im = u.1.im := by rw [hv, im_T_inv_smul]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (T⁻¹ • z1Fun t u).re = v.1.re
      rw [re_T_inv_smul]
      change u.1.re - 1 = v.1.re
      linarith
    · change (T⁻¹ • z1Fun t u).im = (1 - (t : ℝ)) * v.1.im + (t : ℝ) * Real.sqrt (1 - v.1.re ^ 2)
      rw [im_T_inv_smul]
      change (1 - (t : ℝ)) * u.1.im + (t : ℝ) * Real.sqrt (1 - u.1.re ^ 2) = _
      rw [hv_im, hv_re, hre]
      norm_num
  rcases cases_of_mem_fd_smul_mem_fd z.2 (hg ▸ w.2) with
    (rfl | rfl) | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hre⟩ | ⟨(rfl | rfl), hnorm⟩ |
    ⟨(rfl | rfl), hzρ⟩ | ⟨(rfl | rfl), hzρ⟩ | ⟨(rfl | rfl), hzρ⟩ |
    ⟨(rfl | rfl), hzρ⟩ | ⟨(rfl | rfl), hzρ⟩ | ⟨(rfl | rfl), hzρ⟩
  · refine ⟨1, ?_⟩
    have hzw : z = w := Subtype.ext (by simpa using hg)
    rw [hzw, one_smul]
  · refine ⟨1, ?_⟩
    rw [SL_neg_smul, one_smul] at hg
    have hzw : z = w := Subtype.ext hg
    rw [hzw, one_smul]
  · exact ⟨T, hT_case z w hg.symm hre⟩
  · rw [SL_neg_smul] at hg
    exact ⟨T, hT_case z w hg.symm hre⟩
  · exact ⟨T⁻¹, hTinv_case z w hg.symm hre⟩
  · rw [SL_neg_smul] at hg
    exact ⟨T⁻¹, hTinv_case z w hg.symm hre⟩
  · have hwn : ‖(w.1 : ℂ)‖ = 1 := by
      rw [← hg, modular_S_smul, UpperHalfPlane.coe_mk, norm_inv, norm_neg, hnorm, inv_one]
    refine ⟨S, ?_⟩
    rw [z1Fun_eq_self_of_norm_eq_one t z hnorm, z1Fun_eq_self_of_norm_eq_one t w hwn, hg]
  · have hwn : ‖(w.1 : ℂ)‖ = 1 := by
      rw [← hg, SL_neg_smul, modular_S_smul, UpperHalfPlane.coe_mk, norm_inv, norm_neg, hnorm, inv_one]
    refine ⟨S, ?_⟩
    rw [z1Fun_eq_self_of_norm_eq_one t z hnorm, z1Fun_eq_self_of_norm_eq_one t w hwn, ← hg, SL_neg_smul]
  all_goals
    have hzn : ‖(z.1 : ℂ)‖ = 1 := by rw [hzρ]; first | exact hnorm_ρ | exact hnorm_ρ'
    have hS_im : ∀ u : ℍ, ‖(u : ℂ)‖ = 1 → (S • u).im = u.im := by
      intro u hu
      rw [modular_S_smul, ← coe_im, UpperHalfPlane.coe_mk, inv_im, normSq_eq_norm_sq, norm_neg,
        hu, one_pow, div_one, neg_im, neg_neg, coe_im]
    have hTρ : T • ρ = (1 : ℝ) +ᵥ ρ := modular_T_smul ρ
    have hTinvρ' : T⁻¹ • ((1 : ℝ) +ᵥ ρ) = ρ := by rw [← hTρ, inv_smul_smul]
    have hwn : ‖(w.1 : ℂ)‖ = 1 := by
      apply hnorm_of_im w.1 w.2
      rw [← hg, hzρ]
      simp only [SL_neg_smul, mul_smul, im_T_smul, im_T_inv_smul, hTρ, hTinvρ']
      first
      | (rw [hS_im _ hnorm_ρ]; simp [ρ])
      | (rw [hS_im _ hnorm_ρ']; simp [ρ])
    rw [z1Fun_eq_self_of_norm_eq_one t z hzn, z1Fun_eq_self_of_norm_eq_one t w hwn]
    exact ⟨_, hg⟩

noncomputable def z2Fun (t : I) (z : ↥𝒟) : ℍ :=
  ⟨⟨(1 - (t : ℝ)) * z.1.re, Real.sqrt (1 - ((1 - (t : ℝ)) * z.1.re) ^ 2)⟩,
    Real.sqrt_pos.mpr (one_sub_scaled_re_sq_pos z.2 t)⟩

lemma z2Fun_respects (t : I) (z w : ↥𝒟) (g : SL(2, ℤ)) (hg : g • z.1 = w.1) :
    ∃ g' : SL(2, ℤ), g' • z2Fun t z = z2Fun t w := by
  have hre := re_abs_eq_of_mem_fd_smul_mem_fd z.2 (hg ▸ w.2)
  rw [hg] at hre
  rcases hre with hre | hre
  · refine ⟨1, ?_⟩
    rw [one_smul]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (1 - (t : ℝ)) * z.1.re = (1 - (t : ℝ)) * w.1.re
      rw [hre]
    · change Real.sqrt (1 - ((1 - (t : ℝ)) * z.1.re) ^ 2) =
        Real.sqrt (1 - ((1 - (t : ℝ)) * w.1.re) ^ 2)
      rw [hre]
  · refine ⟨S, ?_⟩
    have hns : normSq (z2Fun t z : ℂ) = 1 := by
      change ((1 - (t : ℝ)) * z.1.re) * ((1 - (t : ℝ)) * z.1.re) +
          Real.sqrt (1 - ((1 - (t : ℝ)) * z.1.re) ^ 2) *
            Real.sqrt (1 - ((1 - (t : ℝ)) * z.1.re) ^ 2) = 1
      rw [← sq, ← sq, Real.sq_sqrt (one_sub_scaled_re_sq_pos z.2 t).le]
      ring
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (S • z2Fun t z).re = (1 - (t : ℝ)) * w.1.re
      rw [modular_S_smul, ← coe_re, UpperHalfPlane.coe_mk, inv_re, normSq_neg, hns, div_one,
        neg_re, coe_re]
      change -((1 - (t : ℝ)) * z.1.re) = (1 - (t : ℝ)) * w.1.re
      rw [hre]; ring
    · change (S • z2Fun t z).im = Real.sqrt (1 - ((1 - (t : ℝ)) * w.1.re) ^ 2)
      rw [modular_S_smul, ← coe_im, UpperHalfPlane.coe_mk, inv_im, normSq_neg, hns, div_one,
        neg_im, neg_neg, coe_im]
      change Real.sqrt (1 - ((1 - (t : ℝ)) * z.1.re) ^ 2) =
        Real.sqrt (1 - ((1 - (t : ℝ)) * w.1.re) ^ 2)
      rw [hre]; ring_nf

lemma continuous_z1Fun : Continuous (fun p : I × ↥𝒟 => z1Fun p.1 p.2) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  change Continuous (fun p : I × ↥𝒟 => (z1Fun p.1 p.2 : ℂ))
  have hEq : (fun p : I × ↥𝒟 => (z1Fun p.1 p.2 : ℂ)) =
      fun p : I × ↥𝒟 =>
        (p.2.1.re : ℂ) +
        (((1 - (p.1 : ℝ)) * p.2.1.im + (p.1 : ℝ) * Real.sqrt (1 - p.2.1.re ^ 2) : ℝ) : ℂ) *
          Complex.I := by
    funext p
    apply Complex.ext <;> simp [z1Fun]
  rw [hEq]
  have hre : Continuous (fun p : I × ↥𝒟 => p.2.1.re) :=
    UpperHalfPlane.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have him : Continuous (fun p : I × ↥𝒟 => p.2.1.im) :=
    UpperHalfPlane.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : I × ↥𝒟 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  fun_prop

lemma continuous_z2Fun : Continuous (fun p : I × ↥𝒟 => z2Fun p.1 p.2) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  change Continuous (fun p : I × ↥𝒟 => (z2Fun p.1 p.2 : ℂ))
  have hEq : (fun p : I × ↥𝒟 => (z2Fun p.1 p.2 : ℂ)) =
      fun p : I × ↥𝒟 =>
        (((1 - (p.1 : ℝ)) * p.2.1.re : ℝ) : ℂ) +
        ((Real.sqrt (1 - ((1 - (p.1 : ℝ)) * p.2.1.re) ^ 2) : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [z2Fun]
  rw [hEq]
  have hre : Continuous (fun p : I × ↥𝒟 => p.2.1.re) :=
    UpperHalfPlane.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : I × ↥𝒟 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  fun_prop

noncomputable def liftHomotopy (F : I × (↥𝒟 × ℝ) → ModularQuotient)
    (hF_cont : Continuous F)
    (hF_resp : ∀ (t : I) (p₁ p₂ : ↥𝒟 × ℝ), fdQuotMap p₁ = fdQuotMap p₂ → F (t, p₁) = F (t, p₂)) :
    C(I × ModularQuotient, ModularQuotient) :=
  let g : I × ModularQuotient → ModularQuotient :=
    fun p => F (p.1, (isQuotientMap_fdQuotMap.surjective p.2).choose)
  ⟨g, isQuotientMap_fdQuotMap.continuous_lift_prod_right (by
    have hEq : (fun p : I × (↥𝒟 × ℝ) => g (p.1, fdQuotMap p.2)) = F := by
      funext ⟨t, p⟩
      exact hF_resp t _ p (isQuotientMap_fdQuotMap.surjective (fdQuotMap p)).choose_spec
    rw [hEq]
    exact hF_cont)⟩

lemma liftHomotopy_apply (F : I × (↥𝒟 × ℝ) → ModularQuotient)
    (hF_cont : Continuous F)
    (hF_resp : ∀ (t : I) (p₁ p₂ : ↥𝒟 × ℝ), fdQuotMap p₁ = fdQuotMap p₂ → F (t, p₁) = F (t, p₂))
    (t : I) (p : ↥𝒟 × ℝ) :
    liftHomotopy F hF_cont hF_resp (t, fdQuotMap p) = F (t, p) :=
  hF_resp t _ p (isQuotientMap_fdQuotMap.surjective (fdQuotMap p)).choose_spec

lemma contractible_modularQuotient : ContractibleSpace ModularQuotient := by
  letI := projectiveAction
  let π : HyperbolicThree → ModularQuotient :=
    Quotient.mk (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree)
  let F1 : I × (↥𝒟 × ℝ) → ModularQuotient :=
    fun p => π (z1Fun p.1 p.2.1, (1 - (p.1 : ℝ)) * p.2.2)
  have hF1_cont : Continuous F1 := by
    have hz : Continuous (fun p : I × (↥𝒟 × ℝ) => z1Fun p.1 p.2.1) :=
      continuous_z1Fun.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hr : Continuous (fun p : I × (↥𝒟 × ℝ) => (1 - (p.1 : ℝ)) * p.2.2) := by
      have ht : Continuous (fun p : I × (↥𝒟 × ℝ) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hr' : Continuous (fun p : I × (↥𝒟 × ℝ) => p.2.2) :=
        continuous_snd.comp continuous_snd
      fun_prop
    exact continuous_quot_mk.comp (hz.prodMk hr)
  have hF1_resp : ∀ (t : I) (p₁ p₂ : ↥𝒟 × ℝ), fdQuotMap p₁ = fdQuotMap p₂ → F1 (t, p₁) = F1 (t, p₂) := by
    intro t ⟨z₁, r₁⟩ ⟨z₂, r₂⟩ hq
    simp only [fdQuotMap] at hq
    rw [quot_mk_eq_iff] at hq
    rcases hq with ⟨⟨g, hg⟩, hr⟩
    obtain ⟨g', hg'⟩ := z1Fun_respects t z₂ z₁ g hg
    change π (z1Fun t z₁, (1 - (t : ℝ)) * r₁) = π (z1Fun t z₂, (1 - (t : ℝ)) * r₂)
    rw [quot_mk_eq_iff]
    exact ⟨⟨g', hg'⟩, by dsimp only at hr ⊢; rw [hr]⟩
  let F2 : I × (↥𝒟 × ℝ) → ModularQuotient :=
    fun p => π (z2Fun p.1 p.2.1, 0)
  have hF2_cont : Continuous F2 := by
    have hz : Continuous (fun p : I × (↥𝒟 × ℝ) => z2Fun p.1 p.2.1) :=
      continuous_z2Fun.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact continuous_quot_mk.comp (hz.prodMk continuous_const)
  have hF2_resp : ∀ (t : I) (p₁ p₂ : ↥𝒟 × ℝ), fdQuotMap p₁ = fdQuotMap p₂ → F2 (t, p₁) = F2 (t, p₂) := by
    intro t ⟨z₁, r₁⟩ ⟨z₂, r₂⟩ hq
    simp only [fdQuotMap] at hq
    rw [quot_mk_eq_iff] at hq
    rcases hq with ⟨⟨g, hg⟩, -⟩
    obtain ⟨g', hg'⟩ := z2Fun_respects t z₂ z₁ g hg
    change π (z2Fun t z₁, 0) = π (z2Fun t z₂, 0)
    rw [quot_mk_eq_iff]
    exact ⟨⟨g', hg'⟩, rfl⟩
  let H1 : C(I × ModularQuotient, ModularQuotient) := liftHomotopy F1 hF1_cont hF1_resp
  let H2 : C(I × ModularQuotient, ModularQuotient) := liftHomotopy F2 hF2_cont hF2_resp
  let f1 : C(ModularQuotient, ModularQuotient) :=
    ⟨fun x => H1 (1, x), H1.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let x₀ : ModularQuotient := π (UpperHalfPlane.I, 0)
  have hsurj : Function.Surjective fdQuotMap := isQuotientMap_fdQuotMap.surjective
  have h1 : (ContinuousMap.id ModularQuotient).Homotopic f1 := by
    refine ⟨({ toContinuousMap := H1, map_zero_left := ?_, map_one_left := ?_ } :
      (ContinuousMap.id ModularQuotient).Homotopy f1)⟩
    · intro x
      obtain ⟨p, rfl⟩ := hsurj x
      change H1 (0, fdQuotMap p) = fdQuotMap p
      rw [liftHomotopy_apply]
      change π (z1Fun 0 p.1, (1 - (0 : ℝ)) * p.2) = π (p.1.1, p.2)
      congr 1
      apply Prod.ext
      · apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [z1Fun]
      · ring
    · intro x
      rfl
  have h2 : f1.Homotopic (ContinuousMap.const ModularQuotient x₀) := by
    refine ⟨({ toContinuousMap := H2, map_zero_left := ?_, map_one_left := ?_ } :
      f1.Homotopy (ContinuousMap.const ModularQuotient x₀))⟩
    · intro x
      obtain ⟨p, rfl⟩ := hsurj x
      change H2 (0, fdQuotMap p) = H1 (1, fdQuotMap p)
      rw [liftHomotopy_apply, liftHomotopy_apply]
      change π (z2Fun 0 p.1, 0) = π (z1Fun 1 p.1, (1 - (1 : ℝ)) * p.2)
      congr 1
      apply Prod.ext
      · apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [z1Fun, z2Fun]
      · ring
    · intro x
      obtain ⟨p, rfl⟩ := hsurj x
      change H2 (1, fdQuotMap p) = x₀
      rw [liftHomotopy_apply]
      change π (z2Fun 1 p.1, 0) = π (UpperHalfPlane.I, 0)
      congr 1
      apply Prod.ext
      · apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [z2Fun]
      · rfl
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨x₀, h1.trans h2⟩

end Contraction

section HomotopyGroups

lemma contractible_subsingleton_homotopyGroup {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : 0 < n) (x : X) :
    Subsingleton (HomotopyGroup (Fin n) X x) := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let rFun : (I^(Fin n)) → ℝ := fun y =>
    Finset.univ.sup' hfin_ne (fun i => |2 * (y i : ℝ) - 1|)
  have hr_cont : Continuous rFun := by
    refine Continuous.finset_sup'_apply hfin_ne (fun i _ => ?_)
    have hi : Continuous (fun y : I^(Fin n) => (y i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    fun_prop
  have hr_bounds : ∀ y : I^(Fin n), 0 ≤ rFun y ∧ rFun y ≤ 1 := by
    intro y
    constructor
    · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |2 * (y i : ℝ) - 1|) (Finset.mem_univ ⟨0, hn⟩))
    · refine Finset.sup'_le hfin_ne _ fun i _ => ?_
      rw [abs_le]
      constructor <;> linarith [(y i).2.1, (y i).2.2]
  have hr_eq_one_iff : ∀ y : I^(Fin n), rFun y = 1 ↔ y ∈ Cube.boundary (Fin n) := by
    intro y
    constructor
    · intro hr1
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun i => |2 * (y i : ℝ) - 1|)
      change rFun y = |2 * (y i : ℝ) - 1| at hi
      rw [hr1] at hi
      refine ⟨i, ?_⟩
      rcases abs_eq (zero_le_one' ℝ) |>.mp hi.symm with h | h
      · right; apply Subtype.ext; simp only [Set.Icc.coe_one]; linarith
      · left; apply Subtype.ext; simp only [Set.Icc.coe_zero]; linarith
    · rintro ⟨i, hi | hi⟩
      · refine le_antisymm (hr_bounds y).2 ?_
        have h1 : |2 * (y i : ℝ) - 1| = 1 := by norm_num [hi]
        rw [← h1]
        exact Finset.le_sup' (fun j => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      · refine le_antisymm (hr_bounds y).2 ?_
        have h1 : |2 * (y i : ℝ) - 1| = 1 := by norm_num [hi]
        rw [← h1]
        exact Finset.le_sup' (fun j => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
  let t1Fun : (I^(Fin n)) → ℝ := fun y => min 1 (2 * (1 - rFun y))
  have ht1_bounds : ∀ y : I^(Fin n), 0 ≤ t1Fun y ∧ t1Fun y ≤ 1 := by
    intro y
    have hb := hr_bounds y
    constructor
    · exact le_min zero_le_one (by linarith)
    · exact min_le_left _ _
  let TFun : I × (I^(Fin n)) → I := fun ⟨s, y⟩ =>
    ⟨(s : ℝ) * t1Fun y, by
      have ht := ht1_bounds y
      exact ⟨mul_nonneg s.2.1 ht.1, by nlinarith [s.2.1, s.2.2, ht.1, ht.2]⟩⟩
  have hT_cont : Continuous TFun := by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous (fun p : I × (I^(Fin n)) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hr : Continuous (fun p : I × (I^(Fin n)) => rFun p.2) :=
      hr_cont.comp continuous_snd
    fun_prop
  let αFun : I × (I^(Fin n)) → ℝ := fun ⟨s, y⟩ =>
    1 - (s : ℝ) + (s : ℝ) / max (1 / 2 : ℝ) (rFun y)
  have hα_cont : Continuous αFun := by
    have hs : Continuous (fun p : I × (I^(Fin n)) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hr : Continuous (fun p : I × (I^(Fin n)) => max (1 / 2 : ℝ) (rFun p.2)) :=
      continuous_const.max (hr_cont.comp continuous_snd)
    have hne : ∀ p : I × (I^(Fin n)), max (1 / 2 : ℝ) (rFun p.2) ≠ 0 := fun p =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    exact (continuous_const.sub hs).add (hs.div hr hne)
  let yFun : I × (I^(Fin n)) → (I^(Fin n)) := fun ⟨s, y⟩ i =>
    ⟨(αFun (s, y) * (2 * (y i : ℝ) - 1) + 1) / 2, by
      have hb := hr_bounds y
      have hmax : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (rFun y) := le_max_left _ _
      have hmax_pos : 0 < max (1 / 2 : ℝ) (rFun y) := lt_of_lt_of_le (by norm_num) hmax
      have hα_nonneg : 0 ≤ αFun (s, y) := by
        have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
        have h2 : 0 ≤ (s : ℝ) / max (1 / 2 : ℝ) (rFun y) := div_nonneg s.2.1 hmax_pos.le
        linarith
      have hi_le : |2 * (y i : ℝ) - 1| ≤ rFun y :=
        Finset.le_sup' (fun j => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i)
      have hdiv_le : rFun y / max (1 / 2 : ℝ) (rFun y) ≤ 1 :=
        (div_le_one hmax_pos).mpr (le_max_right _ _)
      have hprod_le : αFun (s, y) * rFun y ≤ 1 := by
        have : αFun (s, y) * rFun y =
            (1 - (s : ℝ)) * rFun y + (s : ℝ) * (rFun y / max (1 / 2 : ℝ) (rFun y)) := by
          simp only [αFun]; ring
        rw [this]
        nlinarith [s.2.1, s.2.2, hb.1, hb.2]
      have habs : |αFun (s, y) * (2 * (y i : ℝ) - 1)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hα_nonneg]
        exact le_trans (mul_le_mul_of_nonneg_left hi_le hα_nonneg) hprod_le
      rw [abs_le] at habs
      constructor <;> linarith⟩
  have hy_cont : Continuous yFun := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    have hi : Continuous (fun p : I × (I^(Fin n)) => (p.2 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    fun_prop
  have hmain : ∀ p : GenLoop (Fin n) X x, GenLoop.Homotopic p GenLoop.const := by
    intro p
    let q : GenLoop (Fin n) X x :=
      ⟨⟨fun y => H (TFun (1, y), x),
        H.continuous.comp ((hT_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩,
        fun y hy => by
          have hr1 : rFun y = 1 := (hr_eq_one_iff y).mpr hy
          have hT0 : TFun (1, y) = 0 := by
            apply Subtype.ext; simp [TFun, t1Fun, hr1]
          simp [hT0, H.map_zero_left]⟩
    have hpq : GenLoop.Homotopic p q := by
      refine ⟨{ toContinuousMap := ⟨fun ⟨s, y⟩ => H (TFun (s, y), p (yFun (s, y))),
                  H.continuous.comp (hT_cont.prodMk (p.1.continuous.comp hy_cont))⟩,
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro y
        have hT0 : TFun (0, y) = 0 := by apply Subtype.ext; simp [TFun]
        have hy0 : yFun (0, y) = y := by
          funext i; apply Subtype.ext; simp [yFun, αFun]
        simp [hT0, hy0, H.map_zero_left]
      · intro y
        change H (TFun (1, y), p (yFun (1, y))) = H (TFun (1, y), x)
        by_cases hr : rFun y ≤ 1 / 2
        · have hT1 : TFun (1, y) = 1 := by
            apply Subtype.ext
            have : min (1 : ℝ) (2 * (1 - rFun y)) = 1 := min_eq_left (by linarith)
            simp [TFun, t1Fun, this]
          simp [hT1, H.map_one_left]
        · push_neg at hr
          have hyb : yFun (1, y) ∈ Cube.boundary (Fin n) := by
            obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun i => |2 * (y i : ℝ) - 1|)
            change rFun y = |2 * (y i : ℝ) - 1| at hi
            refine ⟨i, ?_⟩
            have hmax : max (1 / 2 : ℝ) (rFun y) = rFun y := max_eq_right hr.le
            have hα1 : αFun (1, y) = 1 / rFun y := by
              simp only [αFun, Set.Icc.coe_one, sub_self, zero_add, hmax]
            have hrpos : 0 < rFun y := by linarith
            rcases abs_eq hrpos.le |>.mp hi.symm with h | h
            · right; apply Subtype.ext
              change (αFun (1, y) * (2 * (y i : ℝ) - 1) + 1) / 2 = 1
              rw [hα1, h, one_div_mul_cancel hrpos.ne']
              norm_num
            · left; apply Subtype.ext
              change (αFun (1, y) * (2 * (y i : ℝ) - 1) + 1) / 2 = 0
              rw [hα1, h, mul_neg, one_div_mul_cancel hrpos.ne']
              norm_num
          have hpy : p (yFun (1, y)) = x := p.2 _ hyb
          rw [hpy]
      · intro s y hy
        have hr1 : rFun y = 1 := (hr_eq_one_iff y).mpr hy
        have hT0 : TFun (s, y) = 0 := by apply Subtype.ext; simp [TFun, t1Fun, hr1]
        have hα1 : αFun (s, y) = 1 := by
          have hmax : max (1 / 2 : ℝ) 1 = 1 := max_eq_right (by norm_num)
          simp only [αFun, hr1, hmax, div_one]
          ring
        have hy1 : yFun (s, y) = y := by
          funext i; apply Subtype.ext; simp [yFun, hα1]
        simp [hT0, hy1, H.map_zero_left]
    have hqc : GenLoop.Homotopic q GenLoop.const := by
      let T2 : I × (I^(Fin n)) → I := fun ⟨s, y⟩ =>
        ⟨(1 - (s : ℝ)) * t1Fun y, by
          have ht := ht1_bounds y
          exact ⟨mul_nonneg (sub_nonneg.mpr s.2.2) ht.1, by nlinarith [s.2.1, s.2.2, ht.1, ht.2]⟩⟩
      have hT2_cont : Continuous T2 := by
        refine Continuous.subtype_mk ?_ _
        have hs : Continuous (fun p : I × (I^(Fin n)) => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hr : Continuous (fun p : I × (I^(Fin n)) => rFun p.2) :=
          hr_cont.comp continuous_snd
        fun_prop
      refine ⟨{ toContinuousMap := ⟨fun ⟨s, y⟩ => H (T2 (s, y), x),
                  H.continuous.comp (hT2_cont.prodMk continuous_const)⟩,
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro y
        have hEq : T2 (0, y) = TFun (1, y) := by apply Subtype.ext; simp [T2, TFun]
        simp [hEq, q]
      · intro y
        have h0 : T2 (1, y) = 0 := by apply Subtype.ext; simp [T2]
        simp [h0, H.map_zero_left]
      · intro s y hy
        have hr1 : rFun y = 1 := (hr_eq_one_iff y).mpr hy
        have h0 : T2 (s, y) = 0 := by apply Subtype.ext; simp [T2, t1Fun, hr1]
        have hT0 : TFun (1, y) = 0 := by apply Subtype.ext; simp [TFun, t1Fun, hr1]
        simp [h0, hT0, H.map_zero_left, q]
    exact hpq.trans hqc
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun p q => ?_
  have hp : (⟦p⟧ : HomotopyGroup (Fin n) X x) = ⟦GenLoop.const⟧ := Quotient.sound (hmain p)
  have hq : (⟦q⟧ : HomotopyGroup (Fin n) X x) = ⟦GenLoop.const⟧ := Quotient.sound (hmain q)
  exact hp.trans hq.symm

end HomotopyGroups

end OMA.P_mo_222571

theorem OMA.solution : type_of% @OMA.S_mo_222571.main := by
  haveI : ContractibleSpace ModularQuotient := OMA.P_mo_222571.contractible_modularQuotient
  refine ⟨inferInstance, fun n x hn => ?_⟩
  exact OMA.P_mo_222571.contractible_subsingleton_homotopyGroup hn x

