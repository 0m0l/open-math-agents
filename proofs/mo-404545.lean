import OMAStatements.S_mo_404545
import Mathlib

noncomputable def Y404545_L (q : OMA.S_mo_404545.H) :
    OMA.S_mo_404545.H →ₗ[ℝ] OMA.S_mo_404545.G where
  toFun h := ![h 0, h 1, h 2, h 3, 2 * q 2 * h 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring

theorem Y404545_deriv (q : OMA.S_mo_404545.H) :
    HasFDerivAt OMA.S_mo_404545.F (LinearMap.toContinuousLinearMap (Y404545_L q)) q := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · exact (hasFDerivAt_apply 0 q).congr_fderiv (by ext h; simp [Y404545_L])
  · exact (hasFDerivAt_apply 1 q).congr_fderiv (by ext h; simp [Y404545_L])
  · exact (hasFDerivAt_apply 2 q).congr_fderiv (by ext h; simp [Y404545_L])
  · exact (hasFDerivAt_apply 3 q).congr_fderiv (by ext h; simp [Y404545_L])
  · let c2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have h := c2.hasFDerivAt.mul (c2.hasFDerivAt (x := q))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => by simp [OMA.S_mo_404545.F, sq, c2]))
    ext h'
    simp [Y404545_L, c2]
    ring

theorem Y404545_cv (i j : Fin 5) : OMA.S_mo_404545.coordVec i j = if j = i then 1 else 0 := by
  simp [OMA.S_mo_404545.coordVec, Pi.single_apply]

theorem Y404545_li (x y : OMA.S_mo_404545.G) (i j : Fin 5) (hx : x i ≠ 0) (hxj : x j = 0)
    (hy : y i = 0) (hyj : y j ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set OMA.S_mo_404545.G)) = 2 := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrFun hst i
    have h2 := congrFun hst j
    simp [hy, hxj] at h1 h2
    exact ⟨h1.resolve_right hx, h2.resolve_right hyj⟩
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_404545.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [OMA.S_mo_404545.F] <;> fun_prop
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [OMA.S_mo_404545.P] <;> fun_prop
  · intro q
    ext i
    fin_cases i <;> simp [OMA.S_mo_404545.P, OMA.S_mo_404545.F]
  · refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [OMA.S_mo_404545.F]
  · refine ⟨OMA.S_mo_404545.F ![0, 0, 1, 0], ⟨_, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have h2 := congrFun hq 2
    have h4 := congrFun hq 4
    simp [OMA.S_mo_404545.F] at h2 h4
    rw [h2] at h4
    norm_num at h4
  · intro q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Y404545_li _ _ 0 1 (by simp [Y404545_cv]) (by simp [Y404545_cv])
        (by simp [Y404545_cv]) (by simp [Y404545_cv])
    · exact Y404545_li _ _ 2 3 (by simp [Y404545_cv]) (by simp [Y404545_cv])
        (by simp [Y404545_cv]) (by simp [Y404545_cv])
    · rw [eq_bot_iff]
      intro x ⟨h1, h2⟩
      simp only [OMA.S_mo_404545.Sigma₁, OMA.S_mo_404545.Sigma₂, SetLike.mem_coe,
        Submodule.mem_span_pair] at h1 h2
      obtain ⟨a, b, rfl⟩ := h1
      obtain ⟨c, d, hcd⟩ := h2
      have e0 := congrFun hcd 0
      have e1 := congrFun hcd 1
      have e2 := congrFun hcd 2
      have e3 := congrFun hcd 3
      simp [Y404545_cv] at e0 e1 e2 e3
      rw [Submodule.mem_bot]
      ext i
      fin_cases i <;> simp [Y404545_cv] <;> linarith
    · rw [(Y404545_deriv q).fderiv]
      apply le_antisymm
      · rintro _ ⟨h, rfl⟩
        have : (LinearMap.toContinuousLinearMap (Y404545_L q)).toLinearMap h =
            (h 0 • OMA.S_mo_404545.coordVec 0 + h 1 • OMA.S_mo_404545.coordVec 1) +
            (h 2 • (OMA.S_mo_404545.coordVec 2 +
              (2 * (OMA.S_mo_404545.F q) 2) • OMA.S_mo_404545.coordVec 4) +
              h 3 • OMA.S_mo_404545.coordVec 3) := by
          ext i
          fin_cases i <;> simp [Y404545_L, Y404545_cv, OMA.S_mo_404545.F] <;> ring
        rw [this]
        apply Submodule.add_mem_sup
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · apply sup_le
        · rw [OMA.S_mo_404545.Sigma₁, Submodule.span_le]
          rintro _ (rfl | rfl)
          · refine ⟨![1, 0, 0, 0], ?_⟩
            ext i; fin_cases i <;> simp [Y404545_L, Y404545_cv]
          · refine ⟨![0, 1, 0, 0], ?_⟩
            ext i; fin_cases i <;> simp [Y404545_L, Y404545_cv]
        · rw [OMA.S_mo_404545.Sigma₂, Submodule.span_le]
          rintro _ (rfl | rfl)
          · refine ⟨![0, 0, 1, 0], ?_⟩
            ext i; fin_cases i <;> simp [Y404545_L, Y404545_cv, OMA.S_mo_404545.F]
          · refine ⟨![0, 0, 0, 1], ?_⟩
            ext i; fin_cases i <;> simp [Y404545_L, Y404545_cv]
    · intro u hu v hv
      simp only [OMA.S_mo_404545.Sigma₁, OMA.S_mo_404545.Sigma₂, Submodule.mem_span_pair] at hu hv
      obtain ⟨a, b, rfl⟩ := hu
      obtain ⟨c, d, rfl⟩ := hv
      simp [OMA.S_mo_404545.dot, Fin.sum_univ_five, Y404545_cv]
  · intro γ _ _ _ _ t _
    rfl
  · intro γ hγ h0 _ hder t ht
    have hdiff : DifferentiableOn ℝ γ (Set.Icc 0 1) := hγ.differentiableOn (by simp)
    have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s 2 = γ 0 2 := by
      apply constant_of_derivWithin_zero (f := fun s => γ s 2)
      · intro s hs
        exact (hasDerivWithinAt_pi.1 (hdiff s hs).hasDerivWithinAt 2).differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hs
        rw [(hasDerivWithinAt_pi.1 (hdiff s hs').hasDerivWithinAt 2).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs')]
        have hm := hder s hs'
        simp only [OMA.S_mo_404545.Sigma₁, Submodule.mem_span_pair] at hm
        obtain ⟨a, b, hab⟩ := hm
        have := congrFun hab 2
        simp [Y404545_cv] at this
        exact this.symm
    have h2 : γ t 2 = 0 := by rw [hc t ht, h0]; rfl
    simp only [OMA.S_mo_404545.Sigma₂, h2]
    simp
