import OMAStatements.S_mo_309269

open OMA.S_mo_309269 Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

section Splitting

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem test_function (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (hv : v ≠ 0) :
    ∃ f : M → ℝ, CMDiff ∞ f ∧ f p = 0 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v ≠ 0 := by
  let w : E := v
  have hw : w ≠ 0 := hv
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw)
  obtain ⟨b, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 p)
  let g : M → ℝ := fun q ↦ l (extChartAt 𝓘(ℝ, E) p q) - l (extChartAt 𝓘(ℝ, E) p p)
  let f : M → ℝ := fun q ↦ b q • g q
  have hg : CMDiff[(chartAt E p).source] ∞ g := by
    exact (l.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt).sub contMDiffOn_const
  have hf : CMDiff ∞ f := b.contMDiff_smul hg
  have heq : f =ᶠ[𝓝 p] g := by
    filter_upwards [b.eventuallyEq_one] with q hq
    change b q = 1 at hq
    simp [f, hq]
  have hl' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun z : E ↦ l z - l (extChartAt 𝓘(ℝ, E) p p)) (extChartAt 𝓘(ℝ, E) p p) = l := by
    rw [mfderiv_eq_fderiv]
    exact (l.hasFDerivAt.sub_const _).fderiv
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v = l v := by
    rw [heq.mfderiv_eq]
    have hlinear : ContDiff ℝ ∞ (l : E → ℝ) := l.contDiff
    have hchart : CMDiffAt ∞ (extChartAt 𝓘(ℝ, E) p) p := contMDiffAt_extChartAt
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun z : E ↦ l z - l (extChartAt 𝓘(ℝ, E) p p)) ∘
      extChartAt 𝓘(ℝ, E) p) p v = l v
    rw [mfderiv_comp p ((hlinear.sub contDiff_const).contMDiff.mdifferentiableAt (by simp))
      (hchart.mdifferentiableAt (by simp)), hl', mfderiv_extChartAt_self]
    rfl
  refine ⟨f, hf, by simp [f, g], ?_⟩
  rw [hd]
  change l w ≠ 0
  exact hl ▸ norm_ne_zero_iff.mpr hw

private theorem extend_field (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    ∃ X : FieldOn E M, Smooth X ∧ X p = v := by
  obtain ⟨s, hs, hsec⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) 𝓘(ℝ, E) E v
  obtain ⟨u, hus, huo, hpu⟩ := mem_nhds_iff.mp hs
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (huo.mem_nhds hpu)
  refine ⟨(b : M → ℝ) • FiberBundle.extend E v, ?_, ?_⟩
  · exact b.contMDiff.contMDiffOn.smul_section_of_tsupport huo hb (hsec.mono hus)
  · simp

private theorem splitting (P : Projection E M) (hP : ∀ p v, P p (P p v) = P p v)
    (hPS : ∀ X, Smooth X → Smooth (fun p ↦ P p (X p))) :
    ((∀ X U, Smooth X → Smooth U → Horizontal P X → Vertical P U →
        mlieBracket 𝓘(ℝ, E) X U = 0) ↔
        ∀ p : M, P p = 0 ∨ P p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)) ∧
      ((∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
        Horizontal P (mlieBracket 𝓘(ℝ, E) X (oNeill P X Y))) ↔
       (∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
        Horizontal P (mlieBracket 𝓘(ℝ, E) X Y))) := by
  constructor
  · constructor
    · intro hstrong p
      have hmix : ∀ X U : FieldOn E M, Smooth X → Smooth U → Horizontal P X → Vertical P U →
          X p = 0 ∨ U p = 0 := by
        intro X U hX hU hXh hUv
        by_cases hxp : X p = 0
        · exact Or.inl hxp
        obtain ⟨f, hf, hfp, hdf⟩ := test_function p (X p) hxp
        have hfs : Smooth (f • U) := hf.smul_section hU
        have hfv : Vertical P (f • U) := fun q ↦ by simp [hUv q]
        have hb := congrFun (hstrong X (f • U) hX hfs hXh hfv) p
        rw [mlieBracket_smul_right (hf.mdifferentiableAt (by simp))
          (hU.mdifferentiableAt (by simp)), hfp, zero_smul, add_zero] at hb
        exact Or.inr ((smul_eq_zero.mp hb).resolve_left hdf)
      by_cases hz : P p = 0
      · exact Or.inl hz
      right
      obtain ⟨u, hu⟩ : ∃ u, P p u ≠ 0 := by
        by_contra! h
        exact hz (ContinuousLinearMap.ext h)
      obtain ⟨U, hU, hUp⟩ := extend_field p u
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨X, hX, hXp⟩ := extend_field p v
      let Z : FieldOn E M := fun q ↦ P q (X q)
      let W : FieldOn E M := fun q ↦ P q (U q)
      have hXh : Horizontal P (X - Z) := fun q ↦ by simp [Z, hP]
      have hWv : Vertical P W := fun q ↦ hP q _
      have hh := (hmix (X - Z) W (hX.sub_section (hPS X hX)) (hPS U hU) hXh hWv)
        |>.resolve_right (show W p ≠ 0 by simpa [W, hUp] using hu)
      exact (sub_eq_zero.mp (show v - P p v = 0 by simpa [Z, hXp] using hh)).symm
    · intro hh X U hX hU hXh hUv
      have near_nonzero (Z : FieldOn E M) (hZ : Smooth Z) {p : M} (hz : Z p ≠ 0) :
          ∀ᶠ q in 𝓝 p, Z q ≠ 0 := by
        let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
        let g : M → E := fun q ↦ (e ⟨q, Z q⟩).2
        have hg : CMDiffAt ∞ g p := (contMDiffAt_section p).mp (hZ.contMDiffAt)
        have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
        have hcoord (q : M) (hq : q ∈ e.baseSet) :
            e.linearEquivAt ℝ q hq (Z q) = g q := e.linearEquivAt_apply q hq _
        have hg0 : g p ≠ 0 := by
          rw [← hcoord p hp]
          exact fun h ↦ hz ((e.linearEquivAt ℝ p hp).injective (h.trans (map_zero _).symm))
        filter_upwards [hg.continuousAt.eventually_ne hg0, e.open_baseSet.mem_nhds hp] with q hq hb
        intro hZq
        exact hq (by rw [← hcoord q hb, hZq, map_zero])
      funext p
      change mlieBracket 𝓘(ℝ, E) X U p = (0 : TangentSpace 𝓘(ℝ, E) p)
      by_cases hxp : X p = 0
      · by_cases hup : U p = 0
        · simpa only [mlieBracketWithin_univ] using
            (mlieBracketWithin_eq_zero_of_eq_zero (I := 𝓘(ℝ, E)) (s := univ) hxp hup)
        have hx : X =ᶠ[𝓝 p] (0 : FieldOn E M) := by
          filter_upwards [near_nonzero U hU hup] with q hu
          change X q = (0 : TangentSpace 𝓘(ℝ, E) q)
          rcases hh q with hq | hq
          · exact (hu (by simpa [hq] using (hUv q).symm)).elim
          · simpa [hq] using hXh q
        rw [hx.mlieBracket_vectorField_eq (Filter.EventuallyEq.rfl : U =ᶠ[𝓝 p] U)]
        exact congrFun (mlieBracket_zero_left (I := 𝓘(ℝ, E)) (W := U)) p
      · have hu : U =ᶠ[𝓝 p] (0 : FieldOn E M) := by
          filter_upwards [near_nonzero X hX hxp] with q hx
          change U q = (0 : TangentSpace 𝓘(ℝ, E) q)
          rcases hh q with hq | hq
          · simpa [hq] using (hUv q).symm
          · exact (hx (by simpa [hq] using hXh q)).elim
        rw [(Filter.EventuallyEq.rfl : X =ᶠ[𝓝 p] X).mlieBracket_vectorField_eq hu]
        exact congrFun (mlieBracket_zero_right (I := 𝓘(ℝ, E)) (W := X)) p
  · have hAvert (X Y : FieldOn E M) : Vertical P (oNeill P X Y) := fun q ↦ by
      simp [oNeill, hP]
    have hAs (X Y : FieldOn E M) (hX : Smooth X) (hY : Smooth Y) : Smooth (oNeill P X Y) := by
      have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
      have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := by
        simpa using (inferInstance : IsManifold 𝓘(ℝ, E) 2 M)
      have hB : Smooth (mlieBracket 𝓘(ℝ, E) X Y) := fun q ↦
        (hX.contMDiffAt (x := q)).mlieBracket_vectorField hY.contMDiffAt (by simp)
      exact (hPS _ hB).const_smul_section (a := (2 : ℝ)⁻¹)
    constructor
    · intro hweak X Y hX hY hXh hYh p
      have weakAt (U V : FieldOn E M) (hU : Smooth U) (hV : Smooth V)
          (hUh : Horizontal P U) (hVh : Horizontal P V) (hu : U p ≠ 0) :
          oNeill P U V p = 0 := by
        obtain ⟨f, hf, hfp, hdf⟩ := test_function p (U p) hu
        have hfV : Horizontal P (f • V) := fun q ↦ by simp [hVh q]
        have hs : oNeill P U (f • V) = f • oNeill P U V := by
          funext q
          simp only [oNeill, mlieBracket_smul_right (hf.mdifferentiableAt (by simp))
            (hV.mdifferentiableAt (by simp)), map_add, map_smul, hVh q, smul_zero,
            zero_add]
          exact smul_comm _ _ _
        have hh := hweak U (f • V) hU (hf.smul_section hV) hUh hfV p
        rw [hs, mlieBracket_smul_right (hf.mdifferentiableAt (by simp))
          ((hAs U V hU hV).mdifferentiableAt (by simp)), hfp, zero_smul, add_zero,
          map_smul, hAvert U V p] at hh
        exact (smul_eq_zero.mp hh).resolve_left hdf
      have hA0 : oNeill P X Y p = 0 := by
        by_cases hx : X p = 0
        · by_cases hy : Y p = 0
          · have hb := mlieBracketWithin_eq_zero_of_eq_zero (I := 𝓘(ℝ, E)) (s := univ) hx hy
            rw [mlieBracketWithin_univ] at hb
            simp [oNeill, hb]
          · have h := weakAt Y X hY hX hYh hXh hy
            change (2 : ℝ)⁻¹ • P p (mlieBracket 𝓘(ℝ, E) X Y p) = 0
            rw [mlieBracket_swap_apply (V := X) (W := Y), map_neg, smul_neg, ← oNeill, h, neg_zero]
        · exact weakAt X Y hX hY hXh hYh hx
      exact (smul_eq_zero.mp hA0).resolve_left (by norm_num)
    · intro hinv X Y hX hY hXh hYh
      have hz : oNeill P X Y = 0 := by
        funext p
        simp [oNeill, hinv X Y hX hY hXh hYh p]
      rw [hz, mlieBracket_zero_right]
      exact fun p ↦ map_zero (P p)

end Splitting

section Example

private def xCoord : ProductBundle →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)

private def orbitVelocity : ℝ →L[ℝ] ProductBundle :=
  (0 : ℝ →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ ℝ)

private theorem orbit_derivative (p : ProductBundle) :
    fderiv ℝ (fun a : ℝ ↦ translation a p) 0 = orbitVelocity := by
  exact ((hasFDerivAt_const (x := (0 : ℝ)) p.1).prodMk
    ((hasFDerivAt_const (x := (0 : ℝ)) p.2).add (hasFDerivAt_id _))).fderiv.trans (by simp [orbitVelocity])

private theorem bracket_value (p : ProductBundle) :
    lieBracket ℝ liftX liftY p = (0, 2 * p.1.1) := by
  have hy : HasFDerivAt liftY ((0 : ProductBundle →L[ℝ] Plane).prod
      ((2 * p.1.1) • xCoord)) p := by
    have hx : HasFDerivAt (fun q : ProductBundle ↦ q.1.1) xCoord p := xCoord.hasFDerivAt
    exact (hasFDerivAt_const (x := p) ((0, 1) : Plane)).prodMk
      (by simpa using hx.pow 2)
  have hx : fderiv ℝ liftX p = 0 := (hasFDerivAt_const (x := p) (((1, 0), 0) : ProductBundle)).fderiv
  rw [lieBracket, hx, hy.fderiv]
  simp [liftX, xCoord, smul_eq_mul]

private theorem oNeill_example (p : ProductBundle) :
    (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) = (0, p.1.1) := by
  rw [bracket_value]
  simp [verticalProjection, smul_eq_mul]

end Example

theorem OMA.solution : type_of% @OMA.S_mo_309269.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E M _ _ _ _ _ _ _ P hP hPS
    exact splitting P hP hPS
  · intro E M G F _ _ _ _ _ _ _ _ _ P act hinj hrange W hW
    have he (p : M) : ∃ v, fundamental (E := E) (F := F) act v p = W p := by
      change W p ∈ Set.range _
      rw [hrange]
      exact hW p
    constructor
    · intro p
      obtain ⟨v, hv⟩ := he p
      exact ⟨v, hv, fun w hw ↦ hinj p (hw.trans hv.symm)⟩
    · constructor
      · rintro ⟨v, rfl⟩ p q
        exact ⟨v, rfl, rfl⟩
      · intro hall
        classical
        by_cases hm : Nonempty M
        · obtain ⟨p⟩ := hm
          obtain ⟨v, hv⟩ := he p
          refine ⟨v, funext fun q ↦ ?_⟩
          obtain ⟨w, hp, hq⟩ := hall p q
          have h := hinj p (hv.trans hp.symm)
          exact h ▸ hq
        · exact ⟨0, funext fun p ↦ (hm ⟨p⟩).elim⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp [verticalProjection, liftX, liftY]
    · intro p u v
      simp [metric, verticalProjection, mul_eq_zero]
    · intro p u v hu hv
      simp [metric, hu, hv]
    · intro p u hu
      have h₁ := sq_nonneg u.1.1
      have h₂ := sq_nonneg u.1.2
      have h₃ := sq_nonneg (verticalProjection p u).2
      by_contra! hn
      have hz₁ : u.1.1 = 0 := by dsimp [metric] at hn; nlinarith
      have hz₂ : u.1.2 = 0 := by dsimp [metric] at hn; nlinarith
      have hz₃ : (verticalProjection p u).2 = 0 := by dsimp [metric] at hn; nlinarith
      have hz₄ : u.2 = 0 := by simpa [verticalProjection, hz₂] using hz₃
      exact hu (Prod.ext (Prod.ext hz₁ hz₂) hz₄)
    · intro p
      rw [oNeill_example, orbit_derivative]
      rfl
    · rintro ⟨v, hv⟩
      have h (p : ProductBundle) : p.1.1 = v := by
        have he := hv p
        rw [oNeill_example, orbit_derivative] at he
        exact congrArg Prod.snd he
      linarith [h ((0, 0), 0), h ((1, 0), 0)]
