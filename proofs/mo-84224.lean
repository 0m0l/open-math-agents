import OMAStatements.S_mo_84224

open OMA.S_mo_84224
open scoped Manifold ContDiff
open Set Function ContinuousLinearMap

namespace OMA.P_mo_84224

lemma regular {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : E → F} {A : E →L[ℝ] F} {U : Set E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hs : ContDiffOn ℝ ∞ H U)
    (hd : HasFDerivAt H A a) (hA : Surjective A) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      a ∈ e.source ∧ e.source ⊆ U ∧ ∀ x ∈ e.source, H x = 0 ↔ e x ∈ A.ker := by
  classical
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, hR⟩ := HasRightInverse.of_surjective_of_finiteDimensional hA
  let g : E → E := fun x => x - R (A x) + R (H x)
  have hg : ContDiffOn ℝ ∞ g U := by
    exact (contDiffOn_id.sub (R.contDiff.comp A.contDiff).contDiffOn).add
      (R.contDiff.comp_contDiffOn hs)
  have hg' : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    simpa [g, Function.comp_def, Pi.sub_def, Pi.add_def] using ((hasFDerivAt_id a).sub (R.hasFDerivAt.comp a A.hasFDerivAt)).add
      (R.hasFDerivAt.comp a hd)
  let e := (hg.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph g hg' (by simp)
  let V := U ∩ (fderiv ℝ g) ⁻¹' {L : E →L[ℝ] E | IsUnit L}
  have hV : IsOpen V := (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU Units.isOpen
  have haV : a ∈ V := ⟨ha, by
    change IsUnit (fderiv ℝ g a)
    rw [hg'.fderiv]
    exact isUnit_one⟩
  let e' := e.restrOpen V hV
  have hs' : e'.source ⊆ U := fun x hx => (show x ∈ e.source ∩ V from hx).2.1
  have he' : (e' : E → E) = g := rfl
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := (hg.mono hs').contMDiffOn
      contMDiffOn_invFun := by
        apply ContDiffOn.contMDiffOn
        intro y hy
        have hx := e'.map_target hy
        have hc := hg.contDiffAt (hU.mem_nhds (hs' hx))
        have hu : IsUnit (fderiv ℝ g (e'.symm y)) :=
          (show e'.symm y ∈ e.source ∩ V from hx).2.2
        obtain ⟨u, hu⟩ := hu
        have hl : HasFDerivAt e' (ContinuousLinearEquiv.ofUnit u : E →L[ℝ] E) (e'.symm y) := by
          rw [he']
          change HasFDerivAt g (↑u : E →L[ℝ] E) (e'.symm y)
          rw [hu]
          exact (hc.differentiableAt (by simp)).hasFDerivAt
        exact (e'.contDiffAt_symm hy hl (by rw [he']; exact hc)).contDiffWithinAt }
  refine ⟨Φ, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source .., haV⟩, hs', ?_⟩
  intro x hx
  change H x = 0 ↔ A (g x) = 0
  simp only [g, map_add, map_sub, hR (A x), hR (H x), sub_self, zero_add]

lemma coord {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (x : M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    let c := chartAt E x
    let d := chartAt F (f x)
    let h := d ∘ f ∘ c.symm
    ∃ U : Set E, IsOpen U ∧ c x ∈ U ∧ U ⊆ c.target ∧
      MapsTo (f ∘ c.symm) U d.source ∧ ContDiffOn ℝ ∞ h U ∧
      HasFDerivAt h (tder f x) (c x) := by
  dsimp only
  let c := chartAt E x
  let d := chartAt F (f x)
  let U := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have ho : IsOpen U := (hf.continuous.comp_continuousOn c.symm.continuousOn).isOpen_inter_preimage c.open_target d.open_source
  have hx : c x ∈ U := ⟨mem_chart_target E x, by
    change f (c.symm (c x)) ∈ d.source
    rw [c.left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _⟩
  have hcs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hds : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ d d.source := contMDiffOn_chart
  refine ⟨U, ho, hx, inter_subset_left, inter_subset_right, ?_, ?_⟩
  · exact (hds.comp (hf.comp_contMDiffOn (hcs.mono inter_subset_left)) inter_subset_right).contDiffOn
  · have hm : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := (hf x).mdifferentiableAt (by simp)
    have h := hm.hasMFDerivAt.2
    change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,F) x f : E → F)
      (tder (E := E) (F := F) f x) (range (𝓘(ℝ,E) : E → E)) (extChartAt 𝓘(ℝ,E) x x) at h
    apply HasFDerivWithinAt.hasFDerivAt (s := univ) _ Filter.univ_mem
    simpa only [tder, writtenInExtChartAt, extChartAt_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, Function.id_comp, Function.comp_id] using h

end OMA.P_mo_84224

open OMA.P_mo_84224

theorem OMA.solution : type_of% @OMA.S_mo_84224.main := by
  classical
  intro E₁ E₂ E₃ F _ _ _ _ _ _ _ _ _ _ _ _ M₁ M₂ M₃ N _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ ht p hp
  rcases p with ⟨x₁,x₂,x₃⟩
  obtain ⟨h12,h23⟩ := hp
  obtain ⟨U₁,o₁,m₁,s₁,t₁,c₁,d₁⟩ := coord (E := E₁) (F := F) f₁ x₁ hf₁
  obtain ⟨U₂,o₂,m₂,s₂,t₂,c₂,d₂⟩ := coord (E := E₂) (F := F) f₂ x₂ hf₂
  obtain ⟨U₃,o₃,m₃,s₃,t₃,c₃,d₃⟩ := coord (E := E₃) (F := F) f₃ x₃ hf₃
  let E := E₁ × E₂ × E₃
  let a : E := (chartAt E₁ x₁ x₁, chartAt E₂ x₂ x₂, chartAt E₃ x₃ x₃)
  let U := U₁ ×ˢ (U₂ ×ˢ U₃)
  let L := (tder (E := E₁) (F := F) f₁ x₁).prodMap ((tder (E := E₂) (F := F) f₂ x₂).prodMap (tder (E := E₃) (F := F) f₃ x₃))
  let D : (F × F × F) →L[ℝ] F × F :=
    ((fst ℝ F (F × F)) - (fst ℝ F F).comp (snd ℝ F (F × F))).prod
      (((fst ℝ F F) - (snd ℝ F F)).comp (snd ℝ F (F × F)))
  let A := D.comp L
  let H : E → F × F := fun z => D ((chartAt F (f₁ x₁)) (f₁ ((chartAt E₁ x₁).symm z.1)),
    (chartAt F (f₂ x₂)) (f₂ ((chartAt E₂ x₂).symm z.2.1)),
    (chartAt F (f₃ x₃)) (f₃ ((chartAt E₃ x₃).symm z.2.2)))
  have hA : Surjective A := by
    intro w
    obtain ⟨v₁,v₂,v₃,t,he⟩ := ht x₁ x₂ x₃ h12 h23 (w.1 + w.2,w.2,0)
    refine ⟨(v₁,v₂,v₃), ?_⟩
    have e := congrArg D he
    simpa [A, D, L, add_sub_add_right_eq_sub] using e
  have hd : HasFDerivAt H A a := D.hasFDerivAt.comp a (HasFDerivAt.prodMap a d₁ (HasFDerivAt.prodMap a.2 d₂ d₃))
  have hc : ContDiffOn ℝ ∞ H U := D.contDiff.comp_contDiffOn (c₁.prodMap (c₂.prodMap c₃))
  obtain ⟨e,he,hes,hek⟩ := regular (o₁.prod (o₂.prod o₃)) (show a ∈ U from ⟨m₁,m₂,m₃⟩) hc hd hA
  let I := 𝓘(ℝ,E₁).prod (𝓘(ℝ,E₂).prod 𝓘(ℝ,E₃))
  let c := chartAt (ModelProd E₁ (ModelProd E₂ E₃)) (x₁,x₂,x₃)
  let Φ : PartialDiffeomorph I 𝓘(ℝ,E) (M₁ × M₂ × M₃) E ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := by
        exact contMDiffOn_extChartAt (I := I) (x := (x₁,x₂,x₃))
      contMDiffOn_invFun := by
        have htarget : (extChartAt I (x₁,x₂,x₃)).target = c.target := by
          rw [extChartAt_target, I.range_eq_univ, inter_univ]
          rfl
        have hh := contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x₁,x₂,x₃)
        rw [htarget] at hh
        exact hh }
  refine ⟨Φ.trans e, ⟨mem_chart_source (ModelProd E₁ (ModelProd E₂ E₃)) _, he⟩, A.ker, ?_⟩
  rintro ⟨y₁,y₂,y₃⟩ hy
  have hy' : (y₁,y₂,y₃) ∈ c.source ∧ c (y₁,y₂,y₃) ∈ e.source := hy
  obtain ⟨hy₁,hy₂,hy₃⟩ := (show y₁ ∈ (chartAt E₁ x₁).source ∧ y₂ ∈ (chartAt E₂ x₂).source ∧ y₃ ∈ (chartAt E₃ x₃).source from hy'.1)
  obtain ⟨hu₁,hu₂,hu₃⟩ := (show c (y₁,y₂,y₃) ∈ U from hes hy'.2)
  have hyf₁ := t₁ hu₁
  have hyf₂ := t₂ hu₂
  have hyf₃ := t₃ hu₃
  change f₁ ((chartAt E₁ x₁).symm (chartAt E₁ x₁ y₁)) ∈ (chartAt F (f₁ x₁)).source at hyf₁
  change f₂ ((chartAt E₂ x₂).symm (chartAt E₂ x₂ y₂)) ∈ (chartAt F (f₂ x₂)).source at hyf₂
  change f₃ ((chartAt E₃ x₃).symm (chartAt E₃ x₃ y₃)) ∈ (chartAt F (f₃ x₃)).source at hyf₃
  rw [(chartAt E₁ x₁).left_inv hy₁, h12, h23] at hyf₁
  rw [(chartAt E₂ x₂).left_inv hy₂, h23] at hyf₂
  rw [(chartAt E₃ x₃).left_inv hy₃] at hyf₃
  change _ ↔ e (c (y₁,y₂,y₃)) ∈ A.ker
  rw [← hek _ hy'.2]
  change _ ↔ D (chartAt F (f₁ x₁) (f₁ ((chartAt E₁ x₁).symm (chartAt E₁ x₁ y₁))),
    chartAt F (f₂ x₂) (f₂ ((chartAt E₂ x₂).symm (chartAt E₂ x₂ y₂))),
    chartAt F (f₃ x₃) (f₃ ((chartAt E₃ x₃).symm (chartAt E₃ x₃ y₃)))) = 0
  rw [(chartAt E₁ x₁).left_inv hy₁, (chartAt E₂ x₂).left_inv hy₂,
    (chartAt E₃ x₃).left_inv hy₃, h12, h23]
  simp [D, sub_eq_zero]
  exact ⟨fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩, fun h =>
    ⟨(chartAt F (f₃ x₃)).injOn hyf₁ hyf₂ h.1, (chartAt F (f₃ x₃)).injOn hyf₂ hyf₃ h.2⟩⟩
