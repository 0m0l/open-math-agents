import OMAStatements.S_mo_476698

/-!
For Benjamin Miles's question. Saturate each positive-measure basic open
set and use ergodicity. A countable intersection makes the conclusion
simultaneous for all basic open sets. A quotient preimage computation
then gives a criterion entirely in terms of subgroups of G.
-/

-- Credit: @fallen-blossom

open Set Filter Topology MeasureTheory MulAction TopologicalSpace OMA.S_mo_476698

private theorem hits {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (H : Type*) [Group H] [MulAction H X]
    [ContinuousConstSMul H X] (μ : Measure X) [ErgodicSMul H X μ]
    (U : Set X) (ho : IsOpen U) (hu : 0 < μ U) :
    ∀ᵐ x ∂μ, ∃ h : H, h • x ∈ U := by
  let V := {x : X | ∃ h : H, h • x ∈ U}
  have hV : IsOpen V := by
    have hv : V = ⋃ h : H, (h • ·) ⁻¹' U := by
      ext x
      simp [V]
    rw [hv]
    exact isOpen_iUnion fun h => ho.preimage (continuous_const_smul h)
  have hinv (k : H) : (k • ·) ⁻¹' V =ᵐ[μ] V := by
    apply EventuallyEq.of_eq
    ext x
    change (∃ h : H, h • (k • x) ∈ U) ↔ ∃ h : H, h • x ∈ U
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h * k, by rwa [mul_smul]⟩
    · rintro ⟨h, hh⟩
      exact ⟨h * k⁻¹, by rwa [mul_smul, inv_smul_smul]⟩
  have hsub : U ⊆ V := fun x hx => ⟨1, by rwa [one_smul]⟩
  have hae := aeconst_of_forall_preimage_smul_ae_eq H hV.measurableSet.nullMeasurableSet hinv
  rcases eventuallyConst_set.mp hae with hall | hnone
  · exact hall
  · have hz : μ V = 0 := by simpa using ae_iff.mp hnone
    exact ((hu.trans_le (measure_mono hsub)).ne hz.symm).elim

private theorem supportOrbit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (H : Type*) [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (μ : Measure X) [ErgodicSMul H X μ] :
    ∀ᵐ x ∂μ, closure (orbit H x) = μ.support := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  have hall : ∀ᵐ x ∂μ, ∀ U ∈ B, 0 < μ U → ∃ h : H, h • x ∈ U := by
    apply (ae_ball_iff hc).mpr
    intro U hU
    by_cases hu : 0 < μ U
    · exact (hits H μ U (hb.isOpen hU) hu).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hu h).elim
  filter_upwards [hall, Measure.support_mem_ae (μ := μ)] with x hhit hx
  apply Subset.antisymm
  · refine closure_minimal ?_ Measure.isClosed_support
    intro y hy
    obtain ⟨h, rfl⟩ := mem_orbit_iff.mp hy
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hu
    rw [← measure_preimage_smul μ h U]
    exact (Measure.mem_support_iff_forall _).mp hx _ ((continuous_const_smul h).continuousAt hu)
  · intro y hy
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨U, hU, hyU, hsub⟩ := hb.mem_nhds_iff.mp hV
    have hpos := (Measure.mem_support_iff_forall _).mp hy U ((hb.isOpen hU).mem_nhds hyU)
    obtain ⟨h, hh⟩ := hhit U hU hpos
    exact ⟨h • x, hsub hh, mem_orbit_iff.mpr ⟨h, rfl⟩⟩

private theorem quotientOrbit {G : Type*} [Group G] [TopologicalSpace G]
    (H Γ : Subgroup G) (g : G) :
    IsClosed (orbit H (g : G ⧸ Γ)) ↔ IsClosed (doubleCoset H Γ g) := by
  have he : (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' (orbit H (g : G ⧸ Γ)) =
      doubleCoset H Γ g := by
    ext y
    change (y : G ⧸ Γ) ∈ orbit H (g : G ⧸ Γ) ↔ _
    rw [mem_orbit_iff]
    constructor
    · rintro ⟨⟨h, hh⟩, heq⟩
      change (↑(h * g) : G ⧸ Γ) = ↑y at heq
      exact ⟨h, hh, (h * g)⁻¹ * y, QuotientGroup.eq.mp heq, (mul_inv_cancel_left _ _).symm⟩
    · rintro ⟨h, hh, γ, hγ, rfl⟩
      exact ⟨⟨h, hh⟩, (QuotientGroup.mk_mul_of_mem (h * g) hγ).symm⟩
  rw [← (QuotientGroup.isQuotientMap_mk Γ).isClosed_preimage, he]

private theorem normalCase {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H Γ : Subgroup G) (hn : H.Normal) (g : G) :
    IsClosed (doubleCoset H Γ g) ↔ IsClosed (doubleCoset H Γ 1) := by
  have eq : doubleCoset H Γ g = (fun y => g⁻¹ * y) ⁻¹' doubleCoset H Γ 1 := by
    ext y
    change y ∈ doubleCoset H Γ g ↔ g⁻¹ * y ∈ doubleCoset H Γ 1
    constructor
    · rintro ⟨h, hh, γ, hγ, rfl⟩
      exact ⟨_, hn.conj_mem' h hh g, γ, hγ, by simp [mul_assoc]⟩
    · rintro ⟨h, hh, γ, hγ, hy⟩
      refine ⟨_, hn.conj_mem h hh g, γ, hγ, ?_⟩
      calc
        y = g * (g⁻¹ * y) := (mul_inv_cancel_left _ _).symm
        _ = _ := by rw [hy]; simp [mul_assoc]
  rw [eq]
  constructor
  · intro h
    have hh := h.preimage (continuous_const.mul continuous_id : Continuous fun y : G => g * y)
    simpa [Set.preimage_preimage, Function.comp_def] using hh
  · intro h
    exact h.preimage (continuous_const.mul continuous_id)

theorem OMA.solution : type_of% @OMA.S_mo_476698.main := by
  intro G _ _ _ _ H Γ _ _ μ _ _
  let _ : ContinuousConstSMul H (G ⧸ Γ) := ⟨fun h => continuous_const_smul (h : G)⟩
  have hdense := supportOrbit H μ
  have sufficesClosed (hH : IsClosed (H : Set G)) (h : ∀ g : G, IsClosed (doubleCoset H Γ g)) :
      ClosedOrbitLaw H Γ μ := by
    obtain ⟨x, hx⟩ := hdense.exists
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hc := (quotientOrbit H Γ g).mpr (h g)
    rw [hc.closure_eq] at hx
    refine ⟨hH, inferInstance, ↑g, hc, hx.symm, ?_⟩
    rw [hx]
    have hfull : μ.support =ᵐ[μ] univ := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      exact propext ⟨fun _ => mem_univ y, fun _ => hy⟩
    exact (measure_congr hfull).trans measure_univ
  refine ⟨hdense, sufficesClosed, ?_⟩
  intro hn hH
  constructor
  · rintro ⟨_, _, x, hx, _, _⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (normalCase H Γ hn g).mp ((quotientOrbit H Γ g).mp hx)
  · intro h
    exact sufficesClosed hH fun g => (normalCase H Γ hn g).mpr h

