import OMAStatements.S_mo_304620

open OMA.S_mo_304620
open IntermediateField IsLocalRing
open scoped Topology

namespace OMA.P_mo_304620

section Residue

variable {U Γ : Type*} [Field U] [LinearOrderedCommGroupWithZero Γ] [Valued U Γ]

variable (U Γ) in
private abbrev ambientValuation : Valuation U Γ := Valued.v

lemma mem_residueImage {V : ValuationSubring U} {E : Subfield U} {x : ResidueField V} :
    x ∈ residueImage V E ↔ ∃ y : V, y.val ∈ E ∧ residue V y = x := by
  rw [residueImage, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := residue_surjective y
    exact ⟨valuationRingMap V E.subtype z, z.val.property, by
      rwa [ResidueField.map_residue] at hy⟩
  · rintro ⟨y, hy, rfl⟩
    let z : V.comap E.subtype := ⟨⟨y.val, hy⟩, y.property⟩
    exact ⟨residue _ z, by rw [ResidueField.map_residue]; rfl⟩

/-- Every residue class has a representative in the dense subfield. -/
lemma residueImage_of_dense {E F : Subfield U} (hEF : E ≤ F)
    (hDense : (F : Set U) ⊆ closure (E : Set U)) :
    residueImage (ambientValuation U Γ).valuationSubring E =
      residueImage (ambientValuation U Γ).valuationSubring F := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_residueImage.mp hx
    exact mem_residueImage.mpr ⟨y, hEF hy, rfl⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_residueImage.mp hx
    let v := ambientValuation U Γ
    let B : Set U := {z | v.restrict (z - y.val) < 1}
    have hB : IsOpen B :=
      (Valued.isOpen_ball U 1).preimage (continuous_id.sub continuous_const)
    have hyB : y.val ∈ B := by simp [B]
    obtain ⟨z, hzB, hzE⟩ := mem_closure_iff.mp (hDense hy) B hB hyB
    have hlt : v (z - y.val) < 1 :=
      v.restrict_lt_one_iff.mp hzB
    have hzV : z ∈ (ambientValuation U Γ).valuationSubring := by
      rw [(ambientValuation U Γ).mem_valuationSubring_iff, ← sub_add_cancel z y.val]
      exact ((ambientValuation U Γ).map_add _ _).trans (max_le hlt.le y.property)
    refine mem_residueImage.mpr ⟨⟨z, hzV⟩, hzE, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, (ambientValuation U Γ).mem_maximalIdeal_iff]
    exact hlt

end Residue

section Extension

variable {Z L C U : Type*} [Field Z] [Field L] [Field C] [Field U]
    [Algebra Z L] [Algebra L U] [Algebra C U]

def up (M : IntermediateField Z L) : IntermediateField C U :=
  IntermediateField.adjoin C (algebraMap L U '' (M : Set L))

noncomputable def down (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L)) (N : IntermediateField C U) :
    IntermediateField Z L :=
  IntermediateField.fixedField (N.fixingSubgroup.map e.toMonoidHom)

variable (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
variable (he : ∀ (σ : U ≃ₐ[C] U) (x : L),
    algebraMap L U (e σ x) = σ (algebraMap L U x))

lemma mem_up (M : IntermediateField Z L) {x : L} (hx : x ∈ M) :
    algebraMap L U x ∈ up (C := C) (U := U) M :=
  IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩

include he in
lemma mem_mapped_fixedField (J : Subgroup (U ≃ₐ[C] U)) (x : L) :
    x ∈ IntermediateField.fixedField (J.map e.toMonoidHom) ↔
      algebraMap L U x ∈ IntermediateField.fixedField J := by
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ hσ
    have hx := h (e σ) ⟨σ, hσ, rfl⟩
    rw [← he]
    exact congrArg (algebraMap L U) hx
  · intro h σ hσ
    obtain ⟨τ, hτ, hστ⟩ := hσ
    apply (algebraMap L U).injective
    rw [← show e τ = σ from hστ, he]
    exact h τ hτ

include he in
lemma mem_down [IsGalois C U] (N : IntermediateField C U) (x : L) :
    x ∈ down e N ↔ algebraMap L U x ∈ N := by
  rw [down, mem_mapped_fixedField e he, InfiniteGalois.fixedField_fixingSubgroup]

include he

lemma fixing_up (M : IntermediateField Z L) :
    (up (C := C) (U := U) M).fixingSubgroup = M.fixingSubgroup.comap e.toMonoidHom := by
  ext σ
  rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    exact (algebraMap L U).injective ((he σ x).trans (h _ (mem_up M hx)))
  · intro h y hy
    change y ∈ IntermediateField.adjoin C (algebraMap L U '' (M : Set L)) at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← he]
      exact congrArg (algebraMap L U) (h x hx)
    | algebraMap z => exact σ.commutes z
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]

/-- Restriction preserves the subgroup index that computes the field degree. -/
lemma finrank_up [IsGalois Z L] [IsGalois C U] (M : IntermediateField Z L) :
    Module.finrank C (up (C := C) (U := U) M) = Module.finrank Z M := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.finrank_eq_fixingSubgroup_index, fixing_up e he]
  exact Subgroup.index_comap_of_surjective _ e.surjective

lemma finite_up [IsGalois Z L] [IsGalois C U] (M : IntermediateField Z L) :
    FiniteDimensional C (up (C := C) (U := U) M) ↔ FiniteDimensional Z M := by
  constructor
  · intro h
    exact Module.finite_of_finrank_pos (finrank_up e he M ▸
      (Module.finrank_pos : 0 < Module.finrank C (up (C := C) (U := U) M)))
  · intro h
    exact Module.finite_of_finrank_pos ((finrank_up e he M).symm ▸
      (Module.finrank_pos : 0 < Module.finrank Z M))

lemma continuous_restriction [IsGalois Z L] [IsGalois C U] : Continuous e := by
  apply continuous_of_continuousAt_one e
  rw [ContinuousAt, e.map_one, Filter.tendsto_def]
  intro s hs
  obtain ⟨M, hM, hMs⟩ := (krullTopology_mem_nhds_one_iff Z L s).mp hs
  apply (krullTopology_mem_nhds_one_iff C U _).mpr
  refine ⟨up M, (finite_up e he M).mpr hM, ?_⟩
  intro σ hσ
  apply hMs
  rwa [fixing_up e he] at hσ

/-- An intermediate field of the localization is generated by its intersection with the original field. -/
lemma up_down [IsGalois Z L] [IsGalois C U] (N : IntermediateField C U) :
    up (down e N) = N := by
  have hClosed : IsClosed (↑(N.fixingSubgroup.map e.toMonoidHom) : Set (L ≃ₐ[Z] L)) := by
    rw [Subgroup.coe_map]
    exact ((InfiniteGalois.fixingSubgroup_isClosed N).isCompact.image
      (continuous_restriction e he)).isClosed
  have hFix := InfiniteGalois.fixingSubgroup_fixedField
    (⟨N.fixingSubgroup.map e.toMonoidHom, hClosed⟩ : ClosedSubgroup (L ≃ₐ[Z] L))
  have hEq : (up (down e N)).fixingSubgroup = N.fixingSubgroup := by
    rw [fixing_up e he, down, hFix]
    ext σ
    constructor
    · rintro ⟨τ, hτ, hτσ⟩
      exact (e.injective (show e τ = e σ from hτσ)) ▸ hτ
    · exact fun hσ ↦ ⟨σ, hσ, rfl⟩
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
    congrArg IntermediateField.fixedField hEq

end Extension

section Transfer

variable {Z L C U Γ : Type*} [Field Z] [Field L] [Field C] [Field U]
    [LinearOrderedCommGroupWithZero Γ] [Valued U Γ]
    [Algebra Z L] [Algebra L U] [Algebra C U]
    [IsGalois Z L] [IsGalois C U]

variable (U Γ) in
private abbrev V : ValuationSubring U := (Valued.v : Valuation U Γ).valuationSubring

variable (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
variable (he : ∀ (σ : U ≃ₐ[C] U) (x : L),
    algebraMap L U (e σ x) = σ (algebraMap L U x))
variable (hdense : Set.range (algebraMap C U) ⊆
    closure (Set.range ((algebraMap L U).comp (algebraMap Z L))))

include he hdense in
lemma finite_unramified_up (M : IntermediateField Z L) :
    FiniteUnramified (V U Γ) (RingHom.id U) (up (C := C) (U := U) M) ↔
      FiniteUnramified (V U Γ) (algebraMap L U) M := by
  let A := ((algebraMap L U).comp (algebraMap Z L)).fieldRange
  let B := (algebraMap C U).fieldRange
  let E := M.toSubfield.map (algebraMap L U)
  let F := (up (C := C) (U := U) M).toSubfield
  have hAB : A ≤ B := by
    rintro x ⟨z, rfl⟩
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C) (K := U) _).mpr
    intro σ
    rw [RingHom.comp_apply, ← he, AlgEquiv.commutes]
  have hA : residueImage (V U Γ) A = residueImage (V U Γ) B :=
    residueImage_of_dense hAB hdense
  have hEF : E ≤ F := by
    rintro y ⟨x, hx, rfl⟩
    exact mem_up M hx
  have hBase : ∀ x : C, algebraMap C U x ∈ E.topologicalClosure := by
    intro x
    apply closure_mono _ (hdense ⟨x, rfl⟩)
    rintro y ⟨z, rfl⟩
    exact ⟨algebraMap Z L z, M.algebraMap_mem z, rfl⟩
  have hF : (F : Set U) ⊆ closure (E : Set U) := by
    let D : IntermediateField C U := E.topologicalClosure.toIntermediateField hBase
    have hFD : up (C := C) (U := U) M ≤ D := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro y ⟨x, hx, rfl⟩
      exact subset_closure (show algebraMap L U x ∈ E from ⟨x, hx, rfl⟩)
    exact hFD
  have hResidue : residueImage (V U Γ) E = residueImage (V U Γ) F :=
    residueImage_of_dense hEF hF
  have hId : F.map (RingHom.id U) = F := by
    ext x
    simp [Subfield.mem_map]
  unfold FiniteUnramified
  rw [RingHom.id_comp, show (up (C := C) (U := U) M).toSubfield.map
    (RingHom.id U) = F from hId]
  change (FiniteDimensional C (up (C := C) (U := U) M) ∧
      residueDegreeCondition (residueImage (V U Γ) B) (residueImage (V U Γ) F)
        (Module.finrank C (up (C := C) (U := U) M))) ↔
    (FiniteDimensional Z M ∧
      residueDegreeCondition (residueImage (V U Γ) A) (residueImage (V U Γ) E)
        (Module.finrank Z M))
  rw [finite_up e he, finrank_up e he, hA, hResidue]

end Transfer

end OMA.P_mo_304620

open OMA.P_mo_304620

theorem OMA.solution : type_of% @OMA.S_mo_304620.main := by
  intro Z L C U Γ _ _ _ _ _ _ _ _ _ _ _ e he hdense J hloc
  constructor
  · intro x hx
    obtain ⟨N, hN, hxN, hNu⟩ := hloc.1 _ ((mem_mapped_fixedField e he J x).mp hx)
    refine ⟨down e N, ?_, (mem_down e he N x).mpr hxN, ?_⟩
    · intro y hy
      exact (mem_mapped_fixedField e he J y).mpr (hN ((mem_down e he N y).mp hy))
    · apply (finite_unramified_up e he hdense _).mp
      rwa [up_down e he]
  · intro M hM x hx
    obtain ⟨N, _, hxN, hNu⟩ := hM x hx
    have hUp := (finite_unramified_up e he hdense N).mpr hNu
    have hUnram : Unramified _ (RingHom.id U) (up (C := C) N) :=
      fun y hy ↦ ⟨up N, le_rfl, hy, hUp⟩
    exact (mem_mapped_fixedField e he J x).mpr
      (hloc.2 hUnram (mem_up N hxN))
