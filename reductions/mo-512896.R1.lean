import OMAStatements.S_mo_512896

/-! Realize a closed incidence relation by gluing isolated integers to a
topological remainder. Compact projections are closed, so candidates need
only test their compact-set rules at weak P-points of the Stone remainder.
The density input follows from Kunen, Weak P-points in N* (1980): every
infinite subset of the integers supports a clopen copy of the remainder.
The existence of the incidence data is the open construction step. -/

-- Uses note #499053: compact-set transversals for an open discrete core.
-- Uses note #501111: the closed-relation model and its unresolved existence.

namespace OMA.R_mo_512896_R1

open Set Filter Topology

def H1 : Prop :=
  ∀ data : Set ℕ, data.Infinite → ∃ trace : Ultrafilter ℕ, data ∈ trace ∧
    (∀ point : ℕ, trace ≠ pure point) ∧ ∀ others : Set (Ultrafilter ℕ), others.Countable →
      (∀ other ∈ others, ∀ point : ℕ, other ≠ pure point) → trace ∉ others → trace ∉ closure others

def H2 : Prop :=
  let probe := fun trace : Ultrafilter ℕ => (∀ point : ℕ, trace ≠ pure point) ∧
    ∀ others : Set (Ultrafilter ℕ), others.Countable →
      (∀ other ∈ others, ∀ point : ℕ, other ≠ pure point) → trace ∉ others → trace ∉ closure others
  ∃ (Limits : Type) (rest : TopologicalSpace Limits), letI : TopologicalSpace Limits := rest
    ∃ (relation : Ultrafilter ℕ → Limits → Prop) (levels : ℕ → Set Limits),
    let covers := fun (data : Set ℕ) (limits : Set Limits) =>
      ∀ trace : Ultrafilter ℕ, probe trace → data ∈ trace → ∃ point ∈ limits, relation trace point
    IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2} ∧
    (∀ left right : Set Limits, IsCompact left → IsCompact right → IsCompact (left ∩ right)) ∧
    (∀ (data : Set ℕ) (left right : Set Limits), IsCompact left → IsCompact right →
      covers data left → covers data right → covers data (left ∩ right)) ∧
    (∀ index : ℕ, IsCompact (levels index) ∧ covers univ (levels index)) ∧
    ∃ bad : Ultrafilter ℕ, (∀ point : ℕ, bad ≠ pure point) ∧
      ∀ point ∈ ⋂ index, levels index, ¬ relation bad point

variable {Limits : Type} [TopologicalSpace Limits]

lemma gluing_topology (relation : Ultrafilter ℕ → Limits → Prop) :
    ∃ joined : TopologicalSpace (ℕ ⊕ Limits), ∀ area : Set (ℕ ⊕ Limits),
      joined.IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧ ∀ trace point, relation trace point →
        Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace := by
  let joined : TopologicalSpace (ℕ ⊕ Limits) := {
    IsOpen := fun area => IsOpen (Sum.inr ⁻¹' area) ∧ ∀ trace point, relation trace point →
      Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace
    isOpen_univ := ⟨by simp, fun _ _ _ _ => Filter.univ_mem⟩
    isOpen_inter := fun _ _ one two => ⟨one.1.inter two.1, fun trace point hits member =>
      inter_mem (one.2 trace point hits member.1) (two.2 trace point hits member.2)⟩
    isOpen_sUnion := by
      intro family opened
      constructor
      · rw [preimage_sUnion]
        exact isOpen_biUnion fun area member => (opened area member).1
      · rintro trace point hits ⟨area, member, contains⟩
        exact Filter.mem_of_superset ((opened area member).2 trace point hits contains)
          (preimage_mono (subset_sUnion_of_mem member)) }
  exact ⟨joined, fun _ => Iff.rfl⟩

lemma separated (relation : Ultrafilter ℕ → Limits → Prop)
    (closed : IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2})
    {trace : Ultrafilter ℕ} {point : Limits} (miss : ¬ relation trace point) :
    ∃ data : Set ℕ, data ∈ trace ∧ ∃ hood : Set Limits, IsOpen hood ∧ point ∈ hood ∧
      ∀ other limit, data ∈ other → limit ∈ hood → ¬ relation other limit := by
  obtain ⟨left, right, openLeft, openRight, inLeft, inRight, avoid⟩ :=
    isOpen_prod_iff.mp closed.isOpen_compl trace point miss
  obtain ⟨basic, ⟨data, rfl⟩, contains, inside⟩ :=
    ultrafilterBasis_is_basis.mem_nhds_iff.mp (openLeft.mem_nhds inLeft)
  exact ⟨data, contains, right, openRight, inRight, fun other limit present near =>
    avoid (show (other, limit) ∈ left ×ˢ right from ⟨inside present, near⟩)⟩

lemma supported_map {Source Target : Type} {embedding : Source → Target} (injective : Function.Injective embedding)
    (trace : Ultrafilter Target) (support : range embedding ∈ trace) : ∃ pre : Ultrafilter Source, pre.map embedding = trace := by
  refine ⟨trace.comap injective support, Ultrafilter.coe_injective ?_⟩
  rw [Ultrafilter.coe_map, Ultrafilter.coe_comap, Filter.map_comap_of_mem support]

section Gluing

variable (relation : Ultrafilter ℕ → Limits → Prop) [TopologicalSpace (ℕ ⊕ Limits)]

lemma region_open (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (data : Set ℕ) (limits : Set Limits) :
    IsOpen (Sum.elim data limits : Set (ℕ ⊕ Limits)) ↔ IsOpen limits ∧
      ∀ trace point, relation trace point → point ∈ limits → data ∈ trace := opens _

lemma data_limit (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (closed : IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2})
    (trace : Ultrafilter ℕ) (point : Limits) :
    (trace.map (Sum.inl : ℕ → ℕ ⊕ Limits)).toFilter ≤ 𝓝 (Sum.inr point : ℕ ⊕ Limits) ↔ relation trace point := by
  constructor
  · intro converges
    by_contra miss
    obtain ⟨data, present, hood, openHood, near, avoid⟩ := separated relation closed miss
    have opened := (region_open relation opens dataᶜ hood).mpr ⟨openHood, by
      intro other limit hits inHood
      exact Ultrafilter.compl_mem_iff_notMem.mpr fun found => avoid other limit found inHood hits⟩
    have opposite : dataᶜ ∈ trace := le_nhds_iff.mp converges (Sum.elim dataᶜ hood) near opened
    exact Ultrafilter.compl_mem_iff_notMem.mp opposite present
  · intro hits
    exact le_nhds_iff.mpr fun area member opened => ((opens area).mp opened).2 trace point hits member

lemma discrete_limit (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (trace : Ultrafilter ℕ) (point : ℕ) :
    (trace.map (Sum.inl : ℕ → ℕ ⊕ Limits)).toFilter ≤ 𝓝 (Sum.inl point : ℕ ⊕ Limits) ↔ trace = pure point := by
  constructor
  · intro converges
    have opened := (region_open relation opens ({point} : Set ℕ) ∅).mpr
      ⟨isOpen_empty, fun _ _ _ impossible => False.elim impossible⟩
    have present : {point} ∈ trace := le_nhds_iff.mp converges (Sum.elim ({point} : Set ℕ) (∅ : Set Limits)) rfl opened
    obtain ⟨value, same, eq⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton point) present
    exact (mem_singleton_iff.mp same) ▸ eq
  · rintro rfl
    exact le_nhds_iff.mpr fun _ member _ => member

lemma rest_limit (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (trace : Ultrafilter Limits) (point : Limits) :
    (trace.map (Sum.inr : Limits → ℕ ⊕ Limits)).toFilter ≤ 𝓝 (Sum.inr point : ℕ ⊕ Limits) ↔ trace.toFilter ≤ 𝓝 point := by
  constructor
  · intro converges
    apply le_nhds_iff.mpr
    intro hood contains opened
    have both := (region_open relation opens (univ : Set ℕ) hood).mpr ⟨opened, fun _ _ _ _ => univ_mem⟩
    exact le_nhds_iff.mp converges (Sum.elim univ hood) contains both
  · exact fun converges => le_nhds_iff.mpr fun area member opened =>
      le_nhds_iff.mp converges (Sum.inr ⁻¹' area) member ((opens area).mp opened).1

lemma no_rest_to_data (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (trace : Ultrafilter Limits) (point : ℕ) :
    ¬ (trace.map (Sum.inr : Limits → ℕ ⊕ Limits)).toFilter ≤ 𝓝 (Sum.inl point : ℕ ⊕ Limits) := by
  intro converges
  have opened := (region_open relation opens ({point} : Set ℕ) ∅).mpr
    ⟨isOpen_empty, fun _ _ _ impossible => False.elim impossible⟩
  have impossible : (∅ : Set Limits) ∈ trace := le_nhds_iff.mp converges (Sum.elim ({point} : Set ℕ) (∅ : Set Limits)) rfl opened
  exact Filter.empty_notMem trace.toFilter impossible

lemma compact_iff (opens : ∀ area : Set (ℕ ⊕ Limits), IsOpen area ↔ IsOpen (Sum.inr ⁻¹' area) ∧
    ∀ trace point, relation trace point → Sum.inr point ∈ area → Sum.inl ⁻¹' area ∈ trace)
    (closed : IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2}) (area : Set (ℕ ⊕ Limits)) :
    IsCompact area ↔ IsCompact (Sum.inr ⁻¹' area) ∧ ∀ trace : Ultrafilter ℕ, (∀ point, trace ≠ pure point) →
      Sum.inl ⁻¹' area ∈ trace → ∃ point ∈ Sum.inr ⁻¹' area, relation trace point := by
  constructor
  · intro compact
    constructor
    · apply isCompact_iff_ultrafilter_le_nhds'.mpr
      intro trace member
      obtain ⟨point, inside, converges⟩ := compact.ultrafilter_le_nhds' (trace.map Sum.inr) member
      cases point with
      | inl value => exact False.elim (no_rest_to_data relation opens trace value converges)
      | inr value => exact ⟨value, inside, (rest_limit relation opens trace value).mp converges⟩
    · intro trace free member
      obtain ⟨point, inside, converges⟩ := compact.ultrafilter_le_nhds' (trace.map Sum.inl) member
      cases point with
      | inl value => exact False.elim (free value ((discrete_limit relation opens trace value).mp converges))
      | inr value => exact ⟨value, inside, (data_limit relation opens closed trace value).mp converges⟩
  · rintro ⟨compact, covering⟩
    apply isCompact_iff_ultrafilter_le_nhds'.mpr
    intro trace member
    have branches : range (Sum.inl : ℕ → ℕ ⊕ Limits) ∈ trace ∨ range Sum.inr ∈ trace :=
      trace.union_mem_iff.mp (by rw [range_inl_union_range_inr]; exact Filter.univ_mem)
    rcases branches with onData | onRest
    · obtain ⟨pre, rfl⟩ := supported_map Sum.inl_injective trace onData
      by_cases free : ∀ value, pre ≠ pure value
      · obtain ⟨value, inside, meets⟩ := covering pre free member
        exact ⟨Sum.inr value, inside, (data_limit relation opens closed pre value).mpr meets⟩
      · push Not at free
        obtain ⟨value, rfl⟩ := free
        exact ⟨Sum.inl value, member, (discrete_limit relation opens (pure value) value).mpr rfl⟩
    · obtain ⟨pre, rfl⟩ := supported_map Sum.inr_injective trace onRest
      obtain ⟨value, inside, converges⟩ := compact.ultrafilter_le_nhds' pre member
      exact ⟨Sum.inr value, inside, (rest_limit relation opens pre value).mpr converges⟩

end Gluing

lemma compact_projection_closed (relation : Ultrafilter ℕ → Limits → Prop)
    (closed : IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2})
    {limits : Set Limits} (compact : IsCompact limits) : IsClosed {trace | ∃ point ∈ limits, relation trace point} := by
  let : CompactSpace limits := isCompact_iff_compactSpace.mp compact
  let pairs : Set (Ultrafilter ℕ × limits) := {pair | relation pair.1 (pair.2 : Limits)}
  have closedPairs : IsClosed pairs :=
    closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have projected := isClosedMap_fst_of_compactSpace pairs closedPairs
  have same : Prod.fst '' pairs = {trace | ∃ point ∈ limits, relation trace point} := by
    ext trace
    constructor
    · rintro ⟨⟨other, point⟩, hits, rfl⟩; exact ⟨point.val, point.property, hits⟩
    · rintro ⟨point, inside, hits⟩; exact ⟨⟨trace, ⟨point, inside⟩⟩, hits, rfl⟩
  rwa [same] at projected

lemma dense_testing (relation : Ultrafilter ℕ → Limits → Prop)
    (closed : IsClosed {pair : Ultrafilter ℕ × Limits | relation pair.1 pair.2}) (probe : Ultrafilter ℕ → Prop)
    (dense : ∀ data : Set ℕ, data.Infinite → ∃ trace : Ultrafilter ℕ, probe trace ∧ data ∈ trace)
    {data : Set ℕ} {limits : Set Limits} (compact : IsCompact limits)
    (tested : ∀ trace : Ultrafilter ℕ, probe trace → data ∈ trace → ∃ point ∈ limits, relation trace point) :
    ∀ trace : Ultrafilter ℕ, (∀ point, trace ≠ pure point) → data ∈ trace → ∃ point ∈ limits, relation trace point := by
  intro trace free member
  by_contra miss
  obtain ⟨basic, ⟨block, rfl⟩, contains, outside⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp
    ((compact_projection_closed relation closed compact).isOpen_compl.mem_nhds miss)
  have both : data ∩ block ∈ trace := inter_mem member contains
  have infiniteBlock : (data ∩ block).Infinite := by
    intro finite
    obtain ⟨point, _, eq⟩ := Ultrafilter.eq_pure_of_finite_mem finite both
    exact free point eq
  obtain ⟨test, valid, inBlock⟩ := dense _ infiniteBlock
  exact outside (Filter.mem_of_superset inBlock inter_subset_right) (tested test valid (Filter.mem_of_superset inBlock inter_subset_left))

theorem main : H1 → H2 → type_of% @OMA.S_mo_512896.main := by
  intro density model
  let probe := fun trace : Ultrafilter ℕ => (∀ point : ℕ, trace ≠ pure point) ∧
    ∀ others : Set (Ultrafilter ℕ), others.Countable → (∀ other ∈ others, ∀ point : ℕ, other ≠ pure point) →
      trace ∉ others → trace ∉ closure others
  have dense : ∀ data : Set ℕ, data.Infinite → ∃ trace : Ultrafilter ℕ, probe trace ∧ data ∈ trace := by
    intro data infiniteData
    obtain ⟨trace, member, free, avoid⟩ := density data infiniteData
    exact ⟨trace, ⟨free, avoid⟩, member⟩
  obtain ⟨Limits, rest, scheme⟩ := model
  let : TopologicalSpace Limits := rest
  obtain ⟨relation, levels, closed, binaryRest, binaryTest, levelData, bad, freeBad, miss⟩ := scheme
  obtain ⟨joined, opens⟩ := gluing_topology relation
  refine ⟨ℕ ⊕ Limits, joined, ?_⟩
  let : TopologicalSpace (ℕ ⊕ Limits) := joined
  constructor
  · intro left right compactLeft compactRight
    obtain ⟨restLeft, coverLeft⟩ := (compact_iff relation opens closed left).mp compactLeft
    obtain ⟨restRight, coverRight⟩ := (compact_iff relation opens closed right).mp compactRight
    have compactBoth := binaryRest _ _ restLeft restRight
    apply (compact_iff relation opens closed (left ∩ right)).mpr
    refine ⟨compactBoth, dense_testing relation closed probe dense compactBoth ?_⟩
    apply binaryTest (Sum.inl ⁻¹' (left ∩ right)) _ _ restLeft restRight
    · intro trace valid member
      exact coverLeft trace valid.1 (Filter.mem_of_superset member (preimage_mono inter_subset_left))
    · intro trace valid member
      exact coverRight trace valid.1 (Filter.mem_of_superset member (preimage_mono inter_subset_right))
  · let tower : ℕ → Set (ℕ ⊕ Limits) := fun index => Sum.elim (univ : Set ℕ) (levels index)
    refine ⟨tower, fun index => (compact_iff relation opens closed _).mpr
      ⟨(levelData index).1, dense_testing relation closed probe dense (levelData index).1 (levelData index).2⟩, ?_⟩
    intro compact
    have coverage := ((compact_iff relation opens closed _).mp compact).2
    have left : Sum.inl ⁻¹' (⋂ index, tower index) = (univ : Set ℕ) := by
      rw [preimage_iInter]; change (⋂ _ : ℕ, (univ : Set ℕ)) = univ; simp
    have right : Sum.inr ⁻¹' (⋂ index, tower index) = ⋂ index, levels index := by rw [preimage_iInter]; rfl
    rw [left, right] at coverage
    obtain ⟨point, inside, hits⟩ := coverage bad freeBad Filter.univ_mem
    exact miss point inside hits

end OMA.R_mo_512896_R1
