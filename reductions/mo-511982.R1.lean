import OMAStatements.S_mo_511982

/-! Compact reconstruction and the mixed compact/noncompact obstruction.
The compact case and the two-point compactification argument follow the
method of Pitz and Suabedissen, arXiv:1311.7625, Section 5.
-/

namespace CompactCards
open Set Filter Topology
open scoped Topology

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The point-deleted subspace. -/
private abbrev Puncture (x : X) := ↥({x}ᶜ : Set X)

/-- The cards are matched by an equivalence of the ground sets. -/
private def CardsMatch (φ : X ≃ Y) : Prop :=
  ∀ x : X, Nonempty (Puncture x ≃ₜ Puncture (φ x))

private theorem puncture_open [T1Space X] (x : X) : IsOpen ({x}ᶜ : Set X) :=
  isOpen_compl_singleton

/-- In the compact Hausdorff case the missing point is the point at infinity. -/
private noncomputable def compactPuncture [CompactSpace X] [T2Space X] (x : X) :
    OnePoint (Puncture x) ≃ₜ X :=
  OnePoint.equivOfIsEmbeddingOfRangeEq x Subtype.val IsEmbedding.subtypeVal Subtype.range_coe

/-- Any one common card reconstructs a pair of compact Hausdorff spaces. -/
private noncomputable def compactExtension [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {x : X} {y : Y} (e : Puncture x ≃ₜ Puncture y) : X ≃ₜ Y :=
  (compactPuncture x).symm.trans (e.onePointCongr.trans (compactPuncture y))

@[simp]
theorem compactExtension_at [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {x : X} {y : Y} (e : Puncture x ≃ₜ Puncture y) : compactExtension e x = y := by
  have hx : (compactPuncture x).symm x = OnePoint.infty := by
    apply (compactPuncture x).injective
    simp [compactPuncture]
  change compactPuncture y (e.onePointCongr ((compactPuncture x).symm x)) = y
  rw [hx]
  change compactPuncture y OnePoint.infty = y
  simp [compactPuncture]

/-- A Hausdorff space with matching cards inherits local compactness from its partner. -/
theorem locallyCompact_of_cards_match [T1Space X] [T1Space Y] [LocallyCompactSpace X]
    [Nontrivial Y] {φ : X ≃ Y} (h : CardsMatch φ) : LocallyCompactSpace Y := by
  constructor
  intro y W hW
  obtain ⟨z, hz⟩ := exists_ne y
  let b : Puncture z := ⟨y, by simpa using Ne.symm hz⟩
  have hcard : Nonempty (Puncture (φ.symm z) ≃ₜ Puncture z) := by
    have he := h (φ.symm z)
    rw [φ.apply_symm_apply] at he
    exact he
  obtain ⟨e⟩ := hcard
  let : LocallyCompactSpace (Puncture (φ.symm z)) :=
    (puncture_open (φ.symm z)).locallyCompactSpace
  let : LocallyCompactSpace (Puncture z) := e.locallyCompactSpace_iff.mp inferInstance
  let f : Puncture z → Y := Subtype.val
  have hf : IsOpenEmbedding f := (puncture_open z).isOpenEmbedding_subtypeVal
  have hb : f ⁻¹' W ∈ 𝓝 b := hf.continuous.continuousAt hW
  obtain ⟨K, hKn, hKsub, hKc⟩ := LocallyCompactSpace.local_compact_nhds b (f ⁻¹' W) hb
  exact ⟨f '' K, hf.isOpenMap.image_mem_nhds hKn, Set.image_subset_iff.mpr hKsub,
    hKc.image hf.continuous⟩

private theorem dense_puncture [T2Space X] [ConnectedSpace X] [Nontrivial X] (x : X) :
    Dense ({x}ᶜ : Set X) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro hopen
  have h : ({x} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ ⟨x, by simp⟩
  obtain ⟨z, hz⟩ := exists_ne x
  exact hz (by have := h.symm ▸ (mem_univ z); simpa using this)

/-- A compactification by exactly two points, with a dense embedding of the space. -/
private def HasTwoPointCompactification (A : Type u) [TopologicalSpace A] : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
    (a b : Z) (f : A → Z), a ≠ b ∧ IsEmbedding f ∧ DenseRange f ∧
      range f = ({a, b}ᶜ : Set Z)

/-- If a locally compact connected noncompact partner has the same card, that card
has a two-point compactification. -/
theorem two_point_of_card {A W : Type u} [TopologicalSpace A] [TopologicalSpace W]
    [T2Space W] [LocallyCompactSpace W] [ConnectedSpace W] [Nontrivial W]
    [NoncompactSpace W] (y : W) (e : A ≃ₜ Puncture y) :
    HasTwoPointCompactification A := by
  let g : Puncture y → W := Subtype.val
  let j : W → OnePoint W := (↑)
  let f := j ∘ g ∘ e
  have hf : IsEmbedding f :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have hg : DenseRange g := denseRange_subtype_val.mpr (dense_puncture y)
  have he : DenseRange (g ∘ e) := hg.comp e.surjective.denseRange continuous_subtype_val
  have hd : DenseRange f := OnePoint.denseRange_coe.comp he OnePoint.continuous_coe
  refine ⟨OnePoint W, inferInstance, inferInstance, inferInstance,
    ↑y, OnePoint.infty, f, OnePoint.coe_ne_infty y, hf, hd, ?_⟩
  ext w
  induction w using OnePoint.rec with
  | infty => simp [f, j, g]
  | coe z =>
    constructor
    · rintro ⟨a, ha⟩
      have heq : (e a).val = z := OnePoint.coe_injective ha
      have hh : (e a).val ≠ y := fun h => (e a).property (Set.mem_singleton_iff.mpr h)
      have hz : z ≠ y := heq ▸ hh
      simp [hz]
    · intro hz
      have hp : z ≠ y := by simpa using hz
      refine ⟨e.symm ⟨z, by simpa using hp⟩, ?_⟩
      simp [f, g, j]

/-- Matching the cards is symmetric in the two spaces. -/
theorem cards_symm {φ : X ≃ Y} (h : CardsMatch φ) : CardsMatch φ.symm := by
  intro y
  obtain ⟨e⟩ := h (φ.symm y)
  rw [φ.apply_symm_apply] at e
  exact ⟨e.symm⟩

/-- In a mixed compact/noncompact reconstruction, the noncompact space is locally compact,
and every puncture of the compact space admits a two-point compactification. -/
theorem mixed_cards {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [T2Space B] [CompactSpace A] [NoncompactSpace B] [ConnectedSpace B] {φ : A ≃ B}
    (h : CardsMatch φ) : LocallyCompactSpace B ∧ ∀ x : A, HasTwoPointCompactification (Puncture x) := by
  rcases subsingleton_or_nontrivial B with hs | hn
  · let : Subsingleton B := hs
    exact ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace B)) inferInstance).elim
  · let : Nontrivial B := hn
    let loc : LocallyCompactSpace B := locallyCompact_of_cards_match h
    refine ⟨loc, fun x => ?_⟩
    obtain ⟨e⟩ := h x
    exact two_point_of_card (φ x) e

end CompactCards

namespace OMA.R_mo_511982_R1

open CompactCards Set Topology

/-- In the compact/noncompact case every card of the compact space must allow
a two-point compactification and the noncompact partner must be locally compact. -/
def H1 : Prop :=
  ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace A] [ConnectedSpace B] [T2Space A] [T2Space B]
    [CompactSpace A] [NoncompactSpace B] [LocallyCompactSpace B] (φ : A ≃ B),
    (∀ x : A, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (a b : Z) (f : ↥({x}ᶜ : Set A) → Z), a ≠ b ∧ IsEmbedding f ∧ DenseRange f ∧
        range f = ({a,b}ᶜ : Set Z)) →
    ¬ (∀ x : A, Nonempty (({x}ᶜ : Set A) ≃ₜ ({φ x}ᶜ : Set B)))

/-- Reconstruct the spaces when both candidates are noncompact. -/
def H2 : Prop :=
  ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace A] [ConnectedSpace B] [T2Space A] [T2Space B]
    [NoncompactSpace A] [NoncompactSpace B] (φ : A ≃ B),
    (∀ x : A, Nonempty (({x}ᶜ : Set A) ≃ₜ ({φ x}ᶜ : Set B))) →
    Nonempty (A ≃ₜ B)

theorem main : H1 → H2 → type_of% @OMA.S_mo_511982.main := by
  intro h1 h2 A B _ _ _ _ _ _ φ h
  by_cases ha : CompactSpace A
  · let : CompactSpace A := ha
    by_cases hb : CompactSpace B
    · let : CompactSpace B := hb
      obtain ⟨x⟩ := (inferInstance : Nonempty A)
      obtain ⟨e⟩ := h x
      exact ⟨compactExtension e⟩
    · let : NoncompactSpace B := not_compactSpace_iff.mp hb
      obtain ⟨loc, cards⟩ := mixed_cards (φ := φ) h
      let : LocallyCompactSpace B := loc
      exact (h1 A B φ cards h).elim
  · let : NoncompactSpace A := not_compactSpace_iff.mp ha
    by_cases hb : CompactSpace B
    · let : CompactSpace B := hb
      have hswap := cards_symm (φ := φ) h
      obtain ⟨loc, cards⟩ := mixed_cards hswap
      let : LocallyCompactSpace A := loc
      exact (h1 B A φ.symm cards hswap).elim
    · let : NoncompactSpace B := not_compactSpace_iff.mp hb
      exact h2 A B φ h

end OMA.R_mo_511982_R1
