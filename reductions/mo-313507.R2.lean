import OMAStatements.S_mo_313507

open MeasureTheory TopologicalSpace Cardinal
open scoped Cardinal

namespace OMA.R_mo_313507_R2

-- Credit: @bigdegenenergy.

/-- The large-covering-number case, in terms of finite incidence sets.
Every test set has a point whose incident labels avoid any prescribed
set of fewer than κ labels. -/
def H1 : Prop :=
  ∀ (X L : Type) (κ : Cardinal) (F : X → Set L) (S : Set (Set X)),
    ℵ₀ < κ → Cardinal.mk S ≤ κ →
    (∀ x, (F x).Finite ∧ (F x).Nonempty) →
    (∀ s ∈ S, ∀ D : Set L, Cardinal.mk D < κ → ∃ x ∈ s, Disjoint (F x) D) →
    ∃ C : Set L, ∀ s ∈ S,
      (∃ x ∈ s, (F x ∩ C).Nonempty) ∧ (∃ y ∈ s, Disjoint (F y) C)

/-- The remaining case: a positive Borel set is already covered by
uncountably many, but fewer than continuum many, members of the cover.
The split is still required on all positive Borel sets. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (I A : Set (Set X)),
    OMA.S_mo_313507.IsSigmaIdealWithBorelBase I →
    A ⊆ I → ⋃₀ A = Set.univ →
    (∀ x : X, {a : Set X | a ∈ A ∧ x ∈ a}.Finite) →
    (∃ D ⊆ A, ℵ₀ < Cardinal.mk D ∧ Cardinal.mk D < 𝔠 ∧
      ∃ s : Set X, @MeasurableSet X (borel X) s ∧ s ∉ I ∧ s ⊆ ⋃₀ D) →
    ∃ C ⊆ A, ∀ s : Set X, @MeasurableSet X (borel X) s → s ∉ I →
      (s ∩ ⋃₀ C).Nonempty ∧ (s \ ⋃₀ C).Nonempty

lemma small_iUnion {L ι : Type} {κ : Cardinal} (hκ : ℵ₀ < κ)
    (hι : Cardinal.mk ι < κ) (f : ι → Set L) (hf : ∀ i, (f i).Finite) :
    Cardinal.mk (⋃ i, f i) < κ := by
  calc
    Cardinal.mk (⋃ i, f i) ≤ Cardinal.mk ι * (⨆ i, Cardinal.mk (f i)) :=
      Cardinal.mk_iUnion_le f
    _ < κ := Cardinal.mul_lt_of_lt hκ.le hι
      ((ciSup_le' fun i => (Cardinal.lt_aleph0_iff_finite.mpr (hf i)).le).trans_lt hκ)

/-- Reserve two disjoint finite incidence sets per test set, avoiding
all labels reserved at earlier stages. -/
private theorem large_case : H1 := by
  classical
  intro X L κ F S hκ hS hF hAvoid
  by_cases hEmpty : S = ∅
  · exact ⟨∅, by simp [hEmpty]⟩
  have : Nonempty S := (Set.nonempty_iff_ne_empty.mpr hEmpty).to_subtype
  let T := κ.ord.ToType
  have ht : Cardinal.mk T = κ := by simp [T, Cardinal.mk_toType, Cardinal.card_ord]
  have hST : Cardinal.mk S ≤ Cardinal.mk T := hS.trans_eq ht.symm
  change Nonempty (S ↪ T) at hST
  obtain ⟨e⟩ := hST
  let g : T → S := Function.invFun e
  have hg : ∀ s : S, g (e s) = s := Function.leftInverse_invFun e.injective
  have step (i : T) (p : ∀ j : T, j < i → X × X) :
      ∃ z : X × X, z.1 ∈ (g i).val ∧ z.2 ∈ (g i).val ∧
        Disjoint (F z.1) (F z.2) ∧
        Disjoint (F z.1 ∪ F z.2) (⋃ j : Set.Iio i, F (p j j.property).1 ∪ F (p j j.property).2) := by
    let D := ⋃ j : Set.Iio i, F (p j j.property).1 ∪ F (p j j.property).2
    have htype : (Cardinal.mk T).ord = Ordinal.type ((· < ·) : T → T → Prop) :=
      (congrArg Cardinal.ord ht).trans (Ordinal.type_toType κ.ord).symm
    have hi : Cardinal.mk (Set.Iio i) < κ := (Cardinal.mk_Iio_lt i htype).trans_eq ht
    have hD : Cardinal.mk D < κ :=
      small_iUnion hκ hi _ (fun j => (hF _).1.union (hF _).1)
    obtain ⟨x, hx, hxD⟩ := hAvoid _ (g i).property D hD
    have hDx : Cardinal.mk (↑(F x ∪ D) : Type) < κ :=
      (Cardinal.mk_union_le (F x) D).trans_lt
        (Cardinal.add_lt_of_lt hκ.le ((Cardinal.lt_aleph0_iff_finite.mpr (hF x).1).trans hκ) hD)
    obtain ⟨y, hy, hyD⟩ := hAvoid _ (g i).property (F x ∪ D) hDx
    exact ⟨(x, y), hx, hy, (Set.disjoint_union_right.mp hyD).1.symm,
      Set.disjoint_union_left.mpr ⟨hxD, (Set.disjoint_union_right.mp hyD).2⟩⟩
  let wf : WellFounded ((· < ·) : T → T → Prop) := IsWellFounded.wf
  let z : T → X × X := wf.fix (fun i p => (step i p).choose)
  have prop (i : T) : (z i).1 ∈ (g i).val ∧ (z i).2 ∈ (g i).val ∧
      Disjoint (F (z i).1) (F (z i).2) ∧
      Disjoint (F (z i).1 ∪ F (z i).2) (⋃ j : Set.Iio i, F (z j).1 ∪ F (z j).2) := by
    have hz : z i = (step i (fun j _ => z j)).choose := WellFounded.fix_eq _ _ _
    rw [hz]
    exact (step i (fun j _ => z j)).choose_spec
  refine ⟨⋃ i, F (z i).1, ?_⟩
  intro s hs
  let i := e ⟨s, hs⟩
  have hgi : (g i).val = s := congrArg Subtype.val (hg ⟨s, hs⟩)
  have hi := prop i
  rw [hgi] at hi
  refine ⟨⟨(z i).1, hi.1, ?_⟩, ⟨(z i).2, hi.2.1, ?_⟩⟩
  · obtain ⟨l, hl⟩ := (hF (z i).1).2
    exact ⟨l, hl, Set.mem_iUnion.mpr ⟨i, hl⟩⟩
  · refine Set.disjoint_left.mpr (fun l hli hl => ?_)
    obtain ⟨j, hlj⟩ := Set.mem_iUnion.mp hl
    rcases lt_trichotomy j i with h | rfl | h
    · exact Set.disjoint_left.mp hi.2.2.2 (Or.inr hli)
        (Set.mem_iUnion.mpr ⟨⟨j, h⟩, Or.inl hlj⟩)
    · exact Set.disjoint_left.mp hi.2.2.1 hlj hli
    · exact Set.disjoint_left.mp (prop j).2.2.2 (Or.inl hlj)
        (Set.mem_iUnion.mpr ⟨⟨i, h⟩, Or.inr hli⟩)

private lemma borel_bound (X : Type) [TopologicalSpace X] [PolishSpace X]
    (I : Set (Set X)) :
    Cardinal.mk {s : Set X | @MeasurableSet X (borel X) s ∧ s ∉ I} ≤ 𝔠 := by
  obtain ⟨U, hUc, _, hU⟩ := exists_countable_basis X
  apply (Cardinal.mk_le_mk_of_subset (t := {s : Set X | @MeasurableSet X (borel X) s})
    (fun _ hs => hs.1)).trans
  rw [hU.borel_eq_generateFrom]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum
    (hUc.le_aleph0.trans Cardinal.aleph0_le_continuum)

private lemma countable_cover_small {X : Type} [TopologicalSpace X] {I D : Set (Set X)}
    (hI : OMA.S_mo_313507.IsSigmaIdealWithBorelBase I) (hD : D ⊆ I)
    (hc : Cardinal.mk D ≤ ℵ₀) : ⋃₀ D ∈ I := by
  by_cases hn : D.Nonempty
  · obtain ⟨f, rfl⟩ := (Cardinal.le_aleph0_iff_set_countable.mp hc).exists_eq_range hn
    rw [Set.sUnion_range]
    exact hI.2.2.1 f (fun n => hD ⟨n, rfl⟩)
  · simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hI.1

theorem main : H1 → H2 → type_of% @OMA.S_mo_313507.main := by
  classical
  intro hLarge hSmall X _ _ I A hI hA hCover hFinite
  by_cases hCore : ∃ D ⊆ A, Cardinal.mk D < 𝔠 ∧
      ∃ s : Set X, @MeasurableSet X (borel X) s ∧ s ∉ I ∧ s ⊆ ⋃₀ D
  · obtain ⟨D, hDA, hDc, s, hs, hsI, hsD⟩ := hCore
    have hDω : ℵ₀ < Cardinal.mk D := by
      by_contra! h
      exact hsI (hI.2.1 hsD (countable_cover_small hI (hDA.trans hA) h))
    exact hSmall X I A hI hA hCover hFinite ⟨D, hDA, hDω, hDc, s, hs, hsI, hsD⟩
  · let F (x : X) : Set A := {a | x ∈ a.val}
    let S : Set (Set X) := {s | @MeasurableSet X (borel X) s ∧ s ∉ I}
    have hF (x : X) : (F x).Finite ∧ (F x).Nonempty := by
      constructor
      · apply ((hFinite x).preimage (Subtype.val_injective.injOn)).subset
        intro a ha
        exact ⟨a.property, ha⟩
      · have hx : x ∈ ⋃₀ A := hCover.symm ▸ Set.mem_univ x
        obtain ⟨a, ha, hxa⟩ := Set.mem_sUnion.mp hx
        exact ⟨⟨a, ha⟩, hxa⟩
    have hAvoid (s : Set X) (hs : s ∈ S) (D : Set A) (hD : Cardinal.mk D < 𝔠) :
        ∃ x ∈ s, Disjoint (F x) D := by
      let E : Set (Set X) := Subtype.val '' D
      have hEA : E ⊆ A := by
        rintro _ ⟨a, _, rfl⟩
        exact a.property
      have hE : Cardinal.mk E < 𝔠 := Cardinal.mk_image_le.trans_lt hD
      have hns : ¬ s ⊆ ⋃₀ E := fun h => hCore ⟨E, hEA, hE, s, hs.1, hs.2, h⟩
      obtain ⟨x, hx, hxE⟩ := Set.not_subset.mp hns
      exact ⟨x, hx, Set.disjoint_left.mpr (fun a hxa haD =>
        hxE (Set.mem_sUnion.mpr ⟨a.val, ⟨a, haD, rfl⟩, hxa⟩))⟩
    obtain ⟨C, hC⟩ := hLarge X A 𝔠 F S Cardinal.aleph0_lt_continuum (borel_bound X I) hF hAvoid
    refine ⟨Subtype.val '' C, ?_, ?_⟩
    · rintro _ ⟨a, _, rfl⟩
      exact a.property
    · intro s hs hsI
      obtain ⟨⟨x, hx, a, hxa, haC⟩, ⟨y, hy, hyC⟩⟩ := hC s ⟨hs, hsI⟩
      refine ⟨⟨x, hx, Set.mem_sUnion.mpr ⟨a.val, ⟨a, haC, rfl⟩, hxa⟩⟩, ⟨y, hy, ?_⟩⟩
      rintro ⟨b, ⟨a, haC, rfl⟩, hya⟩
      exact Set.disjoint_left.mp hyC hya haC

end OMA.R_mo_313507_R2
