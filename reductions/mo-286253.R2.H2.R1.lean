import OMAReductions.R_mo_286253_R2

-- Reduction mo-286253.R2.H2.R1 of step mo-286253.R2.H2
-- Credit: @qixingyiguan

/-!
Localize the obstruction to the initial-segment argument of @shalunov.
Call A exceptional if deleting a subunion of the cover from A can
leave a non-Borel set. Only the union of the exceptional members needs
a partition, and even there the cells can be countably covered.
In particular at most aleph-one exceptions suffice, regardless of the
size of the rest of the cover. The exceptional union need not be Borel.
-/

namespace OMA.R_mo_286253_R2_H2_R1
open Cardinal Set
open scoped Cardinal

/-- More than aleph-one exceptional sets, but fewer than the whole cover. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsSingular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    let E := {A ∈ C | ¬ ∀ S : Set (Set X), S ⊆ C → MeasurableSet (A \ ⋃₀ S)}
    ℵ₁ < #E → #E < #C →
    ∃ D : Set (Set X), #D ≤ #C ∧
      (∀ B ∈ D, MeasurableSet B ∧ ∃ f : ℕ → C, B ⊆ ⋃ n, (f n : Set X)) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = ⋃₀ E

/-- The exceptional family itself has the full singular cardinality. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsSingular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    let E := {A ∈ C | ¬ ∀ S : Set (Set X), S ⊆ C → MeasurableSet (A \ ⋃₀ S)}
    #E = #C →
    ∃ D : Set (Set X), #D ≤ #C ∧
      (∀ B ∈ D, MeasurableSet B ∧ ∃ f : ℕ → C, B ⊆ ⋃ n, (f n : Set X)) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = ⋃₀ E

/-- Outside a reserved set T, keep the first occurrence of each point.
Only measurability of the remainders is needed. -/
theorem firstOutside {X O : Type} [MeasurableSpace X] [LinearOrder O] [WellFoundedLT O]
    {C S : Set (Set X)} (sub : S ⊆ C) (T : Set X) (e : S ↪ O)
    (hm : ∀ a : S, MeasurableSet (a.val \ (T ∪ ⋃ b ∈ e ⁻¹' Iio (e a), (b : Set X)))) :
    ∃ D : Set (Set X), #D ≤ #C ∧
      (∀ B ∈ D, MeasurableSet B ∧ ∃ f : ℕ → C, B ⊆ ⋃ n, (f n : Set X)) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = (⋃₀ S) \ T := by
  let piece (a : S) := a.val \ (T ∪ ⋃ b ∈ e ⁻¹' Iio (e a), (b : Set X))
  have forbid {x : X} {a b : S} (ha : x ∈ piece a) (hb : x ∈ piece b)
      (lt : e b < e a) : False :=
    ha.2 (Or.inr (mem_iUnion₂.mpr ⟨b, lt, hb.1⟩))
  refine ⟨range piece, Cardinal.mk_range_le.trans (Cardinal.mk_le_mk_of_subset sub), ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨hm a, fun _ => ⟨a.val, sub a.property⟩, ?_⟩
    exact Set.Subset.trans (show piece a ⊆ a.val from Set.sdiff_subset)
      (Set.subset_iUnion (fun _ : ℕ => a.val) 0)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x ha hb
    rcases lt_trichotomy (e a) (e b) with lt | eq | gt
    · exact forbid hb ha lt
    · exact hne (congrArg piece (e.injective eq))
    · exact forbid ha hb gt
  · ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := mem_sUnion.mp hx
      change x ∈ piece a at ha
      exact ⟨mem_sUnion.mpr ⟨a.val, a.property, ha.1⟩, fun h => ha.2 (Or.inl h)⟩
    · rintro ⟨hx, ht⟩
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      let U := e '' {a : S | x ∈ a.val}
      have ne : U.Nonempty := ⟨e ⟨A,hA⟩, ⟨A,hA⟩, hxA, rfl⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, hmin⟩ := (wellFounded_lt (α := O)).has_min U ne
      refine mem_sUnion.mpr ⟨piece a, mem_range_self _, ha, ?_⟩
      rintro (h | h)
      · exact ht h
      · obtain ⟨b, hba, hb⟩ := mem_iUnion₂.mp h
        exact hmin (e b) ⟨b, hb, rfl⟩ hba

theorem main : H1 → H2 → OMA.R_mo_286253_R2.H2 := by
  classical
  intro few many X _ _ _ _ hx C lo hi sing borel cover
  let E := {A ∈ C | ¬ ∀ S : Set (Set X), S ⊆ C → MeasurableSet (A \ ⋃₀ S)}
  have sub : E ⊆ C := fun _ h => h.1
  have core : ∃ D : Set (Set X), #D ≤ #C ∧
      (∀ B ∈ D, MeasurableSet B ∧ ∃ f : ℕ → C, B ⊆ ⋃ n, (f n : Set X)) ∧
      D.PairwiseDisjoint id ∧ ⋃₀ D = ⋃₀ E := by
    rcases le_or_gt #E ℵ₁ with small | big
    · let W := (ℵ₁ : Cardinal.{0}).ord.ToType
      have card : #W = ℵ₁ := Cardinal.mk_ord_toType _
      obtain ⟨e : E ↪ W⟩ := (Cardinal.le_def _ _).mp (small.trans card.ge)
      have init (j : W) : (Iio j).Countable := by
        apply Cardinal.le_aleph0_iff_set_countable.mp
        apply Cardinal.lt_aleph_one_iff.mp
        simpa [W] using (Cardinal.mk_Iio_lt j (by simp [W]))
      have m (a : E) : MeasurableSet (a.val \ ((∅ : Set X) ∪ ⋃ b ∈ e ⁻¹' Iio (e a), (b : Set X))) :=
        (borel _ (sub a.property)).diff (MeasurableSet.empty.union
          (MeasurableSet.biUnion ((init (e a)).preimage e.injective)
            fun b _ => borel _ (sub b.property)))
      simpa using firstOutside sub ∅ e m
    · rcases (Cardinal.mk_le_mk_of_subset sub).lt_or_eq with lt | eq
      · exact few X hx C lo hi sing borel cover big lt
      · exact many X hx C lo hi sing borel cover eq
  obtain ⟨D, hd, md, dd, ud⟩ := core
  let S := C \ E
  have subS : S ⊆ C := Set.sdiff_subset
  let V := (#S).ord.ToType
  have cardV : #V = #S := Cardinal.mk_ord_toType _
  obtain ⟨e : S ↪ V⟩ := (Cardinal.le_def _ _).mp cardV.ge
  have m (a : S) : MeasurableSet (a.val \ ((⋃₀ E) ∪ ⋃ b ∈ e ⁻¹' Iio (e a), (b : Set X))) := by
    have good : ∀ F : Set (Set X), F ⊆ C → MeasurableSet (a.val \ ⋃₀ F) :=
      Classical.byContradiction fun h => a.property.2 ⟨a.property.1, h⟩
    let P := (fun b : S => b.val) '' (e ⁻¹' Iio (e a))
    have hp : E ∪ P ⊆ C := by
      rintro _ (h | ⟨b, _, rfl⟩)
      · exact sub h
      · exact subS b.property
    simpa only [sUnion_union, P, sUnion_image] using good _ hp
  obtain ⟨F, hf, mf, df, uf⟩ := firstOutside subS (⋃₀ E) e m
  have inf := (Cardinal.aleph0_lt_aleph_one.trans lo).le
  have size : #(D ∪ F : Set (Set X)) ≤ #C :=
    (Cardinal.mk_union_le D F).trans ((add_le_add hd hf).trans_eq (Cardinal.add_eq_self inf))
  apply OMA.R_mo_286253_R2.refineCountableUnions (D := D ∪ F) inf size borel
  · rintro B (h | h)
    · exact md B h
    · exact mf B h
  · apply dd.union df
    intro A ha B hb _
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have he : x ∈ ⋃₀ E := ud ▸ mem_sUnion.mpr ⟨A, ha, hxa⟩
    have hout : x ∈ (⋃₀ S) \ ⋃₀ E := uf ▸ mem_sUnion.mpr ⟨B, hb, hxb⟩
    exact hout.2 he
  · rw [sUnion_union, ud, uf]
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ ⋃₀ E
    · exact Or.inl h
    · have hc : x ∈ ⋃₀ C := cover.symm ▸ Set.mem_univ x
      obtain ⟨A, ha, hxa⟩ := mem_sUnion.mp hc
      exact Or.inr ⟨mem_sUnion.mpr ⟨A, ⟨ha, fun he => h (mem_sUnion.mpr ⟨A, he, hxa⟩)⟩, hxa⟩, h⟩

end OMA.R_mo_286253_R2_H2_R1
