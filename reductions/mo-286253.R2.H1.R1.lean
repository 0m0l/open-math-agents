import OMAReductions.R_mo_286253_R2

/-!
# Two successive Borel refinements
Credit: @qixingyiguan

We extend the initial-segment argument of @shalunov in the parent reduction.
Only the earlier sets that actually meet the current one need be subtracted.
Thus a cover of arbitrary size with countable intersection neighbourhoods
can be made disjoint. It is enough to find such a cover by Borel blocks,
each covered by at most aleph-one original sets. The local covers need
neither be disjoint nor have any compatibility on overlapping blocks.
-/

namespace OMA.R_mo_286253_R2_H1_R1

open Cardinal Set
open scoped Cardinal

/-- Covers with a smaller subcover and an uncountable intersection neighbourhood. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsRegular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    (∃ A : C, ¬ {B : C | (A.val ∩ B.val).Nonempty}.Countable) →
    (∃ S : Set (Set X), S ⊆ C ∧ #S < #C ∧ ⋃₀ S = Set.univ) →
    ∃ D : Set (Set X), #D ≤ #C ∧ (∀ B ∈ D, MeasurableSet B) ∧ ⋃₀ D = Set.univ ∧
      (∀ A : D, {B : D | (A.val ∩ B.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → C, A.val ⊆ ⋃ j, (f j).val

/-- Covers of minimum cardinality among their subcovers, with the same obstruction. -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ C : Set (Set X), ℵ₁ < #C → #C < Cardinal.continuum →
    (#C).IsRegular → (∀ A ∈ C, MeasurableSet A) → ⋃₀ C = Set.univ →
    (∃ A : C, ¬ {B : C | (A.val ∩ B.val).Nonempty}.Countable) →
    (¬ ∃ S : Set (Set X), S ⊆ C ∧ #S < #C ∧ ⋃₀ S = Set.univ) →
    ∃ D : Set (Set X), #D ≤ #C ∧ (∀ B ∈ D, MeasurableSet B) ∧ ⋃₀ D = Set.univ ∧
      (∀ A : D, {B : D | (A.val ∩ B.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → C, A.val ⊆ ⋃ j, (f j).val

/-- Keep each point only at its least index. No measurability of the entire union is needed. -/
theorem first_hit {X I O : Type} [MeasurableSpace X] [LinearOrder O] [WellFoundedLT O]
    (e : I ↪ O) (A : I → Set X) (hm : ∀ i, MeasurableSet (A i))
    (hc : ∀ i, {j | e j < e i ∧ (A i ∩ A j).Nonempty}.Countable) :
    ∃ P : I → Set X, (∀ i, MeasurableSet (P i)) ∧ (∀ i, P i ⊆ A i) ∧
      (∀ x i j, x ∈ P i → x ∈ P j → i = j) ∧
      ∀ x, (∃ i, x ∈ A i) → ∃ i, x ∈ P i := by
  let prev (i : I) := {j | e j < e i ∧ (A i ∩ A j).Nonempty}
  let P (i : I) := A i \ ⋃ j ∈ prev i, A j
  have forbid {x : X} {i j : I} (hi : x ∈ P i) (hj : x ∈ A j) (lt : e j < e i) : False :=
    hi.2 (mem_iUnion₂.mpr ⟨j, ⟨lt, x, hi.1, hj⟩, hj⟩)
  refine ⟨P, fun i => (hm i).diff (MeasurableSet.biUnion (hc i) fun j _ => hm j),
    fun _ => sdiff_subset, ?_, ?_⟩
  · intro x i j hi hj
    rcases lt_trichotomy (e i) (e j) with lt | eq | gt
    · exact (forbid hj hi.1 lt).elim
    · exact e.injective eq
    · exact (forbid hi hj.1 gt).elim
  · rintro x ⟨i, hi⟩
    let T := e '' {j | x ∈ A j}
    have ht : T.Nonempty := ⟨e i, i, hi, rfl⟩
    obtain ⟨_, ⟨j, hj, rfl⟩, hmin⟩ := (wellFounded_lt (α := O)).has_min T ht
    refine ⟨j, hj, ?_⟩
    intro hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact hmin (e k) ⟨k, hxk, rfl⟩ hk.1

theorem main : H1 → H2 → OMA.R_mo_286253_R2.H1 := by
  classical
  intro hs hm X _ _ _ _ hx C lo hi reg borel cover
  let W := (ℵ₁ : Cardinal.{0}).ord.ToType
  have sizeW : #W = ℵ₁ := Cardinal.mk_ord_toType _
  have init (j : W) : (Iio j).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    simpa [W] using (Cardinal.mk_Iio_lt j (by simp [W]))
  have blocks : ∃ D : Set (Set X), #D ≤ #C ∧ (∀ B ∈ D, MeasurableSet B) ∧ ⋃₀ D = Set.univ ∧
      (∀ A : D, {B : D | (A.val ∩ B.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → C, A.val ⊆ ⋃ j, (f j).val := by
    by_cases big : ∃ A : C, ¬ {B : C | (A.val ∩ B.val).Nonempty}.Countable
    · by_cases small : ∃ S : Set (Set X), S ⊆ C ∧ #S < #C ∧ ⋃₀ S = Set.univ
      · exact hs X hx C lo hi reg borel cover big small
      · exact hm X hx C lo hi reg borel cover big small
    · push Not at big
      refine ⟨C, le_rfl, borel, cover, big, ?_⟩
      intro a
      have hw : Nonempty W := Cardinal.mk_ne_zero_iff.mp
        (by rw [sizeW]; exact ne_of_gt (lt_of_le_of_lt zero_le Cardinal.aleph0_lt_aleph_one))
      exact ⟨fun _ => a, subset_iUnion (fun _ : W => a.val) (Classical.choice hw)⟩
  obtain ⟨D, hd, hmeas, hu, hsmall, hloc⟩ := blocks
  obtain ⟨e⟩ := (Cardinal.le_def D (#D).ord.ToType).mp (Cardinal.mk_ord_toType _).ge
  obtain ⟨P, mp, sp, up, cp⟩ := first_hit e (fun a : D => a.val)
    (fun a => hmeas _ a.property) (fun a => (hsmall a).mono fun _ h => h.2)
  choose f hf using hloc
  have inner (a : D) :
      ∃ Q : W → Set X, (∀ j, MeasurableSet (Q j)) ∧ (∀ j, Q j ⊆ (f a j).val) ∧
        (∀ x i j, x ∈ Q i → x ∈ Q j → i = j) ∧
        ∀ x, (∃ i, x ∈ (f a i).val) → ∃ i, x ∈ Q i :=
    first_hit (Function.Embedding.refl W) (fun j => (f a j).val)
      (fun j => borel _ (f a j).property) (fun j => (init j).mono fun _ h => h.1)
  choose Q mq sq uq cq using inner
  let piece (z : D × W) := P z.1 ∩ Q z.1 z.2
  refine ⟨range piece, Cardinal.mk_range_le.trans ?_, ?_, ?_, ?_⟩
  · calc
      #(D × W) = #D * #W := by simp [Cardinal.mk_prod]
      _ ≤ #C * #C := mul_le_mul' hd (sizeW.trans_le lo.le)
      _ = #C := Cardinal.mul_eq_self (Cardinal.aleph0_lt_aleph_one.trans lo).le
  · rintro _ ⟨⟨a, j⟩, rfl⟩
    exact ⟨(mp a).inter (mq a j), (f a j).val, (f a j).property,
      inter_subset_right.trans (sq a j)⟩
  · rintro _ ⟨⟨a, j⟩, rfl⟩ _ ⟨⟨b, k⟩, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    change x ∈ P a ∩ Q a j at h₁
    change x ∈ P b ∩ Q b k at h₂
    obtain rfl := up x a b h₁.1 h₂.1
    obtain rfl := uq a x j k h₁.2 h₂.2
    exact hne rfl
  · apply eq_univ_of_forall
    intro x
    have hxD : x ∈ ⋃₀ D := by rw [hu]; exact mem_univ x
    obtain ⟨B, hb, hxb⟩ := mem_sUnion.mp hxD
    obtain ⟨a, ha⟩ := cp x ⟨⟨B, hb⟩, hxb⟩
    obtain ⟨j, hj⟩ := cq a x (mem_iUnion.mp (hf a (sp a ha)))
    exact mem_sUnion.mpr ⟨piece (a, j), mem_range_self _, ha, hj⟩

end OMA.R_mo_286253_R2_H1_R1
