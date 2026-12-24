import OMAReductions.R_mo_286253_R2_H1_R1

/-!
# Minimum subcovers and one-sided intersection bounds
Credit: @qixingyiguan

Choose a subcover S of least cardinality. A well-order with countably
many intersecting predecessors at every member already suffices.
This handles all small minima and permits arbitrarily many later neighbours.
For the remaining minima only the successor of their own cardinality is
used as a budget. Even the new blocks only need one-sided bounds.
-/

namespace OMA.R_mo_286253_R2_H1_R1_H1_R1

open Cardinal Set
open scoped Cardinal

def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ S : Set (Set X),
    ℵ₁ < #S → Order.succ (#S) < Cardinal.continuum → (#S).IsRegular →
    (∀ B ∈ S, MeasurableSet B) → ⋃₀ S = Set.univ →
    (∀ T : Set (Set X), T ⊆ S → ⋃₀ T = Set.univ → #S ≤ #T) →
    (¬ ∃ (o : Ordinal.{0}) (e : S ↪ o.ToType),
      ∀ i : S, {j : S | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable) →
    ∃ D : Set (Set X), #D ≤ Order.succ (#S) ∧ (∀ B ∈ D, MeasurableSet B) ∧
      ⋃₀ D = Set.univ ∧ (∃ (o : Ordinal.{0}) (e : D ↪ o.ToType),
      ∀ i : D, {j : D | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → S, A.val ⊆ ⋃ j, (f j).val

def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X], Uncountable X → ∀ S : Set (Set X),
    ℵ₁ < #S → Order.succ (#S) < Cardinal.continuum → (#S).IsSingular →
    (∀ B ∈ S, MeasurableSet B) → ⋃₀ S = Set.univ →
    (∀ T : Set (Set X), T ⊆ S → ⋃₀ T = Set.univ → #S ≤ #T) →
    (¬ ∃ (o : Ordinal.{0}) (e : S ↪ o.ToType),
      ∀ i : S, {j : S | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable) →
    ∃ D : Set (Set X), #D ≤ Order.succ (#S) ∧ (∀ B ∈ D, MeasurableSet B) ∧
      ⋃₀ D = Set.univ ∧ (∃ (o : Ordinal.{0}) (e : D ↪ o.ToType),
      ∀ i : D, {j : D | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → S, A.val ⊆ ⋃ j, (f j).val

theorem main : H1 → H2 → OMA.R_mo_286253_R2_H1_R1.H1 := by
  classical
  intro regular singular X _ _ _ _ hx C _ hi _ borel _ _ small
  obtain ⟨U, uC, uSize, uCover⟩ := small
  let K : Set Cardinal.{0} :=
    {k | ∃ S : Set (Set X), #S = k ∧ S ⊆ C ∧ ⋃₀ S = Set.univ}
  have uK : #U ∈ K := ⟨U, rfl, uC, uCover⟩
  obtain ⟨S, size, sub, cover⟩ := csInf_mem (s := K) ⟨#U, uK⟩
  have minimal (T : Set (Set X)) (ts : T ⊆ S) (tc : ⋃₀ T = Set.univ) : #S ≤ #T :=
    size.trans_le (csInf_le' (s := K) ⟨T, rfl, ts.trans sub, tc⟩)
  have cap : Order.succ (#S) ≤ #C :=
    Order.succ_le_of_lt ((size.trans_le (csInf_le' uK)).trans_lt uSize)
  have meas : ∀ B ∈ S, MeasurableSet B := fun B hb => borel B (sub hb)
  let W := (ℵ₁ : Cardinal.{0}).ord.ToType
  have wsize : #W = ℵ₁ := Cardinal.mk_ord_toType _
  have blocks : ∃ D : Set (Set X), #D ≤ Order.succ (#S) ∧ (∀ B ∈ D, MeasurableSet B) ∧
      ⋃₀ D = Set.univ ∧ (∃ (o : Ordinal.{0}) (e : D ↪ o.ToType),
      ∀ i : D, {j : D | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable) ∧
      ∀ A : D, ∃ f : (ℵ₁ : Cardinal.{0}).ord.ToType → S, A.val ⊆ ⋃ j, (f j).val := by
    by_cases good : ∃ (o : Ordinal.{0}) (e : S ↪ o.ToType),
        ∀ i : S, {j : S | e j < e i ∧ (i.val ∩ j.val).Nonempty}.Countable
    · refine ⟨S, Order.le_succ _, meas, cover, good, ?_⟩
      intro A
      have hw : Nonempty W := Cardinal.mk_ne_zero_iff.mp
        (by rw [wsize]; exact ne_of_gt (lt_of_le_of_lt zero_le Cardinal.aleph0_lt_aleph_one))
      exact ⟨fun _ => A, subset_iUnion (fun _ : W => A.val) (Classical.choice hw)⟩
    have large : ℵ₁ < #S := by
      by_contra! h
      obtain ⟨e : S ↪ W⟩ := (Cardinal.le_def _ _).mp (h.trans wsize.ge)
      apply good
      refine ⟨(ℵ₁ : Cardinal.{0}).ord, e, ?_⟩
      intro i
      have init : (Iio (e i)).Countable := by
        apply Cardinal.le_aleph0_iff_set_countable.mp
        apply Cardinal.lt_aleph_one_iff.mp
        simpa [W] using (Cardinal.mk_Iio_lt (e i) (by simp [W]))
      exact (init.preimage e.injective).mono fun _ h => h.1
    by_cases hr : (#S).IsRegular
    · exact regular X hx S large (cap.trans_lt hi) hr meas cover minimal good
    · exact singular X hx S large (cap.trans_lt hi)
        (Cardinal.IsSingular.of_not_isRegular
          (Cardinal.aleph0_lt_aleph_one.trans large).le hr) meas cover minimal good
  obtain ⟨D, hd, md, ud, ⟨o, e, prior⟩, loc⟩ := blocks
  obtain ⟨P, mp, sp, unique, covers⟩ :=
    OMA.R_mo_286253_R2_H1_R1.first_hit e (fun i : D => i.val)
      (fun i => md _ i.property) prior
  refine ⟨range P, Cardinal.mk_range_le.trans (hd.trans cap), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact mp i
  · apply eq_univ_of_forall
    intro x
    have h : x ∈ ⋃₀ D := by rw [ud]; exact mem_univ x
    obtain ⟨B, hb, xb⟩ := mem_sUnion.mp h
    obtain ⟨i, xi⟩ := covers x ⟨⟨B, hb⟩, xb⟩
    exact mem_sUnion.mpr ⟨P i, mem_range_self _, xi⟩
  · intro A
    apply (countable_singleton A).mono
    rintro B ⟨x, xa, xb⟩
    obtain ⟨i, hi⟩ := A.property
    obtain ⟨j, hj⟩ := B.property
    rw [← hi] at xa
    rw [← hj] at xb
    obtain rfl := unique x i j xa xb
    exact mem_singleton_iff.mpr (Subtype.ext (hj.symm.trans hi))
  · intro A
    obtain ⟨i, hi⟩ := A.property
    obtain ⟨f, hf⟩ := loc i
    refine ⟨fun j => ⟨(f j).val, sub (f j).property⟩, ?_⟩
    rw [← hi]
    exact (sp i).trans hf

end OMA.R_mo_286253_R2_H1_R1_H1_R1
