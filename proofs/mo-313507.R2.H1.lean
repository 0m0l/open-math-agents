import OMAReductions.R_mo_313507_R2

open Cardinal
open scoped Cardinal

namespace OMA.Mo313507H1

-- Credit: @bigdegenenergy.

private lemma smallUnion {ι L : Type} {κ : Cardinal} (hκ : ℵ₀ < κ)
    (hι : Cardinal.mk ι < κ) (U : ι → Set L) (hU : ∀ i, (U i).Finite) :
    Cardinal.mk (⋃ i, U i) < κ := by
  have hsup : (⨆ i, Cardinal.mk (U i)) ≤ ℵ₀ :=
    ciSup_le' fun i => (Cardinal.lt_aleph0_iff_set_finite.mpr (hU i)).le
  let m := max (Cardinal.mk ι) ℵ₀
  have hm : ℵ₀ ≤ m := le_max_right _ _
  calc
    Cardinal.mk (⋃ i, U i) ≤ Cardinal.mk ι * (⨆ i, Cardinal.mk (U i)) :=
      Cardinal.mk_iUnion_le U
    _ ≤ m * m := mul_le_mul' (le_max_left _ _) (hsup.trans hm)
    _ = m := by rw [Cardinal.mul_eq_max hm hm, max_self]
    _ < κ := max_lt hι hκ

end OMA.Mo313507H1

open OMA.Mo313507H1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_313507_R2.H1 := by
  classical
  intro X L κ F S hκ hS hF hav
  have he : Cardinal.mk S ≤ Cardinal.mk κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact hS
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let r : S → S → Prop := fun j i => e j < e i
  have hw : WellFounded r :=
    InvImage.wf e (wellFounded_lt : WellFounded ((· < ·) : κ.ord.ToType → _ → Prop))
  have hpred (i : S) : Cardinal.mk {j : S // r j i} < κ := by
    let f : {j : S // r j i} → Set.Iio (e i) := fun j => ⟨e j.1, j.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val hab)
    apply (Cardinal.mk_le_of_injective hf).trans_lt
    have h := Cardinal.mk_Iio_lt (e i) (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    exact h.trans_le (Cardinal.mk_ord_toType κ).le
  -- At a stage, reserve the incident labels of both witnesses.
  let used (i : S) (p : ∀ j : S, r j i → X × X) : Set L :=
    ⋃ j : {j : S // r j i}, F (p j.1 j.2).1 ∪ F (p j.1 j.2).2
  have hused (i : S) (p : ∀ j : S, r j i → X × X) : Cardinal.mk (used i p) < κ :=
    smallUnion hκ (hpred i) _ fun j => ((hF _).1).union (hF _).1
  let good (i : S) (D : Set L) (z : X × X) : Prop :=
    z.1 ∈ i.1 ∧ z.2 ∈ i.1 ∧ Disjoint (F z.1) D ∧ Disjoint (F z.2) (D ∪ F z.1)
  have hgood (i : S) (D : Set L) (hD : Cardinal.mk D < κ) : ∃ z, good i D z := by
    obtain ⟨x, hx, hxd⟩ := hav i.1 i.2 D hD
    have hFx : Cardinal.mk (F x) < κ :=
      (Cardinal.lt_aleph0_iff_set_finite.mpr (hF x).1).trans hκ
    have hDx : Cardinal.mk (D ∪ F x : Set L) < κ :=
      (Cardinal.mk_union_le D (F x)).trans_lt (Cardinal.add_lt_of_lt hκ.le hD hFx)
    obtain ⟨y, hy, hyd⟩ := hav i.1 i.2 (D ∪ F x) hDx
    exact ⟨(x, y), hx, hy, hxd, hyd⟩
  let step (i : S) (p : ∀ j : S, r j i → X × X) : X × X :=
    Classical.choose (hgood i (used i p) (hused i p))
  have hstep (i : S) (q : ∀ j : S, r j i → X × X) : good i (used i q) (step i q) :=
    Classical.choose_spec (hgood i (used i q) (hused i q))
  let p : S → X × X := hw.fix step
  have hp (i : S) : good i (used i (fun j _ => p j)) (p i) := by
    rw [show p i = step i (fun j _ => p j) from hw.fix_eq step i]
    exact hstep i (fun j _ => p j)
  have hdisj (i j : S) : Disjoint (F (p i).2) (F (p j).1) := by
    apply Set.disjoint_left.mpr
    intro a hai haj
    rcases lt_trichotomy (e j) (e i) with hji | heq | hij
    · have ha : a ∈ used i (fun k _ => p k) :=
        Set.mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inl haj⟩
      exact Set.disjoint_left.mp (hp i).2.2.2 hai (Or.inl ha)
    · have h : j = i := e.injective heq
      subst j
      exact Set.disjoint_left.mp (hp i).2.2.2 hai (Or.inr haj)
    · have ha : a ∈ used j (fun k _ => p k) :=
        Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Or.inr hai⟩
      exact Set.disjoint_left.mp (hp j).2.2.1 haj ha
  refine ⟨⋃ i : S, F (p i).1, ?_⟩
  intro s hs
  let i : S := ⟨s, hs⟩
  obtain ⟨a, ha⟩ := (hF (p i).1).2
  refine ⟨⟨(p i).1, (hp i).1, a, ha, Set.mem_iUnion.mpr ⟨i, ha⟩⟩,
    ⟨(p i).2, (hp i).2.1, Set.disjoint_left.mpr ?_⟩⟩
  intro b hb hC
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hC
  exact Set.disjoint_left.mp (hdisj i j) hb hj
