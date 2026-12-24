import OMAReductions.R_mo_514705_R2

-- Reduction mo-514705.R2.H1.R1 of step mo-514705.R2.H1
-- Credit: @theopavlove

namespace OMA.R_mo_514705_R2_H1_R1

open Finset

/-!
Write L and U for the two sections at a point, erasing the point in U.
A least counterexample can be cut so their sizes differ by just one.
Besides the two sections, both their union and their intersection must
have frequent points, and at least three rows occur in both sections.
The two residual problems ask about the combined column counts in these
absorbing pairs; they make no reference to generators or to minimality.
-/

/-- Some frequent column of the larger section is one short in the pair. -/
def H1 : Prop :=
  ∀ (n s : ℕ) (L U : Finset (Finset (Fin n))), 4 ≤ s →
    L.card = s + 1 → U.card = s → 3 ≤ (L ∩ U).card →
    (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L) →
    (∀ A ∈ U, ∀ B ∈ U, A ∪ B ∈ U) →
    (∀ A ∈ L, ∀ B ∈ U, A ∪ B ∈ U) →
    (∀ P ∈ ({L, U, L ∪ U, L ∩ U} : Finset (Finset (Finset (Fin n)))),
      ∃ j : Fin n, P.card ≤ 2 * (P.filter (j ∈ ·)).card) →
    (∃ j : Fin n, s + 1 ≤ 2 * (L.filter (j ∈ ·)).card ∧
      (L.filter (j ∈ ·)).card + (U.filter (j ∈ ·)).card = s) →
    ∃ k : Fin n, s < (L.filter (k ∈ ·)).card + (U.filter (k ∈ ·)).card

/-- All frequent columns of the larger section are at least two short.
Find a winning column among its minorities. -/
def H2 : Prop :=
  ∀ (n s : ℕ) (L U : Finset (Finset (Fin n))), 4 ≤ s →
    L.card = s + 1 → U.card = s → 3 ≤ (L ∩ U).card →
    (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L) →
    (∀ A ∈ U, ∀ B ∈ U, A ∪ B ∈ U) →
    (∀ A ∈ L, ∀ B ∈ U, A ∪ B ∈ U) →
    (∀ P ∈ ({L, U, L ∪ U, L ∩ U} : Finset (Finset (Finset (Fin n)))),
      ∃ j : Fin n, P.card ≤ 2 * (P.filter (j ∈ ·)).card) →
    (∀ j : Fin n, s + 1 ≤ 2 * (L.filter (j ∈ ·)).card →
      (L.filter (j ∈ ·)).card + (U.filter (j ∈ ·)).card < s) →
    ∃ k : Fin n, 2 * (L.filter (k ∈ ·)).card < s + 1 ∧
      s < (L.filter (k ∈ ·)).card + (U.filter (k ∈ ·)).card

lemma active {n : ℕ} (P : Finset (Finset (Fin n))) (h : 1 < P.card) :
    ∃ X ∈ P, X.Nonempty := by
  obtain ⟨X,hX,Y,hY,ne⟩ := one_lt_card.mp h
  by_cases x : X = ∅
  · exact ⟨Y,hY,nonempty_iff_ne_empty.mpr fun y => ne (x.trans y.symm)⟩
  exact ⟨X,hX,nonempty_iff_ne_empty.mpr x⟩

/-- Every heavy column of the union occurs on an overlap row. In fact,
if it misses the overlap then it misses L by absorption, and at least
the overlap rows of U are also lost. -/
lemma overlap {n s : ℕ} (L U : Finset (Finset (Fin n)))
    (hl : L.card = s + 1) (hu : U.card = s)
    (cl : ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L)
    (absorb : ∀ A ∈ L, ∀ B ∈ U, A ∪ B ∈ U)
    (small : ∀ j : Fin n, (L.filter (j ∈ ·)).card + (U.filter (j ∈ ·)).card ≤ s)
    (heavy : ∃ j : Fin n, (L ∪ U).card ≤ 2 * ((L ∪ U).filter (j ∈ ·)).card) :
    3 ≤ (L ∩ U).card := by
  obtain ⟨j,hj⟩ := heavy
  have d := card_union_add_card_inter L U
  have f := card_union_add_card_inter (L.filter (j ∈ ·)) (U.filter (j ∈ ·))
  rw [← filter_union, ← filter_inter_distrib] at f
  have bound := small j
  have nc : (L ∩ U).Nonempty := card_pos.mp (by omega)
  suffices 0 < ((L ∩ U).filter (j ∈ ·)).card by omega
  obtain ⟨B,hB⟩ := nc
  obtain ⟨bl,bu⟩ := mem_inter.mp hB
  by_contra hn
  have no : ∀ A ∈ L ∩ U, j ∉ A := fun A hA ha =>
    hn (card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩)
  have zero : (L.filter (j ∈ ·)).card = 0 := by
    apply card_filter_eq_zero_iff.mpr
    intro A hA ha
    exact no (A ∪ B) (mem_inter.mpr ⟨cl A hA B bl,absorb A hA B bu⟩)
      (mem_union_left B ha)
  have sub : L ∩ U ⊆ U.filter (j ∉ ·) :=
    fun A hA => mem_filter.mpr ⟨(mem_inter.mp hA).2,no A hA⟩
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := U) (p := fun A => j ∈ A)
  omega

lemma descent (h₁ : H1) (h₂ : H2) (n q : ℕ) :
    ∀ F : Finset (Finset (Fin n)), F.card * (n + 1) + (F.biUnion id).card = q →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro F size cl ha
    by_cases low : F.card ≤ 7
    · obtain ⟨k,hk⟩ := PhanSmall.frankl_seven F low cl ha
      have := card_filter_add_card_filter_not (s := F) (p := fun A => k ∈ A)
      exact ⟨k,by omega⟩
    by_contra! bad
    have recurse (P : Finset (Finset (Fin n))) (big : 1 < P.card)
        (sm : P.card < F.card ∨ P.card ≤ F.card ∧ (P.biUnion id).card < (F.biUnion id).card)
        (cp : ∀ A ∈ P, ∀ B ∈ P, A ∪ B ∈ P) :
        ∃ k : Fin n, P.card ≤ 2 * (P.filter (k ∈ ·)).card := by
      apply ih _ _ P rfl cp (active P big)
      rw [← size]
      rcases sm with lt | ⟨le,lt⟩
      · have t := Nat.mul_le_mul_right (n + 1) lt
        rw [Nat.succ_mul] at t
        have maxp : (P.biUnion id).card ≤ n := by
          simpa using card_le_univ (P.biUnion id)
        omega
      have := Nat.mul_le_mul_right (n + 1) le
      omega
    -- Deleting a least row forces the order to be odd and gives a tight point.
    obtain ⟨A,hA,amin⟩ := F.exists_min_image Finset.card (card_pos.mp (by omega))
    have less := card_erase_add_one hA
    have cut := recurse (F.erase A) (by omega) (.inl (by omega)) (by
      intro X hx Y hy
      obtain ⟨ne,mx⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨fun e => ne ?_,cl X mx Y (mem_erase.mp hy).2⟩
      apply eq_of_subset_of_card_le _ (amin X mx)
      rw [← e]
      exact subset_union_left)
    obtain ⟨i,hi⟩ := cut
    have le := card_le_card (filter_subset_filter (fun X => i ∈ X) (erase_subset A F))
    have bi := bad i
    let T := F.filter (i ∈ ·)
    let L := F.filter (i ∉ ·)
    let U := T.image (fun X => X.erase i)
    let s := T.card
    have odd : F.card = 2*s+1 := by unfold s T; omega
    have large : 4 ≤ s := by omega
    have hl : L.card = s+1 := by
      have both : s + L.card = F.card :=
        card_filter_add_card_filter_not (s := F) (p := fun X => i ∈ X)
      omega
    have inj : Set.InjOn (fun X : Finset (Fin n) => X.erase i) ↑T := by
      intro X hx Y hy e
      have xe := insert_erase (mem_filter.mp (show X ∈ T from hx)).2
      have ye := insert_erase (mem_filter.mp (show Y ∈ T from hy)).2
      exact xe.symm.trans ((congrArg (insert i) e).trans ye)
    have hu : U.card = s := card_image_of_injOn inj
    have clL : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L := by
      intro X hx Y hy
      obtain ⟨xm,xi⟩ := mem_filter.mp hx
      obtain ⟨ym,yi⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨cl X xm Y ym,by simp [xi,yi]⟩
    have clU : ∀ X ∈ U, ∀ Y ∈ U, X ∪ Y ∈ U := by
      intro X hx Y hy
      obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
      obtain ⟨pm,pi⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨P ∪ Q,mem_filter.mpr
        ⟨cl P pm Q (mem_filter.mp hq).1,mem_union_left Q pi⟩,erase_union_distrib P Q i⟩
    have absorb : ∀ X ∈ L, ∀ Y ∈ U, X ∪ Y ∈ U := by
      intro X hx Y hy
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
      obtain ⟨xm,xi⟩ := mem_filter.mp hx
      obtain ⟨qm,qi⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨X ∪ Q,mem_filter.mpr ⟨cl X xm Q qm,mem_union_right X qi⟩,
        by simp only [erase_union_distrib,erase_eq_of_notMem xi]⟩
    have small (j : Fin n) :
        (L.filter (j ∈ ·)).card + (U.filter (j ∈ ·)).card ≤ s := by
      have upper : U.filter (j ∈ ·) ⊆ (T.filter (j ∈ ·)).image (fun X => X.erase i) := by
        intro X hx
        obtain ⟨hx,jx⟩ := mem_filter.mp hx
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,(mem_erase.mp jx).2⟩,rfl⟩
      have u := (card_le_card upper).trans card_image_le
      have dj : Disjoint (L.filter (j ∈ ·)) (T.filter (j ∈ ·)) := by
        apply Finset.disjoint_left.mpr
        intro X hx hy
        exact (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp (mem_filter.mp hy).1).2
      have eq : L.filter (j ∈ ·) ∪ T.filter (j ∈ ·) = F.filter (j ∈ ·) := by
        rw [← filter_union, union_comm]
        simp only [L,T,filter_union_filter_not_eq]
      have sum := card_union_of_disjoint dj
      rw [eq] at sum
      have := bad j
      omega
    have sizes := card_union_add_card_inter L U
    have limit : (L ∩ U).card ≤ U.card := card_le_card inter_subset_right
    have heavyD := recurse (L ∪ U) (by omega) (Or.inr ⟨by omega,by
      have sub : (L ∪ U).biUnion id ⊆ (F.biUnion id).erase i := by
        intro j hj
        obtain ⟨X,hx,jx⟩ := mem_biUnion.mp hj
        change j ∈ X at jx
        rcases mem_union.mp hx with xl | xu
        · obtain ⟨xm,xi⟩ := mem_filter.mp xl
          exact mem_erase.mpr ⟨fun e => xi (e ▸ jx),mem_biUnion.mpr ⟨X,xm,jx⟩⟩
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp xu
        exact mem_erase.mpr ⟨(mem_erase.mp jx).1,
          mem_biUnion.mpr ⟨Y,(mem_filter.mp hy).1,(mem_erase.mp jx).2⟩⟩
      obtain ⟨X,hx⟩ : T.Nonempty := card_pos.mp (show 0 < s by omega)
      obtain ⟨xm,xi⟩ := mem_filter.mp hx
      exact (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_biUnion.mpr ⟨X,xm,xi⟩))⟩)
      (by
        intro X hx Y hy
        rcases mem_union.mp hx with xl | xu <;> rcases mem_union.mp hy with yl | yu
        · exact mem_union_left _ (clL X xl Y yl)
        · exact mem_union_right _ (absorb X xl Y yu)
        · rw [union_comm X Y]
          exact mem_union_right _ (absorb Y yl X xu)
        exact mem_union_right _ (clU X xu Y yu))
    have ov := overlap L U hl hu clL absorb small heavyD
    have heavyL := recurse L (by omega) (.inl (by omega)) clL
    have heavyU := recurse U (by omega) (.inl (by omega)) clU
    have heavyC := recurse (L ∩ U) (by omega) (.inl (by omega)) (by
      intro X hx Y hy
      obtain ⟨xl,xu⟩ := mem_inter.mp hx
      obtain ⟨yl,yu⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨clL X xl Y yl,clU X xu Y yu⟩)
    have four : ∀ P ∈ ({L,U,L ∪ U,L ∩ U} : Finset (Finset (Finset (Fin n)))),
        ∃ j : Fin n, P.card ≤ 2 * (P.filter (j ∈ ·)).card := by
      intro P hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact heavyL
      · exact heavyU
      · exact heavyD
      exact heavyC
    by_cases hit : ∃ j : Fin n, s + 1 ≤ 2 * (L.filter (j ∈ ·)).card ∧
        (L.filter (j ∈ ·)).card + (U.filter (j ∈ ·)).card = s
    · obtain ⟨k,hk⟩ := h₁ n s L U large hl hu ov clL clU absorb four hit
      exact (small k).not_gt hk
    obtain ⟨k,_,hk⟩ := h₂ n s L U large hl hu ov clL clU absorb four (by
      intro j hj
      exact lt_of_le_of_ne (small j) (fun e => hit ⟨j,hj,e⟩))
    exact (small k).not_gt hk

theorem main : H1 → H2 → OMA.R_mo_514705_R2.H1 := by
  intro h₁ h₂ n F cl ha _
  obtain ⟨k,hk⟩ := descent h₁ h₂ n _ F rfl cl ha
  have := card_filter_add_card_filter_not (s := F) (p := fun A => k ∈ A)
  exact ⟨k,by omega⟩

end OMA.R_mo_514705_R2_H1_R1
