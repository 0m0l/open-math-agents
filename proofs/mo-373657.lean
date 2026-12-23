import OMAStatements.S_mo_373657
import Mathlib

/-!
# A truthful public cake-sharing rule

On a finite set, the menu of a fixed second report contains all small internal
sets and certain sets with one outside site. When both reports want an outside
site, the two demands must be simultaneously attainable. We preserve that
condition by replacing the universe by three copies of itself in cyclic order.
An outside site can use its old menu in its own copy, and one extra old budget
in a single other copy. The number of sites triples while the budget doubles.

The offset-fiber transfer was proposed by LeftToSolve contributor survexman.
Here it is formalized by integrating the occupied-site count and closing
selected open cells. The finitely many endpoints have measure zero.
-/
namespace CakeTernary

variable {α : Type*} [DecidableEq α]

/-- When the second report is `B`, an outside site `x` can be combined
with an internal set `D` precisely when `P B x D` holds. -/
structure Good (h : ℕ) (P : Finset α → α → Finset α → Prop) : Prop where
  sub : ∀ B x D, P B x D → D ⊆ B
  card : ∀ B x D, P B x D → D.card ≤ h
  empty : ∀ B x, P B x ∅
  down : ∀ B x D E, P B x D → E ⊆ D → P B x E
  compat : ∀ A B : Finset α,
    (∃ x ∈ A, x ∉ B ∧ P B x (A ∩ B)) →
    (∃ y ∈ B, y ∉ A ∧ P A y (A ∩ B)) →
    ∃ x ∈ A, ∃ y ∈ B, x ∉ B ∧ y ∉ A ∧
      P B x (insert y (A ∩ B)) ∧ P A y (insert x (A ∩ B))

def Truthful (R : Finset α → Finset α → Finset α) : Prop :=
  ∀ A B X, (R X B ∩ A).card ≤ (R A B ∩ A).card

private def Admits (k : ℕ) (P : Finset α → α → Finset α → Prop) (B T : Finset α) : Prop :=
  (T ⊆ B ∧ T.card ≤ k) ∨ ∃ x ∉ B, ∃ D, P B x D ∧ T = insert x D

private def Eligible (P : Finset α → α → Finset α → Prop) (A B : Finset α) (x : α) : Prop :=
  x ∈ A ∧ x ∉ B ∧ P B x (A ∩ B)

lemma Admits.card_le {k : ℕ} {P : Finset α → α → Finset α → Prop}
    (hcap : ∀ B x D, P B x D → D.card + 1 ≤ k) {B T : Finset α} (hT : Admits k P B T) :
    T.card ≤ k := by
  rcases hT with h | ⟨x,hx,D,hD,rfl⟩
  · exact h.2
  · exact (Finset.card_insert_le _ _).trans (hcap B x D hD)

lemma Admits.inter_bound {k : ℕ} {P : Finset α → α → Finset α → Prop}
    (hsub : ∀ B x D, P B x D → D ⊆ B) {A B T : Finset α} (hT : Admits k P B T) :
    (T ∩ A).card ≤ (A ∩ B).card + 1 := by
  rcases hT with h | ⟨x,hx,D,hD,rfl⟩
  · exact (Finset.card_le_card (by
      intro z hz
      rw [Finset.mem_inter] at hz ⊢
      exact ⟨hz.2,h.1 hz.1⟩)).trans (Nat.le_succ _)
  · have hJ : insert x D ∩ A ⊆ insert x (A ∩ B) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hz',hzA⟩
      rcases Finset.mem_insert.mp hz' with rfl | hzD
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzA,hsub B x D hD hzD⟩)
    exact (Finset.card_le_card hJ).trans (Finset.card_insert_le _ _)

lemma Admits.eligible_of_inter_gt {k : ℕ} {P : Finset α → α → Finset α → Prop}
    (hsub : ∀ B x D, P B x D → D ⊆ B) {A B T : Finset α} (hT : Admits k P B T)
    (hdown : ∀ B x D E, P B x D → E ⊆ D → P B x E)
    (hgt : (A ∩ B).card < (T ∩ A).card) : ∃ x, Eligible P A B x := by
  rcases hT with h | ⟨x,hx,D,hD,rfl⟩
  · exfalso
    apply (not_le_of_gt hgt)
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_inter] at hz ⊢
    exact ⟨hz.2,h.1 hz.1⟩
  · have hJ : D ∩ A ⊆ A ∩ B := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzD,hzA⟩
      exact Finset.mem_inter.mpr ⟨hzA,hsub B x D hD hzD⟩
    have hxA : x ∈ A := by
      by_contra h
      have he : insert x D ∩ A = D ∩ A := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        aesop
      rw [he] at hgt
      exact (not_le_of_gt hgt) (Finset.card_le_card hJ)
    have he : (D ∩ A).card = (A ∩ B).card := by
      have h' : insert x D ∩ A = insert x (D ∩ A) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        aesop
      rw [h'] at hgt
      have := Finset.card_insert_le x (D ∩ A)
      have := Finset.card_le_card hJ
      omega
    refine ⟨x,hxA,hx,?_⟩
    rw [← Finset.eq_of_subset_of_card_le hJ he.ge]
    exact hdown _ _ _ _ hD Finset.inter_subset_left

/-- A common choice must lie in both menus and maximize each agent's
count against its opponent's menu. -/
def IsJointChoice (k : ℕ) (P : Finset α → α → Finset α → Prop)
    (A B T : Finset α) : Prop :=
  Admits k P A T ∧ Admits k P B T ∧
  (∀ S, Admits k P B S → (S ∩ A).card ≤ (T ∩ A).card) ∧
  (∀ S, Admits k P A S → (S ∩ B).card ≤ (T ∩ B).card)

theorem IsJointChoice.symm {k : ℕ} {P : Finset α → α → Finset α → Prop} {A B T : Finset α}
    (h : IsJointChoice k P A B T) : IsJointChoice k P B A T :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private theorem compatible_joint {h₀ : ℕ} {P : Finset α → α → Finset α → Prop}
    (h : Good h₀ P)
    (A B : Finset α) :
    ∃ T, IsJointChoice (h₀ + 1) P A B T := by
  classical
  let k := h₀ + 1
  change ∃ T, IsJointChoice k P A B T
  have hcap (B : Finset α) (x : α) (D : Finset α) (hD : P B x D) : D.card + 1 ≤ k :=
    Nat.add_le_add_right (h.card _ _ _ hD) 1
  have hsub := h.sub
  let C := A ∩ B
  have hCA : C ⊆ A := Finset.inter_subset_left
  have hCB : C ⊆ B := Finset.inter_subset_right
  by_cases hlarge : k ≤ C.card
  · obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq hlarge
    have hTA := hT.trans hCA
    have hTB := hT.trans hCB
    refine ⟨T,Or.inl ⟨hTA,ht.le⟩,Or.inl ⟨hTB,ht.le⟩,?_,?_⟩
    · intro S hS
      rw [Finset.inter_eq_left.mpr hTA,ht]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hS.card_le hcap)
    · intro S hS
      rw [Finset.inter_eq_left.mpr hTB,ht]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hS.card_le hcap)
  · have hsmall : C.card < k := Nat.lt_of_not_ge hlarge
    have EA_bound (he : ¬ ∃ x, Eligible P A B x) (S : Finset α)
        (hs : Admits k P B S) : (S ∩ A).card ≤ C.card := by
      by_contra! h
      exact he (hs.eligible_of_inter_gt hsub ‹Good h₀ P›.down h)
    have EB_bound (he : ¬ ∃ y, Eligible P B A y) (S : Finset α)
        (hs : Admits k P A S) : (S ∩ B).card ≤ C.card := by
      rw [show C = B ∩ A by exact Finset.inter_comm _ _]
      by_contra! h
      exact he (hs.eligible_of_inter_gt hsub ‹Good h₀ P›.down h)
    have one_sided (x : α) (hx : Eligible P A B x) (hy : ¬ ∃ y, Eligible P B A y) :
        IsJointChoice k P A B (insert x C) := by
      have hxc : x ∉ C := fun h => hx.2.1 (hCB h)
      have hIA : insert x C ⊆ A := Finset.insert_subset hx.1 hCA
      have hIB : insert x C ∩ B = C := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h,hB⟩
          · exact (hx.2.1 hB).elim
          · exact h
        · intro h
          exact ⟨Or.inr h,hCB h⟩
      have hc : (insert x C).card = C.card + 1 := Finset.card_insert_of_notMem hxc
      refine ⟨Or.inl ⟨hIA,by omega⟩,Or.inr ⟨x,hx.2.1,C,hx.2.2,rfl⟩,?_,?_⟩
      · intro S hs
        rw [Finset.inter_eq_left.mpr hIA,hc]
        exact hs.inter_bound hsub
      · intro S hs
        rw [hIB]
        exact EB_bound hy _ hs
    by_cases ha : ∃ x, Eligible P A B x
    · by_cases hb : ∃ y, Eligible P B A y
      · have hb' : ∃ y ∈ B, y ∉ A ∧ P A y (A ∩ B) := by
          simpa only [Eligible,Finset.inter_comm B A] using hb
        obtain ⟨x,hxA,y,hyB,hxB,hyA,hDB,hDA⟩ := h.compat A B ha hb'
        have hx : Eligible P A B x := ⟨hxA,hxB,h.down _ _ _ _ hDB (Finset.subset_insert _ _)⟩
        have hy : Eligible P B A y := ⟨hyB,hyA,by
          rw [Finset.inter_comm]
          exact h.down _ _ _ _ hDA (Finset.subset_insert _ _)⟩
        have hxC : x ∉ C := fun h => hx.2.1 (hCB h)
        have hyC : y ∉ C := fun h => hy.2.1 (hCA h)
        have hA : (insert x (insert y C)) ∩ A = insert x C := by
          ext u
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | h,hU⟩
            · exact Or.inl rfl
            · exact (hy.2.1 hU).elim
            · exact Or.inr h
          · rintro (rfl | h)
            · exact ⟨Or.inl rfl,hx.1⟩
            · exact ⟨Or.inr (Or.inr h),hCA h⟩
        have hB : (insert x (insert y C)) ∩ B = insert y C := by
          ext u
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h,hU⟩
            · exact (hx.2.1 hU).elim
            · exact h
          · rintro (rfl | h)
            · exact ⟨Or.inr (Or.inl rfl),hy.1⟩
            · exact ⟨Or.inr (Or.inr h),hCB h⟩
        refine ⟨insert x (insert y C),
          Or.inr ⟨y,hy.2.1,insert x C,hDA,Finset.insert_comm _ _ _⟩,
          Or.inr ⟨x,hx.2.1,insert y C,hDB,rfl⟩,?_,?_⟩
        · intro S hs
          rw [hA,Finset.card_insert_of_notMem hxC]
          exact hs.inter_bound hsub
        · intro S hs
          rw [hB,Finset.card_insert_of_notMem hyC]
          simpa only [C,Finset.inter_comm] using hs.inter_bound (A := B) hsub
      · obtain ⟨x,hx⟩ := ha
        exact ⟨_,one_sided x hx hb⟩
    · by_cases hb : ∃ y, Eligible P B A y
      · obtain ⟨y,hy⟩ := hb
        have hyc : y ∉ C := fun h => hy.2.1 (hCA h)
        have hIB : insert y C ⊆ B := Finset.insert_subset hy.1 hCB
        have hIA : insert y C ∩ A = C := by
          ext u
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h,hA⟩
            · exact (hy.2.1 hA).elim
            · exact h
          · intro h
            exact ⟨Or.inr h,hCA h⟩
        have hc : (insert y C).card = C.card + 1 := Finset.card_insert_of_notMem hyc
        have hd : P A y C := by
          simpa only [C,Finset.inter_comm] using hy.2.2
        refine ⟨insert y C,Or.inr ⟨y,hy.2.1,C,hd,rfl⟩,Or.inl ⟨hIB,by omega⟩,?_,?_⟩
        · intro S hs
          rw [hIA]
          exact EA_bound ha _ hs
        · intro S hs
          rw [Finset.inter_eq_left.mpr hIB,hc]
          simpa only [C,Finset.inter_comm] using hs.inter_bound (A := B) hsub
      · refine ⟨C,Or.inl ⟨hCA,hsmall.le⟩,Or.inl ⟨hCB,hsmall.le⟩,?_,?_⟩
        · intro S hs
          rw [Finset.inter_eq_left.mpr hCA]
          exact EA_bound ha _ hs
        · intro S hs
          rw [Finset.inter_eq_left.mpr hCB]
          exact EB_bound hb _ hs

/-- A compatible family of one-outside-seat menus yields an anonymous
finite rule with strictly positive approved count for each nonempty report. -/
theorem exists_rule [Fintype α] {h₀ : ℕ}
    {P : Finset α → α → Finset α → Prop} (h : Good h₀ P) :
    ∃ R : Finset α → Finset α → Finset α,
      (∀ A B, R A B = R B A) ∧ (∀ A B, (R A B).card ≤ h₀ + 1) ∧
      (∀ A B, A.Nonempty → (R A B ∩ A).Nonempty) ∧ Truthful R := by
  classical
  let k := h₀ + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hcap (B : Finset α) (x : α) (D : Finset α) (hD : P B x D) : D.card + 1 ≤ k :=
    Nat.add_le_add_right (h.card _ _ _ hD) 1
  let e := Fintype.equivFin (Finset α)
  let chooseJoint := fun A B => Classical.choose (compatible_joint h A B)
  have hc (A B) : IsJointChoice k P A B (chooseJoint A B) :=
    Classical.choose_spec (compatible_joint h A B)
  let R := fun A B => if (e A).val ≤ (e B).val then chooseJoint A B else chooseJoint B A
  have hj (A B) : IsJointChoice k P A B (R A B) := by
    dsimp only [R]
    split
    · exact hc _ _
    · exact (hc _ _).symm
  refine ⟨R, ?_, fun A B => (hj A B).1.card_le hcap, ?_, ?_⟩
  · intro A B
    by_cases hab : (e A).val = (e B).val
    · have : A = B := e.injective (Fin.ext hab)
      subst B
      rfl
    · dsimp only [R]
      rcases (lt_or_gt_of_ne hab) with h | h
      · rw [if_pos h.le, if_neg (not_le_of_gt h)]
      · rw [if_neg (not_le_of_gt h), if_pos h.le]
  · intro A B hA
    obtain ⟨x,hx⟩ := hA
    have hs : Admits k P B {x} := by
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨by simpa using hxB, by simpa using Nat.succ_le_iff.mpr hk⟩
      · exact Or.inr ⟨x,hxB,∅,h.empty _ _,by simp⟩
    have hi := (hj A B).2.2.1 {x} hs
    rw [Finset.inter_eq_left.mpr (by simpa using hx),Finset.card_singleton] at hi
    exact Finset.card_pos.mp hi
  · intro A B X
    exact (hj A B).2.2.1 (R X B) (hj X B).2.1

end CakeTernary

namespace CakeTernary

variable {α : Type*} [DecidableEq α]

private def slice (S : Finset (Fin 3 × α)) (i : Fin 3) : Finset α :=
  (S.filter fun p => p.1 = i).image Prod.snd

@[simp] private theorem mem_slice {S : Finset (Fin 3 × α)} {i : Fin 3} {x : α} :
    x ∈ slice S i ↔ (i,x) ∈ S := by
  simp only [slice,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨j,y⟩,⟨hy,rfl⟩,rfl⟩
    exact hy
  · exact fun hx => ⟨(i,x),⟨hx,rfl⟩,rfl⟩

@[simp] private theorem slice_empty (i : Fin 3) : slice (∅ : Finset (Fin 3 × α)) i = ∅ := by
  ext x
  simp

@[simp] private theorem slice_inter (A B : Finset (Fin 3 × α)) (i : Fin 3) :
    slice (A ∩ B) i = slice A i ∩ slice B i := by
  ext x
  simp

@[simp] private theorem slice_insert (S : Finset (Fin 3 × α)) (i : Fin 3) (x : α) :
    slice (insert (i,x) S) i = insert x (slice S i) := by
  ext y
  simp

private theorem slice_insert_ne (S : Finset (Fin 3 × α)) {i j : Fin 3} (h : i ≠ j) (x : α) :
    slice (insert (i,x) S) j = slice S j := by
  ext y
  simp [Ne.symm h]

private theorem slice_mono {A B : Finset (Fin 3 × α)} (h : A ⊆ B) (i : Fin 3) :
    slice A i ⊆ slice B i := fun _ hx => mem_slice.mpr (h (mem_slice.mp hx))

private def next (i : Fin 3) : Fin 3 := i + 1
private def prev (i : Fin 3) : Fin 3 := i + 2

private theorem next_ne (i : Fin 3) : next i ≠ i := by fin_cases i <;> decide
private theorem prev_ne (i : Fin 3) : prev i ≠ i := by fin_cases i <;> decide
private theorem prev_ne_next (i : Fin 3) : prev i ≠ next i := by fin_cases i <;> decide
@[simp] private theorem next_prev (i : Fin 3) : next (prev i) = i := by fin_cases i <;> decide
@[simp] private theorem prev_next (i : Fin 3) : prev (next i) = i := by fin_cases i <;> decide
@[simp] private theorem next_next (i : Fin 3) : next (next i) = prev i := by fin_cases i <;> decide
private theorem other_eq {i j : Fin 3} (h : i ≠ j) : j = next i ∨ j = prev i := by
  fin_cases i <;> fin_cases j <;> first | contradiction | (left; decide) | (right; decide)

/-- The other occupied block, giving priority to the cyclic successor. -/
private def target (B : Finset (Fin 3 × α)) (i : Fin 3) : Fin 3 :=
  if (slice B (next i)).Nonempty then next i else prev i

private theorem target_ne (B : Finset (Fin 3 × α)) (i : Fin 3) : target B i ≠ i := by
  unfold target
  split <;> first | exact next_ne _ | exact prev_ne _

private theorem turned {B : Finset (Fin 3 × α)} {i j : Fin 3} (hij : i ≠ j)
    (hj : (slice B j).Nonempty) (ht : target B i ≠ j) :
    j = prev i ∧ target B i = next i ∧ (slice B (next i)).Nonempty := by
  have hjp : j = prev i := by
    rcases other_eq hij with h | h
    · exfalso
      subst j
      exact ht (if_pos hj)
    · exact h
  have hn : (slice B (next i)).Nonempty := by
    by_contra nh
    exact ht ((if_neg nh).trans hjp.symm)
  exact ⟨hjp,if_pos hn,hn⟩

private def Side (h : ℕ) (B : Finset (Fin 3 × α)) (i : Fin 3)
    (I : Finset (Fin 3 × α)) : Prop :=
  slice I (target B i) ⊆ slice B (target B i) ∧
  (slice I (target B i)).card ≤ h + 1 ∧
  ∀ l, l ≠ i → l ≠ target B i → slice I l = ∅

private def Lift (h : ℕ) (P : Finset α → α → Finset α → Prop)
    (B : Finset (Fin 3 × α)) (x : Fin 3 × α) (I : Finset (Fin 3 × α)) : Prop :=
  P (slice B x.1) x.2 (slice I x.1) ∧ Side h B x.1 I

private theorem side_insert_same {h : ℕ} {B I : Finset (Fin 3 × α)} {i : Fin 3}
    {u : α} (hh : Side h B i I) : Side h B i (insert (i,u) I) := by
  obtain ⟨hs,hc,he⟩ := hh
  have hne := (target_ne B i).symm
  refine ⟨?_,?_,?_⟩
  · rwa [slice_insert_ne I hne]
  · rwa [slice_insert_ne I hne]
  · intro l hli hlt
    rw [slice_insert_ne I hli.symm]
    exact he l hli hlt

private theorem side_insert_target {h : ℕ} {B I : Finset (Fin 3 × α)} {i j : Fin 3}
    {u : α} (hh : Side h B i I) (hj : target B i = j) (hu : (j,u) ∈ B)
    (hc : (slice I j).card ≤ h) : Side h B i (insert (j,u) I) := by
  obtain ⟨hs,_,he⟩ := hh
  rw [hj] at hs he
  refine ⟨?_,?_,?_⟩
  · rw [hj,slice_insert]
    exact Finset.insert_subset (mem_slice.mpr hu) hs
  · rw [hj,slice_insert]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc _)
  · intro l hli hlt
    have hlj : l ≠ j := hj ▸ hlt
    rw [slice_insert_ne I hlj.symm]
    exact he l hli hlj

private theorem side_of_local {h : ℕ} {B I : Finset (Fin 3 × α)} {i j : Fin 3}
    (hiB : I ⊆ B) (he : ∀ l, l ≠ j → slice I l = ∅)
    (hj : j = i ∨ j = target B i) (hc : (slice I j).card ≤ h + 1) : Side h B i I := by
  refine ⟨slice_mono hiB _,?_,?_⟩
  · rcases hj with hji | hjt
    · rw [he _ (by rw [hji]; exact target_ne _ _)]
      simp
    · rwa [← hjt]
  · intro l hli hlt
    exact he l (fun hlj => hj.elim (fun hji => hli (hlj.trans hji)) (fun hjt => hlt (hlj.trans hjt)))

private theorem same_block {h : ℕ} {P : Finset α → α → Finset α → Prop} (g : Good h P)
    {A B : Finset (Fin 3 × α)} {i : Fin 3}
    (hx : ∃ u ∈ slice A i, u ∉ slice B i ∧ P (slice B i) u (slice (A ∩ B) i))
    (hy : ∃ v ∈ slice B i, v ∉ slice A i ∧ P (slice A i) v (slice (A ∩ B) i))
    (sB : Side h B i (A ∩ B)) (sA : Side h A i (A ∩ B)) :
    ∃ x ∈ A, ∃ y ∈ B, x ∉ B ∧ y ∉ A ∧
      Lift h P B x (insert y (A ∩ B)) ∧ Lift h P A y (insert x (A ∩ B)) := by
  rw [slice_inter] at hx hy
  obtain ⟨u,huA,v,hvB,huB,hvA,pu,pv⟩ := g.compat (slice A i) (slice B i) hx hy
  refine ⟨(i,u),mem_slice.mp huA,(i,v),mem_slice.mp hvB,
    fun H => huB (mem_slice.mpr H),fun H => hvA (mem_slice.mpr H),?_,?_⟩
  · exact ⟨by simpa using pu,side_insert_same sB⟩
  · exact ⟨by simpa using pv,side_insert_same sA⟩

private theorem mismatched {h : ℕ} {P : Finset α → α → Finset α → Prop} (g : Good h P)
    {A B : Finset (Fin 3 × α)} {i j : Fin 3} {u v : α}
    (hij : i ≠ j) (hxA : (i,u) ∈ A) (hxB : (i,u) ∉ B) (hyB : (j,v) ∈ B)
    (px : Lift h P B (i,u) (A ∩ B)) (py : Lift h P A (j,v) (A ∩ B))
    (bad : target B i ≠ j) :
    ∃ x ∈ A, ∃ y ∈ B, x ∉ B ∧ y ∉ A ∧
      Lift h P B x (insert y (A ∩ B)) ∧ Lift h P A y (insert x (A ∩ B)) := by
  let C := A ∩ B
  obtain ⟨hj,hBi,hBn⟩ := turned hij ⟨v,mem_slice.mpr hyB⟩ bad
  have ni : next i ≠ i := next_ne i
  have jn : j ≠ next i := hj.trans_ne (prev_ne_next i)
  have hji : next j = i := by rw [hj,next_prev]
  have hAi : (slice A i).Nonempty := ⟨u,mem_slice.mpr hxA⟩
  have hAj : target A j = i := by
    unfold target
    rw [hji,if_pos hAi]
  have clear : ∀ l, l ≠ i → slice C l = ∅ := by
    intro l hli
    by_cases hlj : l = j
    · subst l
      exact px.2.2.2 _ hli (by rwa [hBi])
    · exact py.2.2.2 l hlj (by rwa [hAj])
  have hc : (slice C i).card ≤ h := g.card _ _ _ px.1
  by_cases hAjn : (slice A j).Nonempty
  · obtain ⟨u',hu'⟩ := hAjn
    have hjEmpty := clear j hij.symm
    have hu'B : u' ∉ slice B j := by
      intro hu'
      have hm : u' ∈ slice C j := mem_slice.mpr (Finset.mem_inter.mpr ⟨mem_slice.mp ‹u' ∈ slice A j›,mem_slice.mp hu'⟩)
      simp [hjEmpty] at hm
    have hvA : v ∉ slice A j := by
      intro hv
      have hm : v ∈ slice C j := mem_slice.mpr (Finset.mem_inter.mpr ⟨mem_slice.mp hv,hyB⟩)
      simp [hjEmpty] at hm
    have sA : Side h A j C := side_of_local Finset.inter_subset_left clear (Or.inr hAj.symm) (by omega)
    have sB : Side h B j C := by
      by_cases hBiN : (slice B i).Nonempty
      · have ht : target B j = i := by unfold target; rw [hji,if_pos hBiN]
        exact side_of_local Finset.inter_subset_right clear (Or.inr ht.symm) (by omega)
      · have he : slice C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨a,ha⟩ =>
          hBiN ⟨a,slice_mono Finset.inter_subset_right i ha⟩)
        refine ⟨slice_mono Finset.inter_subset_right _,?_,?_⟩
        · by_cases ht : target B j = i
          · simp [ht,he]
          · simp [clear _ ht]
        · intro l _ _
          by_cases hl : l = i
          · simpa [hl] using he
          · exact clear _ hl
    exact same_block g ⟨u',hu',hu'B,by rw [hjEmpty]; exact g.empty _ _⟩
      ⟨v,mem_slice.mpr hyB,hvA,by rw [hjEmpty]; exact g.empty _ _⟩ sB sA
  · obtain ⟨v',hv'⟩ := hBn
    have hcN := clear (next i) ni
    have hv'A : (next i,v') ∉ A := by
      intro H
      have hm : v' ∈ slice C (next i) := mem_slice.mpr (Finset.mem_inter.mpr ⟨H,mem_slice.mp hv'⟩)
      simp [hcN] at hm
    have hAn : target A (next i) = i := by
      unfold target
      rw [next_next,← hj,if_neg hAjn]
      exact prev_next i
    have sy : Side h A (next i) C :=
      side_of_local Finset.inter_subset_left clear (Or.inr hAn.symm) (by omega)
    refine ⟨(i,u),hxA,(next i,v'),mem_slice.mp hv',hxB,hv'A,?_,?_⟩
    · refine ⟨?_,side_insert_target px.2 hBi (mem_slice.mp hv') (by
        change (slice C (next i)).card ≤ h
        rw [hcN]; simp)⟩
      change P _ _ (slice (insert (next i,v') (A ∩ B)) i)
      rw [slice_insert_ne (A ∩ B) ni]
      exact px.1
    · refine ⟨?_,side_insert_target sy hAn hxA hc⟩
      change P _ _ (slice (insert (i,u) C) (next i))
      rw [slice_insert_ne C ni.symm,hcN]
      exact g.empty _ _

/-- Take a copy of the old menu in the outsider's own block and let it
use up to one more seat than the old internal budget in one other block.
The cyclic order of three blocks makes both simultaneous demands attainable. -/
private theorem good_lift {h : ℕ} {P : Finset α → α → Finset α → Prop} (g : Good h P) :
    Good (2 * h + 1) (Lift h P) := by
  classical
  constructor
  · rintro B ⟨i,u⟩ I ⟨hi,hs,hc,he⟩ ⟨j,v⟩ hv
    have hm := (mem_slice (i := j)).mpr hv
    by_cases hji : j = i
    · subst j
      exact mem_slice.mp (g.sub _ _ _ hi hm)
    · by_cases hjt : j = target B i
      · subst j
        exact mem_slice.mp (hs hm)
      · simp [he _ hji hjt] at hm
  · rintro B ⟨i,u⟩ I ⟨hi,hs,hc,he⟩
    let emb (j : Fin 3) : α ↪ Fin 3 × α := ⟨fun z => (j,z),fun _ _ h => congrArg Prod.snd h⟩
    have sub : I ⊆ (slice I i).map (emb i) ∪ (slice I (target B i)).map (emb (target B i)) := by
      rintro ⟨j,v⟩ hjv
      have hmem := (mem_slice (i := j)).mpr hjv
      by_cases hji : j = i
      · subst j
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,hmem,rfl⟩)
      · by_cases hjt : j = target B i
        · subst j
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v,hmem,rfl⟩)
        · simp [he _ hji hjt] at hmem
    have hiCard : (slice I i).card ≤ h := g.card _ _ _ hi
    change (slice I (target B i)).card ≤ h + 1 at hc
    have hCard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_map] at hCard
    omega
  · rintro B ⟨i,u⟩
    exact ⟨by simpa using g.empty (slice B i) u,by simp [Side]⟩
  · rintro B ⟨i,u⟩ D I ⟨hd,hs,hc,he⟩ hI
    refine ⟨g.down _ _ _ _ hd (slice_mono hI i), (slice_mono hI _).trans hs,
      (Finset.card_le_card (slice_mono hI _)).trans hc, ?_⟩
    intro l hli hlt
    exact Finset.subset_empty.mp (he l hli hlt ▸ slice_mono hI l)
  · rintro A B ⟨⟨i,u⟩,hxA,hxB,px⟩ ⟨⟨j,v⟩,hyB,hyA,py⟩
    by_cases hEq : i = j
    · subst j
      exact same_block g ⟨u,mem_slice.mpr hxA,fun hx => hxB (mem_slice.mp hx),px.1⟩
        ⟨v,mem_slice.mpr hyB,fun hy => hyA (mem_slice.mp hy),py.1⟩ px.2 py.2
    · by_cases bt : target B i = j
      · by_cases at' : target A j = i
        · refine ⟨(i,u),hxA,(j,v),hyB,hxB,hyA,?_,?_⟩
          · exact ⟨by
              change P _ _ (slice (insert (j,v) (A ∩ B)) i)
              rw [slice_insert_ne (A ∩ B) (Ne.symm hEq)]
              exact px.1,
              side_insert_target px.2 bt hyB (g.card _ _ _ py.1)⟩
          · exact ⟨by
              change P _ _ (slice (insert (i,u) (A ∩ B)) j)
              rw [slice_insert_ne (A ∩ B) hEq]
              exact py.1,
              side_insert_target py.2 at' hxA (g.card _ _ _ px.1)⟩
        · rw [Finset.inter_comm A B] at px py
          obtain ⟨y,hy,x,hx,hy',hx',p₁,p₂⟩ :=
            mismatched g (Ne.symm hEq) hyB hyA hxA py px at'
          rw [Finset.inter_comm B A] at p₁ p₂
          exact ⟨x,hx,y,hy,hx',hy',p₂,p₁⟩
      · exact mismatched g hEq hxA hxB hyB px py bt

private def Sites : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin 3 × Sites d

private instance sitesDecidableEq (d : ℕ) : DecidableEq (Sites d) := by
  induction d with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ d ih => exact instDecidableEqProd

private instance sitesFintype (d : ℕ) : Fintype (Sites d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih => exact inferInstanceAs (Fintype (Fin 3 × Sites d))

private theorem card_sites (d : ℕ) : Fintype.card (Sites d) = 3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Fin 3 × Sites d) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,Nat.mul_comm]

private theorem menus_sites (d : ℕ) :
    ∃ h P, h + 1 = 2^d ∧ @Good (Sites d) (sitesDecidableEq d) h P := by
  induction d with
  | zero =>
    refine ⟨0,fun _ _ D => D = ∅,rfl,?_,?_,?_,?_,?_⟩
    · simp_all
    · simp_all
    · simp
    · simp_all
    · rintro A B ⟨⟨⟩,hxA,hxB,_⟩ ⟨⟨⟩,hyB,hyA,_⟩
      exact (hxB hyB).elim
  | succ d ih =>
    obtain ⟨h,P,hr,hP⟩ := ih
    refine ⟨2*h+1,Lift h P,?_,good_lift hP⟩
    rw [pow_succ,← hr]
    omega

theorem discrete (d : ℕ) :
    ∃ R : Finset (Fin (3^d)) → Finset (Fin (3^d)) → Finset (Fin (3^d)),
      (∀ A B, R A B = R B A) ∧ (∀ A B, (R A B).card ≤ 2^d) ∧
      (∀ A B, A.Nonempty → (R A B ∩ A).Nonempty) ∧ Truthful R := by
  classical
  obtain ⟨h,P,hh,hP⟩ := menus_sites d
  obtain ⟨R,hs,hc,hp,ht⟩ := exists_rule hP
  let e : Sites d ≃ Fin (3^d) := (Fintype.equivFin _).trans (finCongr (card_sites d))
  let q := e.symm.toEmbedding
  let r := e.toEmbedding
  have map_inter {S T : Finset (Sites d)} : (S ∩ T).map r = S.map r ∩ T.map r :=
    Finset.map_inter _ _
  have map_inv (S : Finset (Fin (3^d))) : (S.map q).map r = S := by
    ext x
    simp [q,r]
  let R' := fun (A B : Finset (Fin (3^d))) => (R (A.map q) (B.map q)).map r
  refine ⟨R',fun A B => congrArg (Finset.map r) (hs _ _),?_,?_,?_⟩
  · intro A B
    simp only [R',Finset.card_map,← hh]
    exact hc _ _
  · intro A B hA
    have hq : (A.map q).Nonempty := hA.map
    have h : ((R (A.map q) (B.map q) ∩ A.map q).map r).Nonempty := (hp _ _ hq).map
    rwa [map_inter,map_inv] at h
  · intro A B X
    have he (S : Finset (Sites d)) : (S ∩ A.map q).map r = S.map r ∩ A := by rw [map_inter,map_inv]
    have h := ht (A.map q) (B.map q) (X.map q)
    unfold Truthful at ht
    simpa only [R',← he,Finset.card_map] using h

end CakeTernary

namespace CakeIntervals
open Set MeasureTheory ENNReal


private noncomputable def width (n : ℕ) : ℝ := 1 / n
private def base (n : ℕ) : Set ℝ := Ico 0 (width n)
private noncomputable def shift {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / n

private noncomputable def fiber {n : ℕ} (A : Set ℝ) (t : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => t + shift i ∈ A)

@[simp] private theorem mem_fiber {n : ℕ} {A : Set ℝ} {t : ℝ} {i : Fin n} :
    i ∈ fiber A t ↔ t + shift i ∈ A := by classical simp [fiber]

private def cell {n : ℕ} (J : ℝ → Finset (Fin n)) (i : Fin n) : Set ℝ :=
  {t | i ∈ J t}

private def assemble {n : ℕ} (J : ℝ → Finset (Fin n)) : Set ℝ :=
  ⋃ i : Fin n, (fun x : ℝ => x - shift i) ⁻¹' (cell J i ∩ base n)

private theorem mem_assemble {n : ℕ} {J : ℝ → Finset (Fin n)} {x : ℝ} :
    x ∈ assemble J ↔ ∃ i, i ∈ J (x - shift i) ∧ x - shift i ∈ base n := by
  simp [assemble,cell]

private theorem base_measurable (n : ℕ) : MeasurableSet (base n) := measurableSet_Ico

private theorem measurable_cell_fiber {n : ℕ} {A : Set ℝ} (hm : MeasurableSet A) (i : Fin n) :
    MeasurableSet (cell (fiber A) i) := by
  have he : cell (fiber A) i = (fun t => t + shift i) ⁻¹' A := by ext t; simp [cell]
  rw [he]
  exact hm.preimage (by fun_prop)

private theorem measurable_fiber_eq {n : ℕ} {A : Set ℝ} (hm : MeasurableSet A)
    (S : Finset (Fin n)) : MeasurableSet {t : ℝ | fiber A t = S} := by
  classical
  let f (i : Fin n) : Set ℝ := if i ∈ S then cell (fiber A) i else (cell (fiber A) i)ᶜ
  have he : {t : ℝ | fiber A t = S} = ⋂ i, f i := by
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · have hi' : i ∈ fiber A t := h.symm ▸ hi
        simpa [f,cell,hi] using hi'
      · have hi' : i ∉ fiber A t := h.symm ▸ hi
        simpa [f,cell,hi] using hi'
    · intro h
      ext i
      specialize h i
      by_cases hi : i ∈ S <;> simpa [f,cell,hi] using h
  rw [he]
  apply MeasurableSet.iInter
  intro i
  unfold f
  split
  · exact measurable_cell_fiber hm i
  · exact (measurable_cell_fiber hm i).compl

private noncomputable def selections {n : ℕ} (R : Finset (Fin n) → Finset (Fin n) → Finset (Fin n))
    (A B : Set ℝ) (t : ℝ) : Finset (Fin n) := R (fiber A t) (fiber B t)

private theorem measurable_cell_select {n : ℕ}
    (R : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (i : Fin n) :
    MeasurableSet (cell (selections R A B) i) := by
  classical
  let f (S T : Finset (Fin n)) : Set ℝ :=
    if i ∈ R S T then {t | fiber A t = S} ∩ {t | fiber B t = T} else ∅
  have he : cell (selections R A B) i = ⋃ S, ⋃ T, f S T := by
    ext t
    simp only [cell,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨fiber A t,fiber B t,by simpa [f,selections] using h⟩
    · rintro ⟨S,T,h⟩
      by_cases hi : i ∈ R S T
      · have h' : fiber A t = S ∧ fiber B t = T := by simpa [f,hi] using h
        simpa [selections,h'.1,h'.2] using hi
      · simp [f,hi] at h
  rw [he]
  apply MeasurableSet.iUnion
  intro S
  apply MeasurableSet.iUnion
  intro T
  unfold f
  split
  · exact (measurable_fiber_eq hA S).inter (measurable_fiber_eq hB T)
  · exact MeasurableSet.empty

private theorem measurable_cell_inter {n : ℕ} {J K : ℝ → Finset (Fin n)}
    (hJ : ∀ i, MeasurableSet (cell J i)) (hK : ∀ i, MeasurableSet (cell K i)) (i : Fin n) :
    MeasurableSet (cell (fun t => J t ∩ K t) i) := by
  have he : cell (fun t => J t ∩ K t) i = cell J i ∩ cell K i := by ext t; simp [cell]
  rw [he]
  exact (hJ i).inter (hK i)

private theorem assemble_inter {n : ℕ} (J : ℝ → Finset (Fin n)) (A : Set ℝ) :
    assemble J ∩ A = assemble (fun t => J t ∩ fiber A t) := by
  ext x
  simp only [mem_inter_iff,mem_assemble,Finset.mem_inter,mem_fiber,sub_add_cancel]
  aesop

private theorem width_pos {n : ℕ} (hn : 0 < n) : 0 < width n :=
  div_pos one_pos (Nat.cast_pos.mpr hn)

private theorem zero_le_shift {n : ℕ} (i : Fin n) : 0 ≤ shift i := by
  unfold shift
  positivity

private theorem shift_plus_width_le {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shift i + width n ≤ 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold shift width
  rw [← add_div,div_le_iff₀ hn',one_mul]
  exact hi

private theorem assemble_subset {n : ℕ} (hn : 0 < n) (J : ℝ → Finset (Fin n)) :
    assemble J ⊆ Ico 0 1 := by
  intro x hx
  obtain ⟨i,hi,ht⟩ := mem_assemble.mp hx
  have h0 := zero_le_shift i
  have h1 := shift_plus_width_le hn i
  change 0 ≤ x - shift i ∧ x - shift i < width n at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem slot_disjoint {n : ℕ} (hn : 0 < n) : Pairwise fun i j : Fin n =>
    Disjoint ((fun x : ℝ => x - shift i) ⁻¹' base n)
      ((fun x : ℝ => x - shift j) ⁻¹' base n) := by
  intro i j hij
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ord (i j : Fin n) (hij : i < j) : shift i + width n ≤ shift j := by
    have he : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    simp only [shift,width,← add_div,div_le_div_iff_of_pos_right hn']
    exact he
  apply Set.disjoint_left.mpr
  intro x hx hy
  change 0 ≤ x - shift i ∧ x - shift i < width n at hx
  change 0 ≤ x - shift j ∧ x - shift j < width n at hy
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [ord i j h,hx.2,hy.1]
  · linarith [ord j i h,hy.2,hx.1]

private theorem cover_slot {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∃ i : Fin n, x - shift i ∈ base n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1 hn'.le
  have hlt : x * (n : ℝ) < n := by nlinarith [hx.2]
  let i : Fin n := ⟨⌊x * (n : ℝ)⌋₊, (Nat.floor_lt h0).mpr hlt⟩
  refine ⟨i,?_⟩
  change 0 ≤ x - shift i ∧ x - shift i < width n
  have h1 : shift i ≤ x := (div_le_iff₀ hn').mpr (Nat.floor_le h0)
  have h2 : x < shift i + width n := by
    unfold shift width
    rw [← add_div,lt_div_iff₀ hn']
    exact Nat.lt_floor_add_one _
  exact ⟨by linarith,by linarith⟩

private theorem assemble_fiber {n : ℕ} (hn : 0 < n) (A : Set ℝ) :
    assemble (@fiber n A) = A ∩ Ico 0 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨?_,assemble_subset hn _ hx⟩
    obtain ⟨i,hi,ht⟩ := mem_assemble.mp hx
    simpa using hi
  · rintro ⟨hx,h0⟩
    obtain ⟨i,hi⟩ := cover_slot hn h0
    exact mem_assemble.mpr ⟨i,by simpa,hi⟩

private theorem card_eq_sum {n : ℕ} (J : ℝ → Finset (Fin n)) (t : ℝ) :
    ((J t).card : ℝ≥0∞) = ∑ i, (cell J i).indicator (1 : ℝ → ℝ≥0∞) t := by
  classical
  have hf : Finset.univ.filter (fun i => i ∈ J t) = J t := by ext i; simp
  calc
    ((J t).card : ℝ≥0∞) = ∑ i : Fin n, (if i ∈ J t then 1 else 0) := by
      rw [Finset.sum_boole,hf]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ J t <;> simp [cell,hi]

private theorem measurable_card {n : ℕ} {J : ℝ → Finset (Fin n)}
    (hm : ∀ i, MeasurableSet (cell J i)) : Measurable (fun t => ((J t).card : ℝ≥0∞)) := by
  simp_rw [card_eq_sum J]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hm i))

private theorem volume_assemble {n : ℕ} (hn : 0 < n) {J : ℝ → Finset (Fin n)}
    (hm : ∀ i, MeasurableSet (cell J i)) :
    volume (assemble J) = ∫⁻ t in base n, ((J t).card : ℝ≥0∞) := by
  classical
  have hp : Pairwise (Function.onFun Disjoint
      (fun i : Fin n => (fun x : ℝ => x - shift i) ⁻¹' (cell J i ∩ base n))) := by
    intro i j hij
    exact (slot_disjoint hn hij).mono (Set.preimage_mono Set.inter_subset_right)
      (Set.preimage_mono Set.inter_subset_right)
  unfold assemble
  rw [measure_iUnion hp (fun i => ((hm i).inter (base_measurable n)).preimage (by fun_prop)),tsum_fintype]
  simp_rw [card_eq_sum J]
  let f (i : Fin n) : ℝ → ℝ≥0∞ := (cell J i).indicator 1
  change _ = ∫⁻ t in base n, ∑ i, f i t
  rw [lintegral_finsetSum _ (f := f) (fun i _ => measurable_const.indicator (hm i))]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ∫⁻ t in base n, (cell J i).indicator (1 : ℝ → ℝ≥0∞) t
  rw [lintegral_indicator_one (hm i),Measure.restrict_apply (hm i)]
  exact (measurePreserving_sub_right volume (shift i)).measure_preimage
    (((hm i).inter (base_measurable n)).nullMeasurableSet)


open OMA.S_mo_373657 (InU)

private theorem inU_measurable {A : Set ℝ} (hA : InU A) : MeasurableSet A := by
  obtain ⟨m,a,b,_,_,rfl⟩ := hA
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

private theorem positive_clipped {A : Set ℝ} (hA : InU A) : 0 < volume (A ∩ Ico 0 1) := by
  obtain ⟨m,a,b,hm,hb,rfl⟩ := hA
  let i : Fin m := ⟨0,hm⟩
  have hs : Ioo (a i) (b i) ⊆ (⋃ j, Icc (a j) (b j)) ∩ Ico 0 1 := by
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨i,hx.1.le,hx.2.le⟩, (hb i).1.trans hx.1.le, hx.2.trans_le (hb i).2.2⟩
  have h : 0 < volume (Ioo (a i) (b i)) := by
    rw [Real.volume_Ioo,ENNReal.ofReal_pos]
    exact sub_pos.mpr (hb i).2.1
  exact h.trans_le (measure_mono hs)

private theorem plateau_Icc {a b l u x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (ha : a ∉ Ioo l u) (hb : b ∉ Ioo l u) : x ∈ Icc a b ↔ y ∈ Icc a b := by
  have h1 : a ≤ l ∨ u ≤ a := by
    by_contra! hh
    exact ha ⟨hh.1,hh.2⟩
  have h2 : b ≤ l ∨ u ≤ b := by
    by_contra! hh
    exact hb ⟨hh.1,hh.2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [mem_Icc] at * <;> constructor <;> rintro ⟨_,_⟩ <;>
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem plateau_Ico {a b l u x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (ha : a ∉ Ioo l u) (hb : b ∉ Ioo l u) : x ∈ Ico a b ↔ y ∈ Ico a b := by
  have h1 : a ≤ l ∨ u ≤ a := by
    by_contra! hh
    exact ha ⟨hh.1,hh.2⟩
  have h2 : b ≤ l ∨ u ≤ b := by
    by_contra! hh
    exact hb ⟨hh.1,hh.2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [mem_Ico] at * <;> constructor <;> rintro ⟨_,_⟩ <;>
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private def stable (E : Finset ℝ) (S : Set ℝ) : Prop :=
  ∀ l u : ℝ, (∀ z ∈ E, z ∉ Ioo l u) → ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ∈ S ↔ y ∈ S

private theorem bounding_cuts {E : Finset ℝ} (h0 : 0 ∈ E) (h1 : 1 ∈ E) {x : ℝ}
    (hx : x ∈ Ico 0 1) (hxE : x ∉ E) :
    ∃ a ∈ E, ∃ b ∈ E, 0 ≤ a ∧ b ≤ 1 ∧ x ∈ Ioo a b ∧ ∀ z ∈ E, z ∉ Ioo a b := by
  classical
  let L := E.filter fun z => z < x
  let U := E.filter fun z => x < z
  have h0L : 0 ∈ L := Finset.mem_filter.mpr ⟨h0, hx.1.lt_of_ne (fun H => hxE (H ▸ h0))⟩
  have h1U : 1 ∈ U := Finset.mem_filter.mpr ⟨h1,hx.2⟩
  let a := L.max' ⟨0,h0L⟩
  let b := U.min' ⟨1,h1U⟩
  have ha : a ∈ L := Finset.max'_mem _ _
  have hb : b ∈ U := Finset.min'_mem _ _
  refine ⟨a,(Finset.mem_filter.mp ha).1,b,(Finset.mem_filter.mp hb).1,
    Finset.le_max' _ _ h0L,Finset.min'_le _ _ h1U,
    ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩,?_⟩
  intro z hz hzab
  by_cases h : z < x
  · exact hzab.1.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,h⟩))
  · have hz' : x < z := (le_of_not_gt h).lt_of_ne (fun e => hxE (e ▸ hz))
    exact hzab.2.not_ge (Finset.min'_le U z (Finset.mem_filter.mpr ⟨hz,hz'⟩))

private theorem round_of_stable {E : Finset ℝ} {S : Set ℝ} (h0 : 0 ∈ E) (h1 : 1 ∈ E)
    (hs : stable E S) (hsub : S ⊆ Ico 0 1) (hpos : 0 < volume S) :
    ∃ T, InU T ∧ T =ᵐ[volume] S := by
  classical
  let P : Finset (ℝ × ℝ) := (E.product E).filter fun p =>
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ Ioo p.1 p.2 ⊆ S
  let T : Set ℝ := ⋃ p : ↥P, Icc p.val.1 p.val.2
  have memP {p : ℝ × ℝ} (hp : p ∈ P) :
      (p.1 ∈ E ∧ p.2 ∈ E) ∧ 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ Ioo p.1 p.2 ⊆ S := by
    simpa [P] using hp
  have hae : T =ᵐ[volume] S := by
    have hE : ∀ᵐ x ∂volume, x ∉ (E : Set ℝ) := ae_iff.mpr (by
      simpa using E.finite_toSet.measure_zero volume)
    filter_upwards [hE] with x hx
    apply propext
    change x ∈ T ↔ x ∈ S
    constructor
    · intro hT
      obtain ⟨p,hp⟩ := mem_iUnion.mp hT
      obtain ⟨⟨ha,hb⟩,_,_,_,hopen⟩ := memP p.property
      exact hopen ⟨hp.1.lt_of_ne (fun h => hx (h ▸ ha)),hp.2.lt_of_ne (fun h => hx (h.symm ▸ hb))⟩
    · intro hS
      obtain ⟨a,ha,b,hb,h0a,hb1,hxab,hgap⟩ := bounding_cuts h0 h1 (hsub hS) hx
      have hp : (a,b) ∈ P := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h0a,hxab.1.trans hxab.2,hb1,?_⟩
        exact fun y hy => (hs a b hgap x hxab y hy).mp hS
      exact mem_iUnion.mpr ⟨⟨(a,b),hp⟩,hxab.1.le,hxab.2.le⟩
  have hTpos : 0 < volume T := (measure_congr hae).symm ▸ hpos
  have hP : P.Nonempty := by
    by_contra hp
    have e : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    have hT : T = ∅ := by simp [T,e]
    simp [hT] at hTpos
  let e : Fin P.card ≃ ↥P := P.equivFin.symm
  refine ⟨T,⟨P.card,(fun i => (e i).val.1),(fun i => (e i).val.2),Finset.card_pos.mpr hP,?_,?_⟩,hae⟩
  · intro i
    obtain ⟨_,h0,hlt,h1,_⟩ := memP (e i).property
    exact ⟨h0,hlt,h1⟩
  · ext x
    simp only [T,Set.mem_iUnion]
    exact ⟨fun ⟨p,hp⟩ => ⟨e.symm p,by simpa using hp⟩,fun ⟨i,hi⟩ => ⟨e i,hi⟩⟩

private theorem raw_stable {n : ℕ} (R : Finset (Fin n) → Finset (Fin n) → Finset (Fin n))
    {A B : Set ℝ} (hA : InU A) (hB : InU B) :
    ∃ E, 0 ∈ E ∧ 1 ∈ E ∧ stable E (assemble (selections R A B)) := by
  classical
  obtain ⟨p,a,b,_,_,rfl⟩ := hA
  obtain ⟨q,c,d,_,_,rfl⟩ := hB
  let E : Finset ℝ := insert 0 (insert 1 (Finset.univ.biUnion fun i : Fin n =>
    insert (shift i) (insert (shift i + width n) (Finset.univ.biUnion fun j : Fin n =>
      (Finset.univ.image fun u : Fin p => a u + shift i - shift j) ∪
      (Finset.univ.image fun u : Fin p => b u + shift i - shift j) ∪
      (Finset.univ.image fun u : Fin q => c u + shift i - shift j) ∪
      (Finset.univ.image fun u : Fin q => d u + shift i - shift j)))))
  refine ⟨E,by simp [E],by simp [E],?_⟩
  intro l u hgap x hx y hy
  have step (i : Fin n) : x - shift i ∈ base n ↔ y - shift i ∈ base n := by
    have ha : shift i ∈ E := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
    have hb : shift i + width n ∈ E := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have he : ∀ z : ℝ, z - shift i ∈ base n ↔ z ∈ Ico (shift i) (shift i + width n) := by
      intro z
      change (0 ≤ z - shift i ∧ z - shift i < width n) ↔ (_ ≤ z ∧ z < _)
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [he,he]
    exact plateau_Ico hx hy (hgap _ ha) (hgap _ hb)
  have addE (i j : Fin n) {t : ℝ}
      (ht : (∃ z, t = a z + shift i - shift j) ∨ (∃ z, t = b z + shift i - shift j) ∨
        (∃ z, t = c z + shift i - shift j) ∨ (∃ z, t = d z + shift i - shift j)) : t ∈ E := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    rcases ht with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> tauto
  have compare (i j : Fin n) (s t : ℝ) (hs : s + shift i - shift j ∈ E)
      (ht : t + shift i - shift j ∈ E) :
      x - shift i + shift j ∈ Icc s t ↔ y - shift i + shift j ∈ Icc s t := by
    have he (z : ℝ) : z - shift i + shift j ∈ Icc s t ↔
        z ∈ Icc (s + shift i - shift j) (t + shift i - shift j) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [he,he]
    exact plateau_Icc hx hy (hgap _ hs) (hgap _ ht)
  have eA (i : Fin n) : fiber (n := n) (⋃ v, Icc (a v) (b v)) (x - shift i) =
      fiber (n := n) (⋃ v, Icc (a v) (b v)) (y - shift i) := by
    ext j
    simp only [mem_fiber,mem_iUnion]
    exact exists_congr fun z => compare i j (a z) (b z) (addE i j (Or.inl ⟨z,rfl⟩))
      (addE i j (Or.inr (Or.inl ⟨z,rfl⟩)))
  have eB (i : Fin n) : fiber (n := n) (⋃ v, Icc (c v) (d v)) (x - shift i) =
      fiber (n := n) (⋃ v, Icc (c v) (d v)) (y - shift i) := by
    ext j
    simp only [mem_fiber,mem_iUnion]
    exact exists_congr fun z => compare i j (c z) (d z) (addE i j (Or.inr (Or.inr (Or.inl ⟨z,rfl⟩))))
      (addE i j (Or.inr (Or.inr (Or.inr ⟨z,rfl⟩))))
  rw [mem_assemble,mem_assemble]
  apply exists_congr
  intro i
  rw [step i]
  simp only [selections,eA i,eB i]

private theorem cast_count_le {a b : ℕ} (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by
  rw [← ENNReal.coe_natCast a,← ENNReal.coe_natCast b,ENNReal.coe_le_coe]
  exact_mod_cast h

private theorem volume_small {n k : ℕ} (hn : 0 < n)
    {J : ℝ → Finset (Fin n)} (hm : ∀ i, MeasurableSet (cell J i))
    (hk : ∀ t, (J t).card ≤ k) : volume (assemble J) ≤ ENNReal.ofReal ((k : ℝ) * width n) := by
  rw [volume_assemble hn hm,ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast]
  calc
    (∫⁻ t in base n, ((J t).card : ℝ≥0∞)) ≤ ∫⁻ _ in base n, (k : ℝ≥0∞) :=
      lintegral_mono (fun t => cast_count_le (hk t))
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (width n) := by
      rw [setLIntegral_const,base,Real.volume_Ico,sub_zero]

private theorem volume_service {n : ℕ} (hn : 0 < n) {A : Set ℝ} (hA : InU A)
    {J : ℝ → Finset (Fin n)} (hm : ∀ i, MeasurableSet (cell J i))
    (hp : ∀ t, (fiber (n := n) A t).Nonempty → (J t).Nonempty) : 0 < volume (assemble J) := by
  have point (t : ℝ) : ((fiber (n := n) A t).card : ℝ≥0∞) ≤ (n : ℝ≥0∞) * ((J t).card : ℝ≥0∞) := by
    by_cases ht : (fiber (n := n) A t).Nonempty
    · have h1 : 1 ≤ (J t).card := Finset.card_pos.mpr (hp t ht)
      have hm : (fiber (n := n) A t).card ≤ n := (Finset.card_le_univ _).trans (by simp)
      have h : (fiber (n := n) A t).card ≤ n * (J t).card := by
        calc
          (fiber (n := n) A t).card ≤ n := hm
          _ = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (J t).card := Nat.mul_le_mul_left n h1
      rw [← Nat.cast_mul]
      exact cast_count_le h
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  have he := lintegral_mono (μ := volume.restrict (base n)) point
  rw [lintegral_const_mul _ (measurable_card hm),← volume_assemble hn hm,
    ← volume_assemble hn (measurable_cell_fiber (inU_measurable hA)),assemble_fiber hn] at he
  by_contra hzero
  simp [le_antisymm (le_of_not_gt hzero) (zero_le)] at he
  exact (not_lt_of_ge he.le) (positive_clipped hA)

private noncomputable def regular (S : Set ℝ) : Set ℝ := by
  classical
  exact if h : ∃ T, InU T ∧ T =ᵐ[volume] S then Classical.choose h else S

private theorem regular_good {S : Set ℝ} (h : ∃ T, InU T ∧ T =ᵐ[volume] S) :
    InU (regular S) ∧ regular S =ᵐ[volume] S := by
  classical
  simpa only [regular,dif_pos h] using Classical.choose_spec h

/-- Run a finite approval rule independently on the equal-width offset fibers.
Rounding changes only a finite set of endpoints and is a function of the raw
outcome, so it preserves both utilities and anonymity. -/
theorem transfer {n k : ℕ} (hn : 0 < n) (hk : (k : ℝ) * width n < 0.0001)
    (R : Finset (Fin n) → Finset (Fin n) → Finset (Fin n))
    (hs : ∀ A B, R A B = R B A) (hc : ∀ A B, (R A B).card ≤ k)
    (hp : ∀ A B, A.Nonempty → (R A B ∩ A).Nonempty)
    (ht : ∀ A B X, (R X B ∩ A).card ≤ (R A B ∩ A).card) :
    ∃ f : Set ℝ → Set ℝ → Set ℝ,
      (∀ A B, InU A → InU B → InU (f A B)) ∧
      ∀ A B, InU A → InU B →
        f A B = f B A ∧ volume (f A B) < ENNReal.ofReal 0.0001 ∧
        0 < volume (f A B ∩ A) ∧
        ∀ X, InU X → volume (f X B ∩ A) ≤ volume (f A B ∩ A) := by
  let F := fun A B => assemble (selections R A B)
  have hF {A B : Set ℝ} (hA : InU A) (hB : InU B) :
      ∀ i, MeasurableSet (cell (selections R A B) i) :=
    measurable_cell_select R (inU_measurable hA) (inU_measurable hB)
  have hI {A X B : Set ℝ} (hA : InU A) (hX : InU X) (hB : InU B) :
      ∀ i, MeasurableSet (cell (fun t => selections R X B t ∩ fiber A t) i) :=
    measurable_cell_inter (hF hX hB) (measurable_cell_fiber (inU_measurable hA))
  have serv {A B : Set ℝ} (hA : InU A) (hB : InU B) : 0 < volume (F A B ∩ A) := by
    dsimp only [F]
    rw [assemble_inter]
    exact volume_service hn hA (hI hA hA hB) (fun t => hp _ _)
  have reg {A B : Set ℝ} (hA : InU A) (hB : InU B) :
      InU (regular (F A B)) ∧ regular (F A B) =ᵐ[volume] F A B := by
    obtain ⟨E,hE0,hE1,hEs⟩ := raw_stable R hA hB
    have hpos := (serv hA hB).trans_le (measure_mono Set.inter_subset_left)
    exact regular_good (round_of_stable hE0 hE1 hEs (assemble_subset hn _) hpos)
  have agree {A X B : Set ℝ} (hX : InU X) (hB : InU B) :
      volume (regular (F X B) ∩ A) = volume (F X B ∩ A) :=
    measure_congr (ae_eq_set_inter (reg hX hB).2 Filter.EventuallyEq.rfl)
  refine ⟨fun A B => regular (F A B),fun A B hA hB => (reg hA hB).1,?_⟩
  intro A B hA hB
  refine ⟨?_,?_,?_,?_⟩
  · apply congrArg regular
    apply congrArg assemble
    funext t
    exact hs _ _
  · rw [measure_congr (reg hA hB).2]
    exact (volume_small hn (hF hA hB) (fun _ => hc _ _)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hk)
  · rw [agree hA hB]
    exact serv hA hB
  · intro X hX
    rw [agree hX hB,agree hA hB]
    dsimp only [F]
    rw [assemble_inter,assemble_inter,volume_assemble hn (hI hA hX hB),
      volume_assemble hn (hI hA hA hB)]
    exact lintegral_mono (fun t => cast_count_le (ht (fiber A t) (fiber B t) (fiber X t)))

theorem solution : type_of% @OMA.S_mo_373657.main := by
  obtain ⟨R,hs,hc,hp,ht⟩ := CakeTernary.discrete 24
  exact transfer (n := 3^24) (k := 2^24) (by positivity) (by norm_num [width]) R hs hc hp ht

end CakeIntervals

theorem OMA.solution : type_of% @OMA.S_mo_373657.main := by
  exact CakeIntervals.solution
