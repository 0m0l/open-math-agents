import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset

-- Credit: @broniu155
/-!
Only 42 of the 111 columns need be retained: the support, the eleven
exterior points of heavy lines 4 and 5, and the twelve exterior points
of heavy lines 0 and 1. For line 2 we require only six DISTINCT
individually admissible columns, with no mutual compatibility test.

Exactly four triples miss both heavy support sets 4,5. They occupy six,
seven or eight points. The remaining finite exclusions split by that
invariant. No external computation is used by the Lean proof.
-/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

private lemma meet
    (M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool)
    (D : Fin 19 → Finset (Fin 6))
    (pairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      M (.inr (.inr c)) (.inl p) = true).card = 1)
    (columns : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p)
    (u v : Fin 19) (hne : u ≠ v) :
    let T := fun p => univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
    (T u ∩ T v).card = if Disjoint (D u) (D v) then 1 else 0 := by
  intro T
  obtain ⟨l,⟨hu,hv⟩,only⟩ := pairs (.inl u) (.inl v) (by simpa using hne)
  split
  next dis =>
    rcases l with a | b | c
    · exfalso
      rw [← columns, ← columns] at dis
      exact disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ a,hu⟩) (mem_filter.mpr ⟨mem_univ a,hv⟩)
    · apply card_eq_one_iff_existsUnique.mpr
      refine ⟨b, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩, ?_⟩
      intro y hy
      obtain ⟨h,k⟩ := mem_inter.mp hy
      have e := only (.inr (.inl y)) ⟨(mem_filter.mp h).2,(mem_filter.mp k).2⟩
      exact Sum.inl.inj (Sum.inr.inj e)
    · obtain ⟨p,_,uniq⟩ := card_eq_one_iff_existsUnique.mp (one c)
      exact (hne ((uniq u (mem_filter.mpr ⟨mem_univ _,hu⟩)).trans
        (uniq v (mem_filter.mpr ⟨mem_univ _,hv⟩)).symm)).elim
  next overlap =>
    rw [← columns, ← columns] at overlap
    obtain ⟨a,h,k⟩ := not_disjoint_iff.mp overlap
    have e := only (.inl a) ⟨(mem_filter.mp h).2,(mem_filter.mp k).2⟩
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨m,n⟩ := mem_inter.mp hb
    have e' := only (.inr (.inl b)) ⟨(mem_filter.mp m).2,(mem_filter.mp n).2⟩
    cases e.trans e'.symm

private lemma size_inter (T : Fin 19 → Finset (Fin 37)) (G : Finset (Fin 19))
    (dis : (G : Set (Fin 19)).PairwiseDisjoint T) (U : Finset (Fin 37)) :
    (G.biUnion T ∩ U).card = ∑ p ∈ G, (T p ∩ U).card := by
  rw [biUnion_inter]
  apply card_biUnion
  intro i hi j hj ne
  exact (dis hi hj ne).mono inter_subset_left inter_subset_left

private lemma packed (Y : Fin 37 → Finset (Fin 19))
    (tri : ∀ b, (Y b).card = 3)
    (lin : ∀ i j, i ≠ j → (Y i ∩ Y j).card ≤ 1) (F : Finset (Fin 37)) :
    7 * F.card ≤ 2 * (F.biUnion Y).card + F.card * F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have le : (Y i ∩ s.biUnion Y).card ≤ s.card := by
      rw [inter_biUnion]
      apply (card_biUnion_le).trans
      have e := sum_le_sum (s := s) (f := fun j => (Y i ∩ Y j).card)
        (g := fun _ => 1) (fun j hj => lin i j (fun x => h (x.symm ▸ hj)))
      simpa using e
    have e := card_union_add_card_inter (Y i) (s.biUnion Y)
    rw [tri] at e
    rw [card_insert_of_notMem h, biUnion_insert]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

set_option maxHeartbeats 450000 in
private lemma footprint
    (M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool)
    (pairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (central : ∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) :
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let T (p : Fin 19) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
  (∀ p, (T p).card + 2*(D p).card = 9) →
  (∀ p, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) →
  let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
    ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
  let U := univ.filter fun p => ¬ Disjoint (T p) F
  F.card = 4 ∧ 6 ≤ U.card ∧ U.card ≤ 8 := by
  intro D T deg columns F U
  let G (i : Fin 2) := if i = 0 then ({1,3,5,7,17} : Finset (Fin 19)) else {2,4,6,8,18}
  let W := ({9,10,11,12,13,14,15,16} : Finset (Fin 19))
  have sep : ∀ i j, i ≠ j → Disjoint (G i) (G j) := by decide
  have dense : ∀ i, ∀ p ∈ G i, ∀ q ∈ G i, p ≠ q → ¬Disjoint (D p) (D q) := by decide
  have counts : ∀ i, ∑ p ∈ G i, (9 - 2 * (D p).card) = 27 := by decide
  have both : ∀ i j, i ≠ j → ∑ p ∈ G i, ∑ q ∈ G j,
      (if Disjoint (D q) (D p) then 1 else 0 : ℕ) = 21 := by decide
  let A := fun i => (G i).biUnion T
  have two (p q : Fin 19) (ne : p ≠ q) :
      (T p ∩ T q).card = if Disjoint (D p) (D q) then 1 else 0 :=
    meet M D pairs one columns p q ne
  have within (i) : (G i : Set (Fin 19)).PairwiseDisjoint T := by
    intro p hp q hq ne
    have h := two p q ne
    rw [if_neg (dense i p hp q hq ne)] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
  have total (i) : (A i).card = 27 := by
    refine (card_biUnion (within i)).trans (Eq.trans ?_ (counts i))
    refine sum_congr rfl ?_
    intro p _
    have hp : (T p).card + 2*(D p).card = 9 := deg p
    omega
  have shared (i j) (ne : i ≠ j) : (A i ∩ A j).card = 21 := by
    refine (size_inter T (G i) (within i) (A j)).trans (Eq.trans ?_ (both i j ne))
    refine sum_congr rfl ?_
    intro p hp
    rw [inter_comm, show A j = (G j).biUnion T from rfl, size_inter T _ (within j)]
    refine sum_congr rfl ?_
    intro q hq
    exact two q p (fun e => disjoint_left.mp (sep i j ne) hp (e ▸ hq))
  have four : F.card = 4 := by
    change (univ \ (A 0 ∪ A 1)).card = 4
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have k := card_union_add_card_inter (A 0) (A 1)
    rw [total,total,shared 0 1 (by decide)] at k
    omega
  have excl (p : Fin 19) (hp : p ∈ U) : p ∉ G 0 ∧ p ∉ G 1 := by
    obtain ⟨b,h,j⟩ := not_disjoint_iff.mp (mem_filter.mp hp).2
    have no : b ∉ A 0 ∪ A 1 := (mem_sdiff.mp j).2
    exact ⟨fun a => no (mem_union_left _ (mem_biUnion.mpr ⟨p,a,h⟩)),
      fun a => no (mem_union_right _ (mem_biUnion.mpr ⟨p,a,h⟩))⟩
  have sub : U ⊆ W := by
    intro p hp
    have casesP : ∀ q : Fin 19, q ∉ G 0 → q ∉ G 1 → q = 0 ∨ q ∈ W := by decide
    rcases casesP p (excl p hp).1 (excl p hp).2 with eq|ok
    · subst p
      have n := deg 0
      rw [show (D 0).card = 4 by decide] at n
      have zero : 0 ∈ T 0 := mem_filter.mpr ⟨mem_univ _, (central 0).trans (by decide)⟩
      have x : 0 ∈ T 17 := mem_filter.mpr ⟨mem_univ _, (central 17).trans (by decide)⟩
      have sing : T 0 = {0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr zero)
        (by rw [card_singleton]; omega)).symm
      obtain ⟨b,h,j⟩ := not_disjoint_iff.mp (mem_filter.mp hp).2
      rw [sing,mem_singleton] at h
      subst b
      exact ((mem_sdiff.mp j).2 (mem_union_left _ (mem_biUnion.mpr ⟨17,by decide,x⟩))).elim
    exact ok
  let Y := fun b => univ.filter fun p => b ∈ T p
  have tri (b) : (Y b).card = 3 := by
    simpa only [Y,T,mem_filter,mem_univ,true_and] using three b
  have lin (i j) (n : i ≠ j) : (Y i ∩ Y j).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra diff
    obtain ⟨_,_,uniq⟩ := pairs (.inl p) (.inl q) (by simpa using diff)
    simp only [Y,T,mem_inter,mem_filter,mem_univ,true_and] at hp hq
    have e := (uniq (.inr (.inl i)) ⟨hp.1,hq.1⟩).trans
      (uniq (.inr (.inl j)) ⟨hp.2,hq.2⟩).symm
    exact n (Sum.inl.inj (Sum.inr.inj e))
  have eq : F.biUnion Y = U := by
    ext p
    simp only [U,Y,mem_biUnion,mem_filter,mem_univ,true_and,not_disjoint_iff]
    exact ⟨fun ⟨b,x,y⟩ => ⟨b,y,x⟩,fun ⟨b,x,y⟩ => ⟨b,y,x⟩⟩
  have le := packed Y tri lin F
  rw [eq,four] at le
  exact ⟨four,by omega,(card_le_card sub).trans (by decide)⟩

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 23
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  ¬ ∃ (C : P → Finset R) (Y : Fin 6 → Finset R),
    (∀ p, (C p).card = 11) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
    (∀ p, H (C (.inl p)) = D p) ∧
    (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    Function.Injective Y ∧
    (∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1) ∧
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    F.card = 4 ∧ (univ.filter fun p => ¬ Disjoint (T p) F).card = 6

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 23
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  ¬ ∃ (C : P → Finset R) (Y : Fin 6 → Finset R),
    (∀ p, (C p).card = 11) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
    (∀ p, H (C (.inl p)) = D p) ∧
    (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    Function.Injective Y ∧
    (∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1) ∧
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    F.card = 4 ∧ (univ.filter fun p => ¬ Disjoint (T p) F).card = 7

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 23
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  ¬ ∃ (C : P → Finset R) (Y : Fin 6 → Finset R),
    (∀ p, (C p).card = 11) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
    (∀ p, H (C (.inl p)) = D p) ∧
    (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    Function.Injective Y ∧
    (∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1) ∧
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    F.card = 4 ∧ (univ.filter fun p => ¬ Disjoint (T p) F).card = 8

set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro h6 h7 h8 ⟨M,_row,col,_lines,pairs,_heavy,three,one,deg,exterior,columns,extcols,_labels,central,_base⟩
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 23
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  let test (n : ℕ) : Prop :=
    ∃ (C : P → Finset R) (Y : Fin 6 → Finset R),
    (∀ p, (C p).card = 11) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
    (∀ p, H (C (.inl p)) = D p) ∧
    (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    Function.Injective Y ∧
    (∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1) ∧
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    F.card = 4 ∧ (univ.filter fun p => ¬ Disjoint (T p) F).card = n
  let T (p : Fin 19) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
  let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
    ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
  let U := univ.filter fun p => ¬ Disjoint (T p) F
  have facts : F.card = 4 ∧ 6 ≤ U.card ∧ U.card ≤ 8 :=
    footprint M pairs three one central deg columns
  have give : test U.card := by
    let f (q : Fin 23) : Fin 92 := ⟨if q.val < 13 then q.val else q.val+12, by split <;> omega⟩
    let g (i : Fin 6) : Fin 92 := ⟨13+i.val, by omega⟩
    let e : P → Fin 19 ⊕ Fin 92 := Sum.map id f
    let y (i : Fin 6) : Fin 19 ⊕ Fin 92 := .inr (g i)
    have injF : Function.Injective f := by
      intro i j h
      have k := congrArg Fin.val h
      simp only [f] at k
      split_ifs at k <;> omega
    have inj : Function.Injective e := by
      rintro (i|i) (j|j) eq <;> simp [e] at eq ⊢
      · exact congrArg Sum.inl eq
      · exact congrArg Sum.inr (injF eq)
    have different (i p) : y i ≠ e p := by
      rcases p with p|p
      · simp [y,e]
      · have k : g i ≠ f p := by
          intro eq
          have t := congrArg Fin.val eq
          simp only [g,f] at t
          split_ifs at t <;> omega
        simpa [y,e] using k
    let L (p : Fin 19 ⊕ Fin 92) : Finset R := univ.filter fun l => M l p = true
    have both (p q) (ne : p ≠ q) : (L p ∩ L q).card = 1 := by
      apply card_eq_one_iff_existsUnique.mpr
      simpa only [L,mem_inter,mem_filter,mem_univ,true_and] using pairs p q ne
    have hv (p) : H (L p) = univ.filter fun a => M (.inl a) p = true := by
      ext; simp [H,L]
    have bv (p) : B (L p) = univ.filter fun b => M (.inr (.inl b)) p = true := by
      ext; simp [B,L]
    have inB (p : Fin 19) : B (L (e (.inl p))) = T p := bv _
    refine ⟨fun p => L (e p),fun i => L (y i),fun p => col _,fun p q n =>
      both _ _ (fun a => n (inj a)),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p
      rw [hv]
      exact columns p
    · intro q
      rw [hv,bv]
      exact ⟨extcols (f q),exterior (f q)⟩
    · intro b
      simp only [inB,T,mem_filter,mem_univ,true_and]
      exact three b
    · intro c
      simp only [L,mem_filter,mem_univ,true_and]
      exact one c
    · intro p
      simp only [inB,T,mem_filter,mem_univ,true_and,central,decide_eq_true_eq]
    · intro i j eq
      by_contra ne
      have ij : y i ≠ y j := by
        intro same
        have v := congrArg Fin.val (Sum.inr.inj same)
        simp only [g] at v
        omega
      have c := both _ _ ij
      change L (y i) = L (y j) at eq
      rw [eq,inter_self,show (L (y j)).card = 11 from col _] at c
      exact (by decide : (11 : ℕ) ≠ 1) c
    · intro i
      refine ⟨col _,?_,?_,fun p => both _ _ (different i p)⟩
      · rw [hv]
        change (univ.filter fun a => M (.inl a) (.inr (g i)) = true) = _
        rw [extcols]
        have v : ∀ j : Fin 6, (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
          List.replicate (if 4 ≤ a.val then 5 else 6) [a])[13 + j.val]!).toFinset =
            ({2} : Finset (Fin 6)) := by decide
        exact v i
      · rw [bv]
        have k := exterior (g i)
        have v : ∀ j : Fin 6, (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
          List.replicate (if 4 ≤ a.val then 5 else 6) [a])[13 + j.val]!).toFinset =
            ({2} : Finset (Fin 6)) := by decide
        change _ + 2*(([[4,5]] ++ (List.finRange 6).flatMap fun a =>
          List.replicate (if 4 ≤ a.val then 5 else 6) [a])[(g i).val]!).toFinset.card = 4 at k
        rw [v,card_singleton] at k
        exact (show ∀ n : ℕ, n + 2*1 = 4 → n = 2 by intro n; omega) _ k
    · simp only [inB]
      exact ⟨facts.1,rfl⟩
  have casesU : U.card = 6 ∨ U.card = 7 ∨ U.card = 8 := by
    have k := facts.2
    omega
  rcases casesU with v|v|v
  · rw [v] at give
    exact h6 give
  · rw [v] at give
    exact h7 give
  · rw [v] at give
    exact h8 give

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3
