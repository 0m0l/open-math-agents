import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

open Finset

-- Credit: @broniu155
/-
The 16 ordinary support points split into four groups of four according
to the first four heavy lines. After the central triple is removed, each
group meets 24 of the 36 triples and each pair meets 14 in common. Thus
exactly two triples miss any given pair of groups.

Restrict to the six noncentral triples through 18. Each group meets
three of them. Opposite pair multiplicities agree, and the three values
at group zero sum to three with each at most two. This gives either the
simple K4 or a permutation of the multiplicities 0,1,2.

The remaining tasks rule out these two incidence patterns separately.
The order of the one-secant rows plays no role in either task.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-- Opposite pairs of three-subsets of a six-set have equally large
intersections when no point belongs to three of the subsets. -/
private lemma opposite {V A B C D : Finset (Fin 37)}
    (size : V.card = 6) (a : A ⊆ V) (_b : B ⊆ V)
    (c : C ⊆ V) (d : D ⊆ V) (hc : C.card = 3) (hd : D.card = 3)
    (ac : Disjoint (A ∩ B) C) (ad : Disjoint (A ∩ B) D) :
    (A ∩ B).card ≤ (C ∩ D).card := by
  have sub : (A ∩ B) ∪ (C ∪ D) ⊆ V :=
    union_subset (Subset.trans inter_subset_left a) (union_subset c d)
  have lim := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ac,ad⟩)] at lim
  have := card_union_add_card_inter C D
  omega

private lemma order_four (V : Finset (Fin 37)) (F : Fin 4 → Finset (Fin 37))
    (size : V.card = 6) (sub : ∀ i, F i ⊆ V) (three : ∀ i, (F i).card = 3)
    (free : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (F i ∩ F j) (F k))
    (cap : ∀ i j, i ≠ j → (F i ∩ F j).card ≤ 2) :
    let m := fun i j => (F i ∩ F j).card
    m 0 1 = m 2 3 ∧ m 0 2 = m 1 3 ∧ m 0 3 = m 1 2 ∧
      ((m 0 1 = 1 ∧ m 0 2 = 1 ∧ m 0 3 = 1) ∨
       ({m 0 1, m 0 2, m 0 3} : Finset ℕ) = {0,1,2}) := by
  have opp (i j k l : Fin 4) (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) :
      (F i ∩ F j).card = (F k ∩ F l).card := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact le_antisymm
      (opposite size (sub i) (sub j) (sub k) (sub l) (three k) (three l)
        (free i j k a b d) (free i j l a c e))
      (opposite size (sub k) (sub l) (sub i) (sub j) (three i) (three j)
        (free k l i f b.symm c.symm) (free k l j f d.symm e.symm))
  have ab := opp 0 1 2 3 (by decide)
  have ac := opp 0 2 1 3 (by decide)
  have ad := opp 0 3 1 2 (by decide)
  refine ⟨ab,ac,ad,?_⟩
  have pairs (i j k : Fin 4) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
      ((F i ∪ F j) ∩ F k).card = (F i ∩ F k).card + (F j ∩ F k).card := by
    rw [union_inter_distrib_right]
    exact card_union_of_disjoint ((free i k j h.2.1 h.1 h.2.2.symm).mono_right inter_subset_left)
  have low := card_le_card (union_subset (union_subset (sub 0) (sub 1)) (union_subset (sub 2) (sub 3)))
  have a := card_union_add_card_inter (F 0) (F 1)
  have b := card_union_add_card_inter (F 2) (F 3)
  have c := card_union_add_card_inter (F 0 ∪ F 1) (F 2 ∪ F 3)
  have dis : Disjoint ((F 0 ∪ F 1) ∩ F 2) ((F 0 ∪ F 1) ∩ F 3) := by
    rw [union_inter_distrib_right, disjoint_union_left]
    exact ⟨(free 0 2 3 (by decide) (by decide) (by decide)).mono_right inter_subset_right,
      (free 1 2 3 (by decide) (by decide) (by decide)).mono_right inter_subset_right⟩
  rw [inter_union_distrib_left, card_union_of_disjoint dis,
      pairs 0 1 2 (by decide), pairs 0 1 3 (by decide)] at c
  have up := card_le_card (show (F 0 ∩ F 1) ∪ (F 0 ∩ F 2) ∪ (F 0 ∩ F 3) ⊆ F 0 from
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨(free 0 1 3 (by decide) (by decide) (by decide)).mono_right inter_subset_right,
         (free 0 2 3 (by decide) (by decide) (by decide)).mono_right inter_subset_right⟩),
      card_union_of_disjoint ((free 0 1 2 (by decide) (by decide) (by decide)).mono_right inter_subset_right)] at up
  have t0 := three 0
  have t1 := three 1
  have t2 := three 2
  have t3 := three 3
  have s : (F 0 ∩ F 1).card + (F 0 ∩ F 2).card + (F 0 ∩ F 3).card = 3 := by omega
  have classify (x y z : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
      (hs : x+y+z = 3) : (x = 1 ∧ y = 1 ∧ z = 1) ∨ ({x,y,z} : Finset ℕ) = {0,1,2} := by
    by_cases e : x = 1 ∧ y = 1 ∧ z = 1
    · exact Or.inl e
    right
    ext u
    simp only [mem_insert, mem_singleton]
    omega
  exact classify _ _ _ (cap 0 1 (by decide)) (cap 0 2 (by decide)) (cap 0 3 (by decide)) s

/-- Count the triples joining two distinct support points. A common
heavy line excludes all triples. Otherwise there is a unique triple,
since a one-secant cannot take the pair. -/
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

private lemma tricap
    (T : Fin 19 → Finset (Fin 37))
    (three : ∀ b, (univ.filter fun p => b ∈ T p).card = 3)
    (G : Fin 4 → Finset (Fin 19)) (sep : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (outside : ∀ i, 18 ∉ G i)
    (V : Finset (Fin 37)) (sub : V ⊆ T 18) :
    let B := fun i => (G i).biUnion T ∩ V
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (B i ∩ B j) (B k) := by
  intro B i j k ij ik jk
  apply disjoint_left.mpr
  intro b h bk
  obtain ⟨bi,bj⟩ := mem_inter.mp h
  obtain ⟨p,pi,hp⟩ := mem_biUnion.mp (mem_inter.mp bi).1
  obtain ⟨q,qj,hq⟩ := mem_biUnion.mp (mem_inter.mp bj).1
  obtain ⟨r,rk,hr⟩ := mem_biUnion.mp (mem_inter.mp bk).1
  have sep' (i j : Fin 4) (ne : i ≠ j) (p q : Fin 19) (hi : p ∈ G i) (hj : q ∈ G j) :
      p ≠ q := fun e => disjoint_left.mp (sep i j ne) (e ▸ hi) hj
  have diff (i : Fin 4) (p : Fin 19) (h : p ∈ G i) : p ≠ 18 := fun e => outside i (e ▸ h)
  have sz : ({p,q,r,18} : Finset (Fin 19)).card = 4 := by
    simp [sep' i j ij p q pi qj, sep' i k ik p r pi rk, sep' j k jk q r qj rk,
      diff i p pi,diff j q qj,diff k r rk]
  have hsub : ({p,q,r,18} : Finset (Fin 19)) ⊆ univ.filter (fun u => b ∈ T u) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
    exact ⟨hp,hq,hr,sub (mem_inter.mp bk).2⟩
  have l := card_le_card hsub
  rw [three,sz] at l
  omega

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
  let T (p : Fin 19) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
  let G (i : Fin 4) := (([[1,2,9,10],[3,4,11,12],[5,6,13,14],[7,8,15,16]] : List (List (Fin 19)))[i.val]!).toFinset
  let B := fun i => (G i).biUnion T ∩ (T 18).erase 0
  let m := fun i j => (B i ∩ B j).card
  m 0 1 = m 2 3 ∧ m 0 2 = m 1 3 ∧ m 0 3 = m 1 2 ∧
  m 0 1 = 1 ∧ m 0 2 = 1 ∧ m 0 3 = 1

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
  let T (p : Fin 19) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
  let G (i : Fin 4) := (([[1,2,9,10],[3,4,11,12],[5,6,13,14],[7,8,15,16]] : List (List (Fin 19)))[i.val]!).toFinset
  let B := fun i => (G i).biUnion T ∩ (T 18).erase 0
  let m := fun i j => (B i ∩ B j).card
  m 0 1 = m 2 3 ∧ m 0 2 = m 1 3 ∧ m 0 3 = m 1 2 ∧
  ({m 0 1, m 0 2, m 0 3} : Finset ℕ) = {0,1,2}

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro h₁ h₂ ⟨M,row,col,lines,pairs,heavy,three,one,deg,exterior,columns,extcols,_labels,central,base⟩
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let G (i : Fin 4) := (([[1,2,9,10],[3,4,11,12],[5,6,13,14],[7,8,15,16]] : List (List (Fin 19)))[i.val]!).toFinset
  have outside : ∀ i, 18 ∉ G i := by decide
  have sep : ∀ i j, i ≠ j → Disjoint (G i) (G j) := by decide
  have dense : ∀ i, ∀ p ∈ G i, ∀ q ∈ G i, p ≠ q → ¬Disjoint (D p) (D q) := by decide
  have counts : ∀ i, ∑ p ∈ G i, (9 - 2 * (D p).card) = 24 := by decide
  have single : ∀ i, ∑ p ∈ G i, (if Disjoint (D p) (D 18) then 1 else 0 : ℕ) = 3 := by decide
  have both : ∀ i j, i ≠ j → ∑ p ∈ G i, ∑ q ∈ G j,
      (if Disjoint (D q) (D p) then 1 else 0 : ℕ) = 14 := by decide
  have avoid : ∀ i, ∀ p ∈ G i, ¬ (p = 0 ∨ p = 17 ∨ p = 18) := by decide

  let T (p : Fin 19) := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true
  let A := fun i => (G i).biUnion T
  let V := (T 18).erase 0
  let B := fun i => A i ∩ V
  have two (p q : Fin 19) (ne : p ≠ q) :
      (T p ∩ T q).card = if Disjoint (D p) (D q) then 1 else 0 :=
    meet M D pairs one columns p q ne
  have within (i) : (G i : Set (Fin 19)).PairwiseDisjoint T := by
    intro p hp q hq ne
    have h := two p q ne
    rw [if_neg (dense i p hp q hq ne)] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
  have total (i) : (A i).card = 24 := by
    refine (card_biUnion (within i)).trans (Eq.trans ?_ (counts i))
    refine sum_congr rfl ?_
    intro p _
    have hp : (T p).card + 2*(D p).card = 9 := deg p
    omega
  have shared (i j) (ne : i ≠ j) : (A i ∩ A j).card = 14 := by
    refine (size_inter T (G i) (within i) (A j)).trans (Eq.trans ?_ (both i j ne))
    refine sum_congr rfl ?_
    intro p hp
    rw [inter_comm, show A j = (G j).biUnion T from rfl, size_inter T _ (within j)]
    refine sum_congr rfl ?_
    intro q hq
    exact two q p (fun e => disjoint_left.mp (sep i j ne) hp (e ▸ hq))
  have skip (i) : 0 ∉ A i := by
    intro h
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp h
    have hm : M (.inr (.inl 0)) (.inl p) = true := (mem_filter.mp ht).2
    rw [central] at hm
    exact avoid i p hp (of_decide_eq_true hm)
  have hit : 0 ∈ T 18 := mem_filter.mpr ⟨mem_univ _, by rw [central]; decide⟩
  have size : V.card = 6 := by
    have h : (T 18).card + 2*(D 18).card = 9 := deg 18
    rw [show (D 18).card = 1 by decide] at h
    unfold V
    rw [card_erase_of_mem hit]
    omega
  have incl (i) : B i ⊆ V := inter_subset_right
  have on18 (i) : (B i).card = 3 := by
    have eq : B i = A i ∩ T 18 := by
      ext x
      simp only [B,V,mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => skip i (e ▸ h.1),h.2⟩⟩
    rw [eq]
    refine (size_inter T (G i) (within i) (T 18)).trans (Eq.trans ?_ (single i))
    exact sum_congr rfl (fun p hp => two p 18 (fun e => outside i (e ▸ hp)))
  have cap (i j) (ne : i ≠ j) : (B i ∩ B j).card ≤ 2 := by
    have s : V \ (B i ∪ B j) ⊆ (univ.erase 0 : Finset (Fin 37)) \ (A i ∪ A j) := by
      intro x hx
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_univ _⟩,?_⟩
      intro u
      apply hn
      rcases mem_union.mp u with t|t
      · exact mem_union_left _ (mem_inter.mpr ⟨t,hv⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨t,hv⟩)
    have sub (k) : A k ⊆ (univ.erase 0 : Finset (Fin 37)) := by
      intro x hx
      exact mem_erase.mpr ⟨fun e => skip k (e ▸ hx),mem_univ _⟩
    have l := card_le_card s
    rw [card_sdiff_of_subset (union_subset (incl i) (incl j)),
      card_sdiff_of_subset (union_subset (sub i) (sub j)), size,
      show (univ.erase 0 : Finset (Fin 37)).card = 36 by decide] at l
    have a := card_union_add_card_inter (A i) (A j)
    rw [shared i j ne,total,total] at a
    have b := card_union_add_card_inter (B i) (B j)
    rw [on18,on18] at b
    omega
  have rows (b) : (univ.filter fun p => b ∈ T p).card = 3 := by
    simpa only [T,mem_filter,mem_univ,true_and] using three b
  have free := tricap T rows G sep outside V (erase_subset _ _)
  obtain ⟨o₁,o₂,o₃,types⟩ := order_four V B size incl on18 free cap

  rcases types with uniform|mixed
  · exact h₁ ⟨M,row,col,lines,pairs,heavy,three,one,deg,exterior,columns,extcols,central,base,
      o₁,o₂,o₃,uniform⟩
  · exact h₂ ⟨M,row,col,lines,pairs,heavy,three,one,deg,exterior,columns,extcols,central,base,
      o₁,o₂,o₃,mixed⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R2
