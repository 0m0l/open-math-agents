import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

-- Credit: @broniu155
/-
A fourfold point forces all but at most one pair of heavy lines to meet on
the support. In the exceptional case switch the two lines of the missing
pair (compare the partial isomorphism in Bright et al., arXiv:2012.04715).
The switched support still has size 19, but now no four of its five-secants
meet on it. This bypasses the individual layouts of the missing-pair case.
The two exclusions below are still needed.
-/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R2
open Finset

private lemma tight {I : Type} (s : Finset I) (f g : I → ℕ)
    (le : ∀ i ∈ s, f i ≤ g i) (rev : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    (i : I) (hi : i ∈ s) : f i = g i := by
  by_contra ne
  exact (not_lt_of_ge rev) (sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) ne⟩)

/-- The sum of the squares of the six-line frequencies is at most 58.
The fourfold point makes the lower bound sharp. -/
private lemma saturation {P : Type} [DecidableEq P] (S : Finset P) (X : Fin 6 → Finset P)
    (size : S.card = 19) (sub : ∀ i, X i ⊆ S) (five : ∀ i, (X i).card = 5)
    (lin : ∀ i j, i ≠ j → (X i ∩ X j).card ≤ 1)
    (u : P) (hu : u ∈ S) (quad : (univ.filter fun i => u ∈ X i).card = 4)
    (a b : Fin 6) (ne : a ≠ b) (miss : Disjoint (X a) (X b)) :
    (∀ p ∈ S, ∃ i, p ∈ X i) ∧
    (∀ i, i ≠ a → i ≠ b → (X i ∩ X a).card = 1 ∧ (X i ∩ X b).card = 1) := by
  let d := fun p => (univ.filter fun i => p ∈ X i).card
  have count (Y : Finset P) : ∑ p ∈ Y, d p = ∑ i, (Y ∩ X i).card := by
    have id (p : P) : d p = ∑ i, if p ∈ X i then 1 else 0 := by
      simp [d]
    simp only [id]
    rw [sum_comm]
    simp
  have tot : ∑ p ∈ S, d p = 30 := by
    rw [count]
    have eq (i) : S ∩ X i = X i := inter_eq_right.mpr (sub i)
    simp [eq,five]
  let f := fun i j => (X i ∩ X j).card
  let g := fun i j : Fin 6 => (if i = j then 5 else 1) -
    (if i = a ∧ j = b ∨ i = b ∧ j = a then 1 else 0)
  have bound (i j) : f i j ≤ g i j := by
    by_cases h : i = j
    · subst j
      have k : ¬ (i = a ∧ i = b ∨ i = b ∧ i = a) := by grind
      simp [f,g,k,five]
    by_cases k : i = a ∧ j = b ∨ i = b ∧ j = a
    · rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [f,disjoint_iff_inter_eq_empty.mp miss]
      · simp [f,disjoint_iff_inter_eq_empty.mp miss.symm]
    simpa [f,g,k,h] using lin i j h
  have upper : ∑ i, ∑ j, g i j = 58 := by
    -- Evaluate only the fixed six by six majorants.
    exact (by
      have small : ∀ x y : Fin 6, x ≠ y →
          (∑ i : Fin 6, ∑ j : Fin 6, ((if i = j then 5 else 1 : ℕ) -
          (if i = x ∧ j = y ∨ i = y ∧ j = x then 1 else 0))) = 58 := by decide
      exact small a b ne)
  have moments : ∑ i, ∑ j, f i j = ∑ p ∈ S, d p * d p := by
    have eq (i) : ∑ j, f i j = ∑ p ∈ S, if p ∈ X i then d p else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i),count]
    simp only [eq]
    rw [sum_comm]
    simp [← sum_filter,d]
  let l := fun p => 3*d p + if p = u then 6 else 0
  let r := fun p => d p*d p + 2
  have low (p) (_ : p ∈ S) : l p ≤ r p := by
    by_cases h : p = u
    · subst p
      have h : d u = 4 := quad
      simp [l,r,h]
    simp only [l,r,if_neg h,add_zero]
    by_cases k : 3 ≤ d p
    · exact le_trans (Nat.mul_le_mul_right _ k) (Nat.le_add_right _ _)
    have : d p = 0 ∨ d p = 1 ∨ d p = 2 := by omega
    rcases this with e|e|e <;> simp [e]
  have left : ∑ p ∈ S, l p = 96 := by
    simp only [l,sum_add_distrib,← mul_sum,tot]
    simp [hu]
  have right : ∑ p ∈ S, r p = (∑ i, ∑ j, f i j) + 38 := by
    rw [moments]
    simp [r,sum_add_distrib,size]
  have lo := sum_le_sum low
  have hi (i) (_ : i ∈ (univ : Finset (Fin 6))) :
      ∑ j, f i j ≤ ∑ j, g i j := sum_le_sum (fun j _ => bound i j)
  have up := sum_le_sum hi
  constructor
  · intro p hp
    have e := tight S l r low (by omega) p hp
    have nz : d p ≠ 0 := by
      intro z
      simp [l,r,z] at e
      split at e <;> omega
    obtain ⟨i,hi'⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    exact ⟨i,(mem_filter.mp hi').2⟩
  · intro i ia ib
    have eq := tight univ (fun i => ∑ j, f i j) (fun i => ∑ j, g i j) hi
      (by omega) i (mem_univ _)
    have cell := tight univ (f i) (g i) (fun j _ => bound i j) eq.ge
    exact ⟨by simpa [f,g,ia,ib] using cell a (mem_univ _),
           by simpa [f,g,ia,ib] using cell b (mem_univ _)⟩

private lemma toggle {P : Type} [DecidableEq P] [Fintype P] (S A B : Finset P) (z : P)
    (size : S.card = 19) (ca : A.card = 11) (cb : B.card = 11)
    (sa : (A ∩ S).card = 5) (sb : (B ∩ S).card = 5)
    (ab : A ∩ B = {z}) (out : z ∉ S) :
    let D := (A ∪ B).erase z
    let T := (S \ D) ∪ (D \ S)
    T.card = 19 ∧ (A ∩ T).card = 5 ∧ (B ∩ T).card = 5 ∧ z ∉ T ∧
    (∀ L : Finset P, (L ∩ A).card = 1 → (L ∩ B).card = 1 →
      let n := (L ∩ S).card
      let m := (L ∩ T).card
      let r := (L ∩ S ∩ (A ∪ B)).card
      (n = 1 ∨ n = 3 ∨ n = 5) →
      (n = 5 → r = 2) →
      (m = 1 ∨ m = 3 ∨ m = 5) ∧ (m = 5 → n = 3 ∧ r = 0)) := by
  intro D T
  have hz : z ∈ A ∩ B := by rw [ab]; simp
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  have dd : A ∩ S ∩ (B ∩ S) = ∅ := by
    rw [inter_inter_inter_comm,ab,inter_self]
    simp [out]
  have ds : (D ∩ S).card = 10 := by
    have same : D ∩ S = (A ∩ S) ∪ (B ∩ S) := by
      rw [← union_inter_distrib_right]
      ext p
      by_cases h : p = z <;> simp [D,h,out]
    rw [same,card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr dd),sa,sb]
  have dc : D.card = 20 := by
    have h := card_union_add_card_inter A B
    rw [ab,card_singleton,ca,cb] at h
    unfold D
    rw [card_erase_of_mem (mem_union_left _ za)]
    omega
  have identity (L : Finset P) :
      (L ∩ T).card + 2*(L ∩ S ∩ (A ∪ B)).card = (L ∩ S).card + (L ∩ D).card := by
    have e : (L ∩ S) ∩ (L ∩ D) = L ∩ S ∩ (A ∪ B) := by
      ext p
      by_cases h : p = z <;> simp [D,h,out]
      tauto
    have f : L ∩ T = ((L ∩ S) ∪ (L ∩ D)) \ ((L ∩ S) ∩ (L ∩ D)) := by
      ext p
      simp only [T,mem_union,mem_inter,mem_sdiff]
      tauto
    have x := card_union_add_card_inter (L ∩ S) (L ∩ D)
    rw [f,card_sdiff_of_subset (Subset.trans inter_subset_left subset_union_left),← e]
    have le := card_le_card (show (L ∩ S) ∩ (L ∩ D) ⊆ (L ∩ S) ∪ (L ∩ D) from
      Subset.trans inter_subset_left subset_union_left)
    omega
  have on (L : Finset P) (sub : L ⊆ A ∪ B) (p : z ∈ L) (l : L.card = 11)
      (k : (L ∩ S).card = 5) : (L ∩ T).card = 5 := by
    have h := identity L
    have f : L ∩ D = L.erase z := by
      ext x
      simp only [D,mem_inter,mem_erase]
      exact ⟨fun t => ⟨t.2.1,t.1⟩,fun t => ⟨t.2,t.1,sub t.2⟩⟩
    rw [inter_eq_left.mpr (Subset.trans inter_subset_left sub),k,f,card_erase_of_mem p,l] at h
    omega
  refine ⟨?_,on A subset_union_left za ca sa,on B subset_union_right zb cb sb,?_,?_⟩
  · have h := identity univ
    simp only [univ_inter,size,dc] at h
    have e : S ∩ (A ∪ B) = D ∩ S := by
      ext p
      by_cases t : p = z <;> simp [D,t,out,and_comm]
    rw [e,ds] at h
    omega
  · simp [T,D,out]
  intro L la lb n m r kind top
  have h : m + 2*r = n + (L ∩ D).card := identity L
  have bound : r ≤ n := card_le_card inter_subset_left
  have u : (L ∩ (A ∪ B)).card + (L ∩ {z}).card = 2 := by
    have k := card_union_add_card_inter (L ∩ A) (L ∩ B)
    rw [← inter_union_distrib_left,inter_inter_inter_comm,inter_self,ab,la,lb] at k
    exact k
  by_cases f : z ∈ L
  · have one : L ∩ {z} = {z} := inter_eq_right.mpr (singleton_subset_iff.mpr f)
    rw [one,card_singleton] at u
    have eq : L ∩ (A ∪ B) = {z} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨f,mem_union_left _ za⟩))
        (by rw [card_singleton]; omega) |>.symm
    have v : L ∩ D = ∅ := by
      have e : L ∩ D = (L ∩ (A ∪ B)).erase z := by
        ext p
        simp only [D,mem_inter,mem_erase]
        tauto
      rw [e,eq]; simp
    have r0 : r = 0 := by
      unfold r
      rw [inter_right_comm,eq]; simp [out]
    rw [v,card_empty] at h
    omega
  · have e : L ∩ D = L ∩ (A ∪ B) := by
      ext p
      by_cases t : p = z <;> simp [t,D,f]
    rw [e] at h
    have z0 : L ∩ {z} = ∅ := by simp [f]
    rw [z0,card_empty] at u
    omega

private lemma loose {P I : Type} [DecidableEq P] (S A B C : Finset P) (p : P)
    (n : S.card = 19) (ab : ((A ∪ B) ∩ S).card = 10)
    (c : (C ∩ S).card = 5) (r : (C ∩ S ∩ (A ∪ B)).card = 2)
    (G : Finset I) (L : I → Finset P)
    (cross : ∀ i ∈ G, L i ∩ S ∩ C = {p})
    (three : ∀ i ∈ G, (L i ∩ S).card = 3 ∧ (L i ∩ S ∩ (A ∪ B)).card = 0)
    (sep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → L i ∩ L j = {p}) : G.card ≤ 3 := by
  let F := fun i => (L i ∩ S) \ C
  have two (i) (hi : i ∈ G) : (F i).card = 2 := by
    have h := card_sdiff_add_card_inter (L i ∩ S) C
    rw [(three i hi).1,cross i hi,card_singleton] at h
    unfold F
    omega
  have dis : (G : Set I).PairwiseDisjoint F := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro q a b
    have e : q ∈ L i ∩ L j := mem_inter.mpr
      ⟨(mem_inter.mp (mem_sdiff.mp a).1).1,(mem_inter.mp (mem_sdiff.mp b).1).1⟩
    rw [sep i hi j hj ne,mem_singleton] at e
    have m : q ∈ L i ∩ S ∩ C := by rw [cross i hi,mem_singleton]; exact e
    exact (mem_sdiff.mp a).2 (mem_inter.mp m).2
  have sub : G.biUnion F ⊆ (S \ (A ∪ B)) \ ((C ∩ S) \ (A ∪ B)) := by
    intro q h
    obtain ⟨i,hi,a⟩ := mem_biUnion.mp h
    obtain ⟨k,m⟩ := mem_sdiff.mp a
    have no := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (three i hi).2)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp k).2,fun u => disjoint_left.mp no k u⟩,
      fun u => m (mem_inter.mp (mem_sdiff.mp u).1).1⟩
  have lim := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl two,sum_const,
    card_sdiff_of_subset (fun _ hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩)] at lim
  change G.card * 2 ≤ _ at lim
  have t := card_sdiff_add_card_inter S (A ∪ B)
  rw [inter_comm S,ab,n] at t
  have u := card_sdiff_add_card_inter (C ∩ S) (A ∪ B)
  omega

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  ¬ ∃ (M : R → P → Bool) (T : Finset P),
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    let k := fun l => ((univ.filter fun p => M l p = true) ∩ T).card
    T.card = 19 ∧
    (∀ l, k l = 1 ∨ k l = 3 ∨ k l = 5) ∧
    (∀ p ∈ T, (univ.filter fun l => k l = 5 ∧ M l p = true).card ≤ 3) ∧
    ∃ a b, a ≠ b ∧ k a = 5 ∧ k b = 5 ∧
      ∀ p ∈ T, ¬ (M a p = true ∧ M b p = true)

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) :=
    (Finset.univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (Finset.univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (Finset.univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (Finset.univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∃ p : Fin 19, A M (.inl p) = 4) ∧
    ∀ i j : Fin 6, i ≠ j → ∃ p : Fin 19, M (.inl i) (.inl p) = true ∧ M (.inl j) (.inl p) = true

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1.H3 := by
  intro switched closed
  rintro ⟨M,row,col,lines,pairs,five,three,one,deg,outer,quad⟩
  by_cases full : ∀ i j : Fin 6, i ≠ j →
      ∃ p : Fin 19, M (.inl i) (.inl p) = true ∧ M (.inl j) (.inl p) = true
  · exact closed ⟨M,row,col,lines,pairs,five,three,one,deg,outer,quad,full⟩
  push Not at full
  obtain ⟨a,b,ne,miss⟩ := full
  obtain ⟨u,hu⟩ := quad
  let S : Finset (Fin 19 ⊕ Fin 92) := univ.image Sum.inl
  let L := fun l => univ.filter fun p => M l p = true
  let H := fun i : Fin 6 => L (.inl i)
  let X := fun i => H i ∩ S
  let A := H a
  let B := H b
  have mem (l p) : p ∈ L l ↔ M l p = true := by simp [L]
  have inj : Function.Injective (Sum.inl : Fin 19 → (Fin 19 ⊕ Fin 92)) := fun _ _ e => Sum.inl.inj e
  have size : S.card = 19 := by simp [S,card_image_of_injective _ inj]
  have inside (p : Fin 19) : (Sum.inl p) ∈ S := mem_image_of_mem _ (mem_univ _)
  have trace (l) : (L l ∩ S).card = (univ.filter fun p : Fin 19 => M l (.inl p) = true).card := by
    unfold S L
    rw [inter_comm]
    have e : (univ.image (Sum.inl : Fin 19 → (Fin 19 ⊕ Fin 92))) ∩
        (univ.filter fun p => M l p = true) =
        (univ.filter fun p : Fin 19 => M l (.inl p) = true).image Sum.inl := by
      ext p
      cases p <;> simp
    rw [e,card_image_of_injective _ inj]
  have wt (i) : (X i).card = 5 := (trace _).trans (five i)
  have meet (i j) (n : i ≠ j) : (L i ∩ L j).card = 1 := by
    apply card_eq_one_iff_existsUnique.mpr
    simpa only [mem_inter,mem] using lines i j n
  have through (i j) (n : i ≠ j) (p) (x : p ∈ L i) (y : p ∈ L j) : L i ∩ L j = {p} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨x,y⟩))
      (by rw [meet i j n,card_singleton])).symm
  have dis : Disjoint (X a) (X b) := by
    apply disjoint_left.mpr
    intro p x y
    obtain ⟨q,_,rfl⟩ := mem_image.mp (mem_inter.mp x).2
    exact miss q ((mem _ _).mp (mem_inter.mp x).1) ((mem _ _).mp (mem_inter.mp y).1)
  have lin (i j : Fin 6) (n : i ≠ j) : (X i ∩ X j).card ≤ 1 := by
    have e : (H i ∩ H j).card = 1 := meet _ _ (by simpa using n)
    exact (card_le_card (inter_subset_inter
      (show X i ⊆ H i from inter_subset_left) (show X j ⊆ H j from inter_subset_left))).trans e.le
  have four : (univ.filter fun i => Sum.inl u ∈ X i).card = 4 := by
    simp only [X,H,mem_inter,mem,inside,and_true]
    exact hu
  obtain ⟨cover,all⟩ := saturation S X size (fun _ => inter_subset_right) wt lin
    _ (inside u) four a b ne dis
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (A ∩ B).card = 1 from meet _ _ (by simpa using ne))
  have zmem : z ∈ A ∩ B := by rw [hz]; simp
  have out : z ∉ S := fun f => disjoint_left.mp dis
    (mem_inter.mpr ⟨(mem_inter.mp zmem).1,f⟩) (mem_inter.mpr ⟨(mem_inter.mp zmem).2,f⟩)
  let T := (S \ (A ∪ B).erase z) ∪ ((A ∪ B).erase z \ S)
  obtain ⟨nt,ta,tb,nz,changeRow⟩ := toggle S A B z size (row _) (row _) (wt a) (wt b) hz out
  have nzT : z ∉ T := nz
  have heavy (i) (ia : i ≠ a) (ib : i ≠ b) : (H i ∩ S ∩ (A ∪ B)).card = 2 := by
    have U : X i ∩ A = X i ∩ X a := by
      ext p
      simp only [A,X,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2,h.1.2⟩,fun h => ⟨h.1,h.2.1⟩⟩
    have V : X i ∩ B = X i ∩ X b := by
      ext p
      simp only [B,X,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2,h.1.2⟩,fun h => ⟨h.1,h.2.1⟩⟩
    change (X i ∩ (A ∪ B)).card = 2
    rw [inter_union_distrib_left,U,V,card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right),(all i ia ib).1,(all i ia ib).2]
  have classify (l) : ((L l ∩ T).card = 1 ∨ (L l ∩ T).card = 3 ∨ (L l ∩ T).card = 5) ∧
      ((L l ∩ T).card = 5 → l = .inl a ∨ l = .inl b ∨
        ((L l ∩ S).card = 3 ∧ (L l ∩ S ∩ (A ∪ B)).card = 0 ∧
          ∃ i : Fin 37, l = .inr (.inl i))) := by
    by_cases la : l = .inl a
    · subst l; exact ⟨.inr (.inr ta),fun _ => .inl rfl⟩
    by_cases lb : l = .inl b
    · subst l; exact ⟨.inr (.inr tb),fun _ => .inr (.inl rfl)⟩
    have e := changeRow (L l) (meet _ _ la) (meet _ _ lb)
    rcases l with i|i|i
    · have k := heavy i (by simpa using la) (by simpa using lb)
      have h := e (.inr (.inr (wt i))) (fun _ => k)
      refine ⟨h.1,fun g => ?_⟩
      have w : (X i).card = 3 := (h.2 g).1
      rw [wt] at w
      exact False.elim ((by decide : (5 : ℕ) ≠ 3) w)
    · have w := (trace _).trans (three i)
      have h := e (.inr (.inl w)) (by intro bad; rw [w] at bad; exact False.elim ((by decide : (3 : ℕ) ≠ 5) bad))
      exact ⟨h.1,fun g => .inr (.inr ⟨w,(h.2 g).2,i,rfl⟩)⟩
    · have w := (trace _).trans (one i)
      have h := e (.inl w) (by intro bad; rw [w] at bad; exact False.elim ((by decide : (1 : ℕ) ≠ 5) bad))
      refine ⟨h.1,fun g => ?_⟩
      have k := (h.2 g).1
      rw [w] at k
      exact False.elim ((by decide : (1 : ℕ) ≠ 3) k)
  apply switched
  refine ⟨M,T,row,col,lines,pairs,nt,fun l => (classify l).1,?_,.inl a,.inl b,
    by simpa using ne,ta,tb,?_⟩
  · intro p hp
    let G := univ.filter fun l => (L l ∩ T).card = 5 ∧ M l p = true
    change G.card ≤ 3
    have on (l) (hl : l ∈ G) : p ∈ L l := (mem _ _).mpr (mem_filter.mp hl).2.2
    have diff (l) (hl : l ∈ G) := (classify l).2 (mem_filter.mp hl).2.1
    have exclusive : p ∉ A ∩ B := by rw [hz,mem_singleton]; exact fun h => nzT (h ▸ hp)
    by_cases ps : p ∈ S
    · have po : p ∉ A ∪ B := by
        intro f
        have h : p ∈ (A ∪ B).erase z := mem_erase.mpr ⟨fun e => out (e ▸ ps),f⟩
        rcases mem_union.mp hp with g|g
        · exact (mem_sdiff.mp g).2 h
        · exact (mem_sdiff.mp g).2 ps
      obtain ⟨i,hx⟩ := cover p ps
      have pi : p ∈ H i := (mem_inter.mp hx).1
      have ia : i ≠ a := by rintro rfl; exact po (mem_union_left _ pi)
      have ib : i ≠ b := by rintro rfl; exact po (mem_union_right _ pi)
      have tr (l) (hl : l ∈ G) : (L l ∩ S).card = 3 ∧ (L l ∩ S ∩ (A ∪ B)).card = 0 := by
        rcases diff l hl with f|f|f
        · subst l; exact (po (mem_union_left _ (on _ hl))).elim
        · subst l; exact (po (mem_union_right _ (on _ hl))).elim
        · exact ⟨f.1,f.2.1⟩
      have ab : ((A ∪ B) ∩ S).card = 10 := by
        rw [union_inter_distrib_right]
        change (X a ∪ X b).card = 10
        rw [card_union_of_disjoint dis,wt,wt]
      refine loose S A B (H i) p size ab (wt i) (heavy i ia ib) G L ?_ tr
        (fun l hl m hm e => through l m e p (on _ hl) (on _ hm))
      intro l hl
      have neq : l ≠ .inl i := by
        rintro rfl
        have w : (X i).card = 3 := (tr _ hl).1
        rw [wt] at w
        exact (by decide : (5 : ℕ) ≠ 3) w
      rw [inter_right_comm,show L l ∩ H i = {p} from through _ _ neq p (on _ hl) pi]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr ps)
    · cases p with
      | inl x => exact (ps (inside x)).elim
      | inr q =>
        let J := univ.filter fun i : Fin 37 => M (.inr (.inl i)) (.inr q) = true
        have qin : Sum.inr q ∈ A ∪ B := by
          rcases mem_union.mp hp with h|h
          · exact (ps (mem_sdiff.mp h).1).elim
          · exact (mem_erase.mp (mem_sdiff.mp h).1).2
        have j2 : J.card ≤ 2 := by
          have non : (univ.filter fun i : Fin 6 => M (.inl i) (.inr q) = true).Nonempty := by
            rcases mem_union.mp qin with f|f
            · exact ⟨a,mem_filter.mpr ⟨mem_univ _,(mem _ _).mp f⟩⟩
            · exact ⟨b,mem_filter.mpr ⟨mem_univ _,(mem _ _).mp f⟩⟩
          have pos := card_pos.mpr non
          have bound (x y : ℕ) (hy : 0 < y) (he : x + 2*y = 4) : x ≤ 2 := by omega
          exact bound J.card _ pos (outer q)
        obtain ⟨c,hc⟩ : ∃ c : Fin 6, ∀ l ∈ G, l = .inl c ∨ ∃ i ∈ J, l = .inr (.inl i) := by
          have aux (l) (hl : l ∈ G) : l = .inl a ∨ l = .inl b ∨ ∃ i ∈ J, l = .inr (.inl i) := by
            rcases diff l hl with eq|eq|⟨_,_,i,rfl⟩
            · exact .inl eq
            · exact .inr (.inl eq)
            · exact .inr (.inr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.2⟩,rfl⟩)
          rcases mem_union.mp qin with f|f
          · refine ⟨a,fun l hl => ?_⟩
            rcases aux l hl with eq|eq|k
            · exact .inl eq
            · subst l; exact (exclusive (mem_inter.mpr ⟨f,on _ hl⟩)).elim
            · exact .inr k
          · refine ⟨b,fun l hl => ?_⟩
            rcases aux l hl with eq|eq|k
            · subst l; exact (exclusive (mem_inter.mpr ⟨on _ hl,f⟩)).elim
            · exact .inl eq
            · exact .inr k
        have incl : G ⊆ insert (.inl c) (J.image fun i => .inr (.inl i)) := by
          intro l hl
          rcases hc l hl with eq|⟨i,hj,rfl⟩
          · exact mem_insert.mpr (.inl eq)
          · exact mem_insert.mpr (.inr (mem_image_of_mem _ hj))
        exact (card_le_card incl).trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_image_le.trans j2) 1))
  · rintro p hp ⟨ha,hb⟩
    have e : p ∈ A ∩ B := mem_inter.mpr ⟨(mem _ _).mpr ha,(mem _ _).mpr hb⟩
    rw [hz,mem_singleton] at e
    exact nzT (e ▸ hp)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R2
