import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1
import Mathlib.Tactic

/-!
The exact half-size weighted cuts on the two endpoint neighborhoods and
their complement rule out orders 12–17, 19–23, 25, and 27.
Giving the endpoint vertices weight zero or one separately strengthens four cuts.
The remaining graph case retains the exact fractional cut inequalities.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1
private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    exact ht {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzA, hzB⟩)
  have hsize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hd] at h
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have ha : 2 * (X ∪ A).ncard < Fintype.card V := hp x u hxu
  have hb : 2 * (X ∪ B).ncard < Fintype.card V := hp x v hxv
  rw [← Set.ncard_sdiff_add_ncard X A (Set.toFinite X) (Set.toFinite A)] at ha
  rw [← Set.ncard_sdiff_add_ncard X B (Set.toFinite X) (Set.toFinite B)] at hb
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega


def H1 : Prop :=
  ∀ n a b r c x y z : ℕ,
    let k := n/2
    let f := (n-1)/2
    12 ≤ n → (n ≤ 17 ∨ n = 19 ∨ (20 ≤ n ∧ n ≤ 23) ∨ n = 25 ∨ n = 27) → a+b+r = n → 11*n < 20*(a+b) → 5*(a+b) ≤ 3*n →
    87*n < 500*a → 87*n < 500*b → 8*a < 3*n → 8*b < 3*n →
    a+b ≤ c+1 → c ≤ a*b → 1000*z < 43*n^2 → 2*(a+b)^2 < 25*c → 91*n^2 < 30000*z →
    3*n^2 < 25*(c+x+y+z) → 8*(c+x+y+z) ≤ n^2 →
    x+2*z ≤ r*(f-b) → y+2*z ≤ r*(f-a) →
    n^2*r^2 < 50*((k-a)*r*x+(k-a)^2*z) →
    n^2*r^2 < 50*((k-b)*r*y+(k-b)^2*z) →
    n^2*a < 50*((k-r)*x+a*z) → n^2*b < 50*((k-r)*y+b*z) →
    n^2*b < 50*((k-a)*c) → n^2*a < 50*((k-b)*c) →
    n^2*(b-1) < 50*((k-a)*(c-a)) → n^2*(a-1) < 50*((k-b)*(c-b)) →
    n^2*(a-1) < 50*((k-r-1)*x+(a-1)*z) → n^2*(b-1) < 50*((k-r-1)*y+(b-1)*z) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun x : V => (G.neighborSet x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := G.neighborSet u ∪ G.neighborSet v
    let R := Set.univ \ S
    let T := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
    G.CliqueFree 3 → (n = 18 ∨ n = 24 ∨ n = 26 ∨ 28 ≤ n) → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ G.neighborSet x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E R < 43 * n^2 →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    11 * n < 20 * S.ncard → 5 * S.ncard ≤ 3 * n → 91 * n^2 < 30000 * E R →
    (∀ x ∈ R, d x + (G.neighborSet x ∩ R).ncard < R.ncard) →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 V _ G u v a b c
  dsimp only
  intro hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hS hab hac hbc hT hDT hDS hC4 hlo hhi hRlo
  classical
  by_contra! hNo
  let crossEdges (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
  have crossEdges_eq_sum_ite
      (A B : Finset V) :
      crossEdges A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [crossEdges, Finset.card_filter]

  have crossEdges_comm
      (A B : Finset V) : crossEdges A B = crossEdges B A := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]

  have crossEdges_self_eq_two_mul_induce (S : Finset V) :
      crossEdges S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm

  have crossEdges_univ_eq_two_mul :
      crossEdges Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    dsimp only [crossEdges]
    refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

  have crossEdges_union_left
      {A B C : Finset V} (hAB : Disjoint A B) :
      crossEdges (A ∪ B) C = crossEdges A C + crossEdges B C := by
    simp only [crossEdges, Finset.sum_union hAB]

  have crossEdges_union_right
      {A B C : Finset V} (hBC : Disjoint B C) :
      crossEdges A (B ∪ C) = crossEdges A B + crossEdges A C := by
    rw [crossEdges_comm, crossEdges_union_left hBC, crossEdges_comm, crossEdges_comm C A]

  have three_block_cost (A B R : Finset V)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hfull : (A ∪ B) ∪ R = Finset.univ)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
      (F : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
        ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x →
        (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
      (p q t : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
      (hm : ((Fintype.card V/2 : ℕ) : ℚ) ≤ #A * p + #B * q + #R * t) :
      (Fintype.card V : ℚ)^2 <
        50 * (p * q * crossEdges A B + p * t * crossEdges A R +
          q * t * crossEdges B R + t^2 * (G.induce (R : Set V)).edgeSet.ncard) := by
    let w : V → ℚ := fun x => if x ∈ A then p else if x ∈ B then q else t
    have hwA : ∀ x ∈ A, w x = p := fun _ hx => if_pos hx
    have hwB : ∀ x ∈ B, w x = q := fun x hx => by
      have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hx
      simp [w, ha, hx]
    have hwR : ∀ x ∈ R, w x = t := fun x hx => by
      have disj := Finset.disjoint_left.mp hSR
      have ha : x ∉ A := fun ha => disj (Finset.mem_union_left B ha) hx
      have hb : x ∉ B := fun hb => disj (Finset.mem_union_right A hb) hx
      simp [w, ha, hb]
    have hmass : ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x := by
      rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB,
        Finset.sum_congr rfl hwA, Finset.sum_congr rfl hwB, Finset.sum_congr rfl hwR]
      simpa using hm
    have h := F w (fun x => by dsimp [w]; split_ifs <;> assumption) hmass
    have block (C D : Finset V) (i j : ℚ)
        (hi : ∀ x ∈ C, w x = i) (hj : ∀ x ∈ D, w x = j) :
        (∑ x ∈ C, ∑ y ∈ D, if G.Adj x y then w x * w y else 0) =
          i * j * (crossEdges C D : ℚ) := by
      rw [crossEdges_eq_sum_ite]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hi x hx, hj y hy]
      split_ifs <;> ring
    have hAA : crossEdges A A = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
    have hBB : crossEdges B B = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hB x hx y hy)
    rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB] at h
    simp_rw [Finset.sum_union hSR, Finset.sum_union hAB, Finset.sum_add_distrib] at h
    rw [block A A p p hwA hwA, block A B p q hwA hwB, block A R p t hwA hwR,
      block B A q p hwB hwA, block B B q q hwB hwB, block B R q t hwB hwR,
      block R A t p hwR hwA, block R B t q hwR hwB, block R R t t hwR hwR,
      crossEdges_comm B A, crossEdges_comm R A, crossEdges_comm R B,
      hAA, hBB, crossEdges_self_eq_two_mul_induce] at h
    push_cast at h
    ring_nf at h ⊢
    exact h

  have remainder_cross_bound (u v : V) (A B R : Finset V)
      (hA : (A : Set V) = G.neighborSet u) (hB : (B : Set V) = G.neighborSet v)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hpair : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
      crossEdges A R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤
          #R * ((Fintype.card V - 1)/2 - #B) ∧
        crossEdges B R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤
          #R * ((Fintype.card V - 1)/2 - #A) := by
    have hAR : Disjoint A R :=
      hSR.mono_left (fun _ hx => Finset.mem_union_left B hx)
    have hBR : Disjoint B R :=
      hSR.mono_left (fun _ hx => Finset.mem_union_right A hx)
    have out (u' w : V) (P Q : Finset V) (hP : (P : Set V) = G.neighborSet u')
        (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) (hw : w ∈ R) :
        2*(#P + #(Q.filter (G.Adj w)) + #(R.filter (G.Adj w))) < Fintype.card V := by
      have hnu : ¬ G.Adj u' w := by
        intro hu
        have : w ∈ (P : Set V) := hP.symm ▸ (show w ∈ G.neighborSet u' from hu)
        exact Finset.disjoint_left.mp hPR this hw
      have hpq := hPQ.mono_right (Finset.filter_subset (G.Adj w) Q)
      have hpr := hPR.mono_right (Finset.filter_subset (G.Adj w) R)
      have hqr := hQR.mono (Finset.filter_subset (G.Adj w) Q) (Finset.filter_subset (G.Adj w) R)
      have hd : Disjoint (P ∪ Q.filter (G.Adj w)) (R.filter (G.Adj w)) :=
        Finset.disjoint_union_left.mpr ⟨hpr, hqr⟩
      have hsub : (P ∪ Q.filter (G.Adj w)) ∪ R.filter (G.Adj w) ⊆
          (G.neighborSet u' ∪ G.neighborSet w).toFinset := by
        intro y hy
        rw [Set.mem_toFinset, Set.mem_union]
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact Or.inl (hP ▸ (show y ∈ (P : Set V) from hy))
          · exact Or.inr (Finset.mem_filter.mp hy).2
        · exact Or.inr (Finset.mem_filter.mp hy).2
      have hcount := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hpq,
        ← Set.ncard_eq_toFinset_card'] at hcount
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcount) (hpair u' w hnu)
    have bound (P : Finset V) (m : ℕ)
        (h : ∀ w ∈ R, #(P.filter (G.Adj w)) + #(R.filter (G.Adj w)) ≤ m) :
        crossEdges P R + 2*(G.induce (R : Set V)).edgeSet.ncard ≤ #R*m := by
      rw [crossEdges_comm P R, ← crossEdges_self_eq_two_mul_induce]
      simp only [crossEdges, ← Finset.sum_add_distrib]
      simpa using Finset.sum_le_sum h
    exact ⟨bound A _ (fun w hw => by have hh := out v w B A hB hAB.symm hBR hAR hw; omega),
      bound B _ (fun w hw => by have hh := out u w A B hA hAB hAR hBR hw; omega)⟩

  have edge_budget (A B R : Finset V)
      (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
      (hfull : (A ∪ B) ∪ R = Finset.univ)
      (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
      crossEdges A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard ∧
      crossEdges A B + crossEdges A R + crossEdges B R +
        (G.induce (R : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
    have zero_self (P : Finset V) (hP : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) :
        crossEdges P P = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hP x hx y hy)
    have hS := crossEdges_self_eq_two_mul_induce (A ∪ B)
    rw [crossEdges_union_left hAB, crossEdges_union_right hAB, crossEdges_union_right hAB,
      crossEdges_comm B A, zero_self A hA, zero_self B hB] at hS
    have htot := crossEdges_univ_eq_two_mul
    rw [← hfull, crossEdges_union_left hSR, crossEdges_union_right hSR, crossEdges_union_right hSR,
      crossEdges_self_eq_two_mul_induce (A ∪ B), crossEdges_self_eq_two_mul_induce R,
      crossEdges_comm R (A ∪ B), crossEdges_union_left (C := R) hAB] at htot
    exact ⟨by omega, by omega⟩

  let n := Fintype.card V
  let S := G.neighborSet u ∪ G.neighborSet v
  let U := Set.univ \ S
  let A := (G.neighborSet u).toFinset
  let B := (G.neighborSet v).toFinset
  let R := Finset.univ \ (A ∪ B)
  have hA : (A : Set V) = G.neighborSet u := by simp [A]
  have hB : (B : Set V) = G.neighborSet v := by simp [B]
  have hSco : ((A ∪ B : Finset V) : Set V) = S := by simp [S, hA, hB]
  have hRco : (R : Set V) = U := by simp [R, U, ← hSco]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact not_adj_of_cliqueFree_three hTF huv (by simpa [B] using hzB) (by simpa [A] using hzA)
  have hSnum : S.ncard = #A + #B := by
    rw [← hSco, Set.ncard_coe_finset, Finset.card_union_of_disjoint hAB]
  have hSR : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
  have hfull : (A ∪ B) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard : #A + #B + #R = n := by
    rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hSR, hfull, Finset.card_univ]
  have indep (w : V) : G.IsIndepSet (G.neighborSet w) := by
    intro x hx y hy _ hxy
    exact not_adj_of_cliqueFree_three hTF hx hxy hy
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact indep u (by simpa [A] using hx) (by simpa [A] using hy) hadj.ne hadj
  have hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact indep v (by simpa [B] using hx) (by simpa [B] using hy) hadj.ne hadj
  have hAc : 8 * #A < 3 * n := by
    rw [← Set.ncard_coe_finset, hA]
    exact hind _ (indep u)
  have hBc : 8 * #B < 3 * n := by
    rw [← Set.ncard_coe_finset, hB]
    exact hind _ (indep v)
  have hApos : 0 < #A := Finset.card_pos.mpr ⟨v, by simpa [A] using huv⟩
  have hBpos : 0 < #B := Finset.card_pos.mpr ⟨u, by simpa [B] using huv.symm⟩
  have F (w : V → ℚ) (hw : ∀ x, w x ∈ Set.Icc 0 1)
      (hm : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    by_contra! h
    obtain ⟨W, hW, hE⟩ := fractional_sparse_half G w hw hm h
    exact (hNo W hW).not_ge hE
  obtain ⟨hES, htotal⟩ := edge_budget A B R hAB hSR hfull hAi hBi
  rw [hSco] at hES
  have hcross := remainder_cross_bound u v A B R hA hB hAB hSR hpair
  have hloNat : 11*n < 20*(#A+#B) := by simpa only [← hSnum] using hlo
  have hhiNat : 5*(#A+#B) ≤ 3*n := by simpa only [← hSnum] using hhi
  have hAd : 87*n < 500*#A := by simpa [A, Set.ncard_eq_toFinset_card'] using hdeg u
  have hBd : 87*n < 500*#B := by simpa [B, Set.ncard_eq_toFinset_card'] using hdeg v
  have hvA : v ∈ A := by simpa [A] using huv
  have huB : u ∈ B := by simpa [B] using huv.symm
  have hstar : #A + #B ≤ crossEdges A B + 1 := by
    have hvrow : B.filter (G.Adj v) = B := Finset.filter_eq_self.mpr (by
      intro w hw
      have hw' : w ∈ (B : Set V) := hw
      rwa [hB] at hw')
    have hrows : #(A.erase v) ≤ ∑ w ∈ A.erase v, #(B.filter (G.Adj w)) := by
      calc
        _ = ∑ _w ∈ A.erase v, (1 : ℕ) := by simp
        _ ≤ _ := by
          refine Finset.sum_le_sum fun w hw => Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, ?_⟩⟩
          have hw' : w ∈ (A : Set V) := Finset.mem_of_mem_erase hw
          rw [hA] at hw'
          exact (show G.Adj u w from hw').symm
    have hsum := Finset.sum_erase_add A (fun w => #(B.filter (G.Adj w))) hvA
    have ha := Finset.card_erase_add_one hvA
    rw [hvrow] at hsum
    change _ = crossEdges A B at hsum
    omega
  have hcab : crossEdges A B ≤ #A * #B := by
    dsimp only [crossEdges]
    exact (Finset.sum_le_sum (fun w _ => Finset.card_filter_le _ _)).trans_eq (by simp)
  have hcover : 2*(#A+#B)^2 < 25*crossEdges A B := by
    change 2*S.ncard^2 < 25*(G.induce S).edgeSet.ncard at hDS
    rwa [← hES, hSnum] at hDS
  have hres : 91*n^2 < 30000*(G.induce (R : Set V)).edgeSet.ncard := by
    change 91*n^2 < 30000*(G.induce U).edgeSet.ncard at hRlo
    rwa [← hRco] at hRlo
  have hresHi : 1000*(G.induce (R : Set V)).edgeSet.ncard < 43*n^2 := by
    change 1000*(G.induce U).edgeSet.ncard < 43*n^2 at hR
    rwa [← hRco] at hR
  have hlowE : 3*n^2 < 25*(crossEdges A B + crossEdges A R + crossEdges B R +
      (G.induce (R : Set V)).edgeSet.ncard) := by rw [htotal]; exact heLo
  have hhighE : 8*(crossEdges A B + crossEdges A R + crossEdges B R +
      (G.induce (R : Set V)).edgeSet.ncard) ≤ n^2 := by rw [htotal]; exact heHi
  let k := n/2
  have hAk : #A ≤ k := by dsimp only [k]; omega
  have hBk : #B ≤ k := by dsimp only [k]; omega
  have hRk : #R ≤ k := by dsimp only [k]; omega
  have hAfill : k - #R ≤ #A := by dsimp only [k]; omega
  have hBfill : k - #R ≤ #B := by dsimp only [k]; omega
  have hRAfill : k - #A ≤ #R := by dsimp only [k]; omega
  have hRBfill : k - #B ≤ #R := by dsimp only [k]; omega
  have hABfill : k - #A ≤ #B := by dsimp only [k]; omega
  have hBAfill : k - #B ≤ #A := by dsimp only [k]; omega
  have hRpos : 0 < #R := by omega
  let abEdges := crossEdges A B
  let x := crossEdges A R
  let y := crossEdges B R
  let z := (G.induce (R : Set V)).edgeSet.ncard
  have cut (P Q T D : ℕ) (hD : 0 < D) (hp : P ≤ D) (hq : Q ≤ D) (ht : T ≤ D)
      (hm : k*D ≤ #A*P + #B*Q + #R*T) :
      n^2*D^2 < 50*(P*Q*abEdges+P*T*x+Q*T*y+T^2*z) := by
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have box (j : ℕ) (hj : j ≤ D) : 0 ≤ (j : ℚ)/D ∧ (j : ℚ)/D ≤ 1 :=
      ⟨by positivity, (div_le_one hDq).mpr (by exact_mod_cast hj)⟩
    have hmq : (k : ℚ) ≤ #A*((P : ℚ)/D) + #B*((Q : ℚ)/D) + #R*((T : ℚ)/D) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, le_div_iff₀ hDq]
      exact_mod_cast hm
    have hh := three_block_cost A B R hAB hSR hfull hAi hBi F
      ((P : ℚ)/D) ((Q : ℚ)/D) ((T : ℚ)/D) (box P hp) (box Q hq) (box T ht) hmq
    change (n : ℚ)^2 < 50*((P/D)*(Q/D)*abEdges+(P/D)*(T/D)*x+(Q/D)*(T/D)*y+(T/D)^2*z) at hh
    have hscaled := mul_lt_mul_of_pos_right hh (pow_pos hDq 2)
    have heq : 50*((P/D)*(Q/D)*abEdges+(P/D)*(T/D)*x+(Q/D)*(T/D)*y+(T/D)^2*z)*(D : ℚ)^2 =
        50*((P : ℚ)*Q*abEdges+P*T*x+Q*T*y+T^2*z) := by field_simp
    rw [heq] at hscaled
    exact_mod_cast hscaled
  have fill (a b : ℕ) (ha : a ≤ k) : k*b = a*b + b*(k-a) := by
    rw [Nat.mul_comm a b, ← Nat.mul_add, Nat.add_sub_of_le ha, Nat.mul_comm]
  have hAR : n^2 * #R^2 < 50*((k-#A)*#R*x+(k-#A)^2*z) := by
    simpa [Nat.mul_comm (k-#A) #R] using
      cut #R 0 (k-#A) #R hRpos le_rfl (Nat.zero_le _) hRAfill (by simpa using (fill #A #R hAk).le)
  have hBR : n^2 * #R^2 < 50*((k-#B)*#R*y+(k-#B)^2*z) := by
    simpa [Nat.mul_comm (k-#B) #R] using
      cut 0 #R (k-#B) #R hRpos (Nat.zero_le _) le_rfl hRBfill (by simpa using (fill #B #R hBk).le)
  have hRA : n^2 * #A < 50*((k-#R)*x+#A*z) := by
    apply Nat.lt_of_mul_lt_mul_right (a := #A)
    convert cut (k-#R) 0 #A #A hApos hAfill (Nat.zero_le _) le_rfl
      (by simpa [Nat.add_comm] using (fill #R #A hRk).le) using 1 <;> ring
  have hRB : n^2 * #B < 50*((k-#R)*y+#B*z) := by
    apply Nat.lt_of_mul_lt_mul_right (a := #B)
    convert cut 0 (k-#R) #B #B hBpos (Nat.zero_le _) hBfill le_rfl
      (by simpa [Nat.add_comm] using (fill #R #B hRk).le) using 1 <;> ring
  have hABcut : n^2 * #B < 50*((k-#A)*abEdges) := by
    apply Nat.lt_of_mul_lt_mul_right (a := #B)
    convert cut #B (k-#A) 0 #B hBpos le_rfl hABfill (Nat.zero_le _)
      (by simpa using (fill #A #B hAk).le) using 1 <;> ring
  have hBAcut : n^2 * #A < 50*((k-#B)*abEdges) := by
    apply Nat.lt_of_mul_lt_mul_right (a := #A)
    convert cut (k-#B) #A 0 #A hApos hBAfill le_rfl (Nat.zero_le _)
      (by simpa [Nat.add_comm] using (fill #B #A hBk).le) using 1 <;> ring
  have pairCut (P Q : Finset V) (hd : Disjoint P Q)
      (hQi : ∀ w ∈ Q, ∀ t ∈ Q, ¬ G.Adj w t)
      (hp : #P ≤ k) (hq : k - #P ≤ #Q) (hq0 : 0 < #Q) :
      n^2 * #Q < 50*((k-#P)*crossEdges P Q + #Q*(G.induce (P : Set V)).edgeSet.ncard) := by
    let t : ℚ := ((k-#P : ℕ) : ℚ) / #Q
    have hq' : (0 : ℚ) < #Q := by exact_mod_cast hq0
    have ht : t * #Q = ((k-#P : ℕ) : ℚ) := div_mul_cancel₀ _ hq'.ne'
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hq)
    let C := Finset.univ \ (P ∪ Q)
    let w : V → ℚ := fun x => if x ∈ P then 1 else if x ∈ Q then t else 0
    have hdC : Disjoint (P ∪ Q) C := Finset.disjoint_sdiff
    have hfullC : (P ∪ Q) ∪ C = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hwP : ∀ x ∈ P, w x = 1 := fun _ hx => if_pos hx
    have hwQ : ∀ x ∈ Q, w x = t := fun x hx => by
      have hn : x ∉ P := fun h => Finset.disjoint_left.mp hd h hx
      simp [w, hx, hn]
    have hwC : ∀ x ∈ C, w x = 0 := fun x hx => by
      have hn := (Finset.mem_sdiff.mp hx).2
      have hP : x ∉ P := fun h => hn (Finset.mem_union_left Q h)
      have hQ : x ∉ Q := fun h => hn (Finset.mem_union_right P h)
      simp [w, hP, hQ]
    have hm : (k : ℚ) ≤ ∑ x, w x := by
      rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd,
        Finset.sum_congr rfl hwP, Finset.sum_congr rfl hwQ, Finset.sum_congr rfl hwC]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      rw [mul_comm (#Q : ℚ), ht, ← Nat.cast_add, Nat.add_sub_of_le hp]
    have hcst := F w (fun x => by dsimp [w]; split_ifs <;> simp [Set.mem_Icc, ht0, ht1]) hm
    have block (J L : Finset V) (p q : ℚ)
        (hj : ∀ x ∈ J, w x = p) (hl : ∀ x ∈ L, w x = q) :
        (∑ x ∈ J, ∑ y ∈ L, if G.Adj x y then w x*w y else 0) =
          p*q*(crossEdges J L : ℚ) := by
      rw [crossEdges_eq_sum_ite]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hj x hx, hl y hy]
      split_ifs <;> ring
    have hQQ : crossEdges Q Q = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hQi x hx y hy)
    rw [← hfullC, Finset.sum_union hdC, Finset.sum_union hd] at hcst
    simp_rw [Finset.sum_union hdC, Finset.sum_union hd, Finset.sum_add_distrib] at hcst
    rw [block P P 1 1 hwP hwP, block P Q 1 t hwP hwQ, block P C 1 0 hwP hwC,
      block Q P t 1 hwQ hwP, block Q Q t t hwQ hwQ, block Q C t 0 hwQ hwC,
      block C P 0 1 hwC hwP, block C Q 0 t hwC hwQ, block C C 0 0 hwC hwC,
      hQQ, crossEdges_comm Q P, crossEdges_self_eq_two_mul_induce] at hcst
    push_cast at hcst
    have hscaled := mul_lt_mul_of_pos_right hcst hq'
    have hh : (n : ℚ)^2 * #Q <
        50*(((k-#P : ℕ) : ℚ)*crossEdges P Q + #Q*(G.induce (P : Set V)).edgeSet.ncard) := by
      calc
        _ < _ := hscaled
        _ = _ := by rw [← ht]; ring_nf <;> ac_rfl
    exact_mod_cast hh
  have noEdges (P : Finset V) (hi : ∀ w ∈ P, ∀ t ∈ P, ¬ G.Adj w t) :
      (G.induce (P : Set V)).edgeSet.ncard = 0 := by
    have hh : crossEdges P P = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hi x hx y hy)
    rw [crossEdges_self_eq_two_mul_induce] at hh
    omega
  have anchorAB (P Q : Finset V) (v : V)
      (hp : 2 ≤ #Q) (hd : Disjoint P Q) (hv : v ∈ Q)
      (hPi : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b) (hQi : ∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b)
      (hrow : ∀ a ∈ P, G.Adj v a) (hP : #P ≤ k) (hfill : k-#P < #Q) :
      n^2*(#Q-1) < 50*((k-#P)*(crossEdges P Q - #P)) := by
    have hx := pairCut P (Q.erase v) (hd.mono_right (Finset.erase_subset _ _))
      (fun a ha b hb => hQi a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      hP (by rw [Finset.card_erase_of_mem hv]; omega) (by rw [Finset.card_erase_of_mem hv]; omega)
    rw [noEdges P hPi, mul_zero, add_zero, Finset.card_erase_of_mem hv] at hx
    have hrow' : P.filter (G.Adj v) = P := Finset.filter_eq_self.mpr hrow
    have hsum := Finset.sum_erase_add Q (fun a => #(P.filter (G.Adj a))) hv
    rw [hrow'] at hsum
    change crossEdges (Q.erase v) P + #P = crossEdges Q P at hsum
    rw [crossEdges_comm _ P, crossEdges_comm Q P] at hsum
    have heq : crossEdges P (Q.erase v) = crossEdges P Q - #P := by omega
    rwa [heq] at hx
  have anchorRA (P Q : Finset V) (v : V)
      (hp : 2 ≤ #Q) (hd : Disjoint P Q) (hv : v ∈ Q)
      (hQi : ∀ a ∈ Q, ∀ b ∈ Q, ¬ G.Adj a b)
      (hrow : ∀ a ∈ P, ¬ G.Adj v a) (hP : #P < k) (hfill : k-#P ≤ #Q) :
      n^2*(#Q-1) < 50*((k-#P-1)*crossEdges Q P + (#Q-1)*(G.induce (P : Set V)).edgeSet.ncard) := by
    have hvP : v ∉ P := fun h => Finset.disjoint_left.mp hd h hv
    have hvQ : v ∉ Q.erase v := Finset.notMem_erase _ _
    have hd' : Disjoint (insert v P) (Q.erase v) := by
      exact Finset.disjoint_insert_left.mpr ⟨hvQ, hd.mono_right (Finset.erase_subset _ _)⟩
    have hcardP := Finset.card_insert_of_notMem hvP
    have hcardQ := Finset.card_erase_of_mem hv
    have hx := pairCut (insert v P) (Q.erase v) hd'
      (fun a ha b hb => hQi a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (by rw [hcardP]; omega) (by rw [hcardP, hcardQ]; omega) (by rw [hcardQ]; omega)
    have empty (L : Finset V) (h : ∀ a ∈ L, ¬ G.Adj v a) : L.filter (G.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr h
    have hQrow : (Q.erase v).filter (G.Adj v) = ∅ := empty _ fun a ha =>
      hQi v hv a (Finset.mem_of_mem_erase ha)
    have hProw : P.filter (G.Adj v) = ∅ := empty _ hrow
    have hcross₁ : crossEdges (insert v P) (Q.erase v) = crossEdges P (Q.erase v) := by
      simp only [crossEdges, Finset.sum_insert hvP, hQrow, Finset.card_empty, zero_add]
    have hcross₂ : crossEdges P (Q.erase v) = crossEdges Q P := by
      rw [crossEdges_comm P (Q.erase v)]
      have hsum := Finset.sum_erase_add Q (fun a => #(P.filter (G.Adj a))) hv
      simpa only [crossEdges, hProw, Finset.card_empty, add_zero] using hsum
    have hP'row : (insert v P).filter (G.Adj v) = ∅ := empty _ (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact G.irrefl
      · exact hrow a ha)
    have hself : crossEdges (insert v P) (insert v P) = crossEdges P P := by
      calc
        _ = crossEdges P (insert v P) := by
          simp only [crossEdges, Finset.sum_insert hvP, hP'row, Finset.card_empty, zero_add]
        _ = crossEdges (insert v P) P := crossEdges_comm _ _
        _ = _ := by
          simp only [crossEdges, Finset.sum_insert hvP, hProw, Finset.card_empty, zero_add]
    rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at hself
    have heq : (G.induce (↑(insert v P) : Set V)).edgeSet.ncard =
        (G.induce (P : Set V)).edgeSet.ncard := by omega
    rw [heq, hcross₁, hcross₂, hcardP, hcardQ] at hx
    rwa [← Nat.sub_sub] at hx
  have huvR : ∀ w ∈ R, ¬ G.Adj u w ∧ ¬ G.Adj v w := by
    intro w hw
    have hmem : w ∈ U := hRco ▸ (show w ∈ (R : Set V) from hw)
    exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
  have hABroot := anchorAB A B u (by omega) hAB huB hAi hBi
    (fun w hw => by simpa [A] using hw) hAk (by dsimp only [k]; omega)
  have hBAroot := anchorAB B A v (by omega) hAB.symm hvA hBi hAi
    (fun w hw => by simpa [B] using hw) hBk (by dsimp only [k]; omega)
  rw [crossEdges_comm B A] at hBAroot
  have hRAroot := anchorRA R A v (by omega)
    (hSR.symm.mono_right (fun _ h => Finset.mem_union_left B h)) hvA hAi
    (fun w hw => (huvR w hw).2) (by dsimp only [k]; omega) hAfill
  have hRBroot := anchorRA R B u (by omega)
    (hSR.symm.mono_right (fun _ h => Finset.mem_union_right A h)) huB hBi
    (fun w hw => (huvR w hw).1) (by dsimp only [k]; omega) hBfill
  by_cases hsmallN : n ≤ 17 ∨ n = 19 ∨ (20 ≤ n ∧ n ≤ 23) ∨ n = 25 ∨ n = 27
  · exact h1 n #A #B #R (crossEdges A B) (crossEdges A R) (crossEdges B R)
      (G.induce (R : Set V)).edgeSet.ncard hn hsmallN hcard hloNat hhiNat
      hAd hBd hAc hBc hstar hcab hresHi hcover hres hlowE hhighE hcross.1 hcross.2
      hAR hBR hRA hRB hABcut hBAcut hABroot hBAroot hRAroot hRBroot
  · exact h2 V G u v a b c hTF (by omega) heLo heHi hmom hmom' hind hC5 hpair hquad
      hcub hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo
      (remainder_bound G u v hTF huv hpair) F

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1
