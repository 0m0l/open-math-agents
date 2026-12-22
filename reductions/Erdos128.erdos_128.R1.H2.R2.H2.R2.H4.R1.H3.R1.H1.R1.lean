import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1
import Mathlib.Tactic

/-!
Split at the size of the union of the neighborhoods of a maximum-weight edge.
For the two smaller ranges, a weighted cut with full weight on the remainder
forces a lower bound on its edge count. A uniform cut gives an edge lower bound
in both the edge-neighborhood union and the independent-triple neighborhood union.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun x : V => (G.neighborSet x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := G.neighborSet u ∪ G.neighborSet v
    let R := Set.univ \ S
    let T := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
    G.CliqueFree 3 → 12 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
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
    1000 * E R < 43 * n^2 → n ≤ 2 * S.ncard →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    20 * S.ncard ≤ 11 * n → 249 * n^2 < 22000 * E R →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun x : V => (G.neighborSet x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := G.neighborSet u ∪ G.neighborSet v
    let R := Set.univ \ S
    let T := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
    G.CliqueFree 3 → 12 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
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
    1000 * E R < 43 * n^2 → n ≤ 2 * S.ncard →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    11 * n < 20 * S.ncard → 5 * S.ncard ≤ 3 * n → 91 * n^2 < 30000 * E R →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun x : V => (G.neighborSet x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := G.neighborSet u ∪ G.neighborSet v
    let R := Set.univ \ S
    let T := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
    G.CliqueFree 3 → 12 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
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
    1000 * E R < 43 * n^2 → n ≤ 2 * S.ncard →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    3 * n < 5 * S.ncard → 18 * n^2 < 625 * E S →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

section Cuts

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma weighted_blocks {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : ℚ) :
    let R := Finset.univ \ S
    let x := fun v : V => if v ∈ S then p else q
    (∑ v, x v) = (#S : ℚ) * p + (#R : ℚ) * q ∧
    (∑ u, ∑ v, if G.Adj u v then x u * x v else 0) =
      p^2 * (crossEdges G S S : ℚ) + 2 * p * q * (crossEdges G S R : ℚ) +
        q^2 * (crossEdges G R R : ℚ) := by
  dsimp only
  let R := Finset.univ \ S
  let x := fun v : V => if v ∈ S then p else q
  have hR : Disjoint S R := Finset.disjoint_sdiff
  have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hxS : ∀ v ∈ S, x v = p := fun v hv => if_pos hv
  have hxR : ∀ v ∈ R, x v = q := fun v hv => if_neg ((Finset.mem_sdiff.mp hv).2)
  have hblock (A B : Finset V) (a b : ℚ)
      (ha : ∀ v ∈ A, x v = a) (hb : ∀ v ∈ B, x v = b) :
      (∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then x u * x v else 0) =
        a * b * (crossEdges G A B : ℚ) := by
    rw [crossEdges_eq_sum_ite]
    push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [ha u hu, hb v hv]
    split_ifs <;> ring
  change (∑ v, x v) = (#S : ℚ) * p + (#R : ℚ) * q ∧
    (∑ u, ∑ v, if G.Adj u v then x u * x v else 0) =
      p^2 * (crossEdges G S S : ℚ) + 2 * p * q * (crossEdges G S R : ℚ) +
        q^2 * (crossEdges G R R : ℚ)
  constructor
  · rw [← hunion, Finset.sum_union hR, Finset.sum_congr rfl hxS, Finset.sum_congr rfl hxR]
    simp
  · rw [← hunion, Finset.sum_union hR]
    simp_rw [Finset.sum_union hR, Finset.sum_add_distrib]
    rw [hblock S S p p hxS hxS, hblock S R p q hxS hxR,
      hblock R S q p hxR hxS, hblock R R q q hxR hxR, crossEdges_comm G R S]
    ring

private lemma fractional_blocks {V : Type} [Fintype V]
    (G : SimpleGraph V)
    (hNo : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard + 1 →
      Fintype.card V^2 < 50 * (G.induce W).edgeSet.ncard)
    (S : Set V) (p q : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hmass : (Fintype.card V : ℚ)/2 ≤ p * S.ncard + q * (Set.univ \ S).ncard) :
    (Fintype.card V : ℚ)^2 <
      50 * (p * q * G.edgeSet.ncard +
        p * (p-q) * (G.induce S).edgeSet.ncard +
        q * (q-p) * (G.induce (Set.univ \ S)).edgeSet.ncard) := by
  classical
  let A := S.toFinset
  let B := Finset.univ \ A
  let x := fun v : V => if v ∈ A then p else q
  have hA : (A : Set V) = S := by simp [A]
  have hB : (B : Set V) = Set.univ \ S := by simp [B, hA]
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  obtain ⟨hm, hedges⟩ := weighted_blocks G A p q
  have hsum : (Fintype.card V : ℚ)/2 ≤ ∑ v, x v := by
    change (Fintype.card V : ℚ)/2 ≤ _ at hmass
    rw [← hB, ← hA, Set.ncard_coe_finset, Set.ncard_coe_finset] at hmass
    change _ ≤ ∑ v, (if v ∈ A then p else q)
    rw [hm]
    simpa only [mul_comm] using hmass
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
    dsimp only [x]
    split_ifs
    · exact hp
    · exact hq
  have hcut : (Fintype.card V : ℚ)^2 <
      25 * (∑ u, ∑ v, if G.Adj u v then x u * x v else 0) := by
    by_contra! h
    obtain ⟨W, hW, he⟩ := fractional_sparse_half_half G x hbox hsum h
    exact (hNo W hW).not_ge he
  change _ < 25 * (∑ u, ∑ v, if G.Adj u v then
    (if u ∈ A then p else q) * (if v ∈ A then p else q) else 0) at hcut
  rw [hedges] at hcut
  change _ < 25 * (p^2 * (crossEdges G A A : ℚ) +
    2 * p * q * (crossEdges G A B : ℚ) + q^2 * (crossEdges G B B : ℚ)) at hcut
  have htotal := crossEdges_univ_eq_two_mul G
  rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
    crossEdges_union_right G hdisj, crossEdges_comm G B A,
    crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce, hA, hB] at htotal
  have hcross : (crossEdges G A B : ℚ) =
      G.edgeSet.ncard - (G.induce S).edgeSet.ncard -
        (G.induce (Set.univ \ S)).edgeSet.ncard := by
    have hcast := congrArg (fun m : ℕ => (m : ℚ)) htotal
    push_cast at hcast
    linarith
  rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce, hA, hB] at hcut
  push_cast at hcut
  rw [hcross] at hcut
  convert hcut using 1
  ring

private lemma covering_density {V : Type} [Fintype V] (G : SimpleGraph V)
    (hNo : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard + 1 →
      Fintype.card V^2 < 50 * (G.induce W).edgeSet.ncard)
    (hn : 0 < Fintype.card V)
    (S : Set V) (hS : Fintype.card V ≤ 2 * S.ncard) :
    2 * S.ncard^2 < 25 * (G.induce S).edgeSet.ncard := by
  let n : ℚ := Fintype.card V
  let s : ℚ := S.ncard
  have hnq : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hs : n ≤ 2 * s := by dsimp [n, s]; exact_mod_cast hS
  have hspos : 0 < s := by linarith
  let p := n / (2 * s)
  have hp : 0 ≤ p ∧ p ≤ 1 :=
    ⟨div_nonneg hnq.le (by positivity), (div_le_one (by positivity)).mpr hs⟩
  have hm : p * s = n/2 := by dsimp [p]; field_simp
  have h := fractional_blocks G hNo S p 0 hp (by norm_num)
    (by change n/2 ≤ p * s + _; simp [hm])
  simp only [mul_zero, zero_mul, zero_add, add_zero, sub_zero] at h
  change n^2 < 50 * (p * p * (G.induce S).edgeSet.ncard) at h
  by_contra! hbad
  have hb : 25 * ((G.induce S).edgeSet.ncard : ℚ) ≤ 2 * s^2 := by dsimp [s]; exact_mod_cast hbad
  have hp0 : 0 < p := div_pos hnq (by positivity)
  have hn2 : 4 * (p * s)^2 = n^2 := by rw [hm]; ring
  have hprod := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * p * p by positivity)
  nlinarith only [h, hprod, hn2]

private lemma small_union_residual {V : Type} [Fintype V] (G : SimpleGraph V)
    (hNo : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard + 1 →
      Fintype.card V^2 < 50 * (G.induce W).edgeSet.ncard)
    (he : 8 * G.edgeSet.ncard ≤ Fintype.card V^2)
    (S : Set V) (hS : Fintype.card V ≤ 2 * S.ncard)
    (hD : 2 * S.ncard^2 < 25 * (G.induce S).edgeSet.ncard) :
    (20 * S.ncard ≤ 11 * Fintype.card V →
      249 * Fintype.card V^2 < 22000 * (G.induce (Set.univ \ S)).edgeSet.ncard) ∧
    (11 * Fintype.card V < 20 * S.ncard → 5 * S.ncard ≤ 3 * Fintype.card V →
      91 * Fintype.card V^2 < 30000 * (G.induce (Set.univ \ S)).edgeSet.ncard) := by
  classical
  let n : ℚ := Fintype.card V
  let s : ℚ := S.ncard
  let r : ℚ := (Set.univ \ S).ncard
  let e : ℚ := G.edgeSet.ncard
  let c : ℚ := (G.induce S).edgeSet.ncard
  let z : ℚ := (G.induce (Set.univ \ S)).edgeSet.ncard
  have hsr : s + r = n := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.toFinset)
    have hdiff : Finset.univ \ S.toFinset = (Set.univ \ S).toFinset := by ext v; simp
    rw [hdiff, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card', Finset.card_univ] at hcard
    dsimp [s, r, n]
    rw [add_comm]
    exact_mod_cast hcard
  have hn : 0 ≤ n := by positivity
  have hs : 0 ≤ s := by positivity
  have hsq : n ≤ 2 * s := by dsimp [n, s]; exact_mod_cast hS
  have heq : 8 * e ≤ n^2 := by dsimp [n, e]; exact_mod_cast he
  have hdq : 2 * s^2 < 25 * c := by dsimp [s, c]; exact_mod_cast hD
  constructor
  · intro hsmall
    have hsmall' : 20 * s ≤ 11 * n := by dsimp [n, s]; exact_mod_cast hsmall
    have h := fractional_blocks G hNo S (1/11) 1 (by norm_num) (by norm_num)
      (by change n/2 ≤ (1/11) * s + 1 * r; linarith)
    change n^2 < 50 * ((1/11) * 1 * e + (1/11) * ((1/11)-1) * c + 1 * (1-(1/11)) * z) at h
    have hc : n^2 < 50 * c := by nlinarith only [hdq, mul_nonneg (show 0 ≤ 2 * s-n by linarith) (show 0 ≤ 2 * s + n by linarith)]
    have hz : 249 * n^2 < 22000 * z := by nlinarith only [heq, h, hc, sq_nonneg n]
    dsimp [n, z] at hz
    exact_mod_cast hz
  · intro hlow hhigh
    have hlow' : 11 * n < 20 * s := by dsimp [n, s]; exact_mod_cast hlow
    have hhigh' : 5 * s ≤ 3 * n := by dsimp [n, s]; exact_mod_cast hhigh
    have h := fractional_blocks G hNo S (1/6) 1 (by norm_num) (by norm_num)
      (by change n/2 ≤ (1/6) * s + 1 * r; linarith)
    change n^2 < 50 * ((1/6) * 1 * e + (1/6) * ((1/6)-1) * c + 1 * (1-(1/6)) * z) at h
    have hc : 121 * n^2 < 5000 * c := by
      nlinarith only [hdq, mul_nonneg (show 0 ≤ 20 * s-11 * n by linarith) (show 0 ≤ 20 * s + 11 * n by linarith)]
    have hz : 91 * n^2 < 30000 * z := by nlinarith only [heq, h, hc, sq_nonneg n]
    dsimp [n, z] at hz
    exact_mod_cast hz

end Cuts

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 V _ G
  dsimp only
  intro hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin
    hheavy hmax htriple hC4
  classical
  by_contra! hNo
  obtain ⟨u, v, huv, hmax, hR⟩ := hmax
  obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := htriple
  let n := Fintype.card V
  let S := G.neighborSet u ∪ G.neighborSet v
  have hDisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact not_adj_of_cliqueFree_three hTF huv hzv hzu
  have hcard : S.ncard = (G.neighborSet u).ncard + (G.neighborSet v).ncard :=
    Set.ncard_union_eq hDisj
  have hS : n ≤ 2 * S.ncard := by rw [hcard]; exact (hheavy u v huv).1
  have hD := covering_density G hNo (by omega : 0 < Fintype.card V) S hS
  have hDT := covering_density G hNo (by omega : 0 < Fintype.card V)
    (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c) hT
  have hRlo := small_union_residual G hNo heHi S hS hD
  have impossible {W : Set V} (hW : n ≤ 2 * W.ncard + 1)
      (hE : 50 * (G.induce W).edgeSet.ncard ≤ n^2) : False := (hNo W hW).not_ge hE
  by_cases hlo : 20 * S.ncard ≤ 11 * n
  · obtain ⟨W, hW, hE⟩ := h1 V G u v a b c hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin hheavy huv hmax hR hS hab hac hbc hT hDT hD hC4 hlo (hRlo.1 hlo)
    exact impossible hW hE
  have hlo' : 11 * n < 20 * S.ncard := by omega
  by_cases hmid : 5 * S.ncard ≤ 3 * n
  · obtain ⟨W, hW, hE⟩ := h2 V G u v a b c hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin hheavy huv hmax hR hS hab hac hbc hT hDT hD hC4 hlo' hmid (hRlo.2 hlo' hmid)
    exact impossible hW hE
  have hhi : 3 * n < 5 * S.ncard := by omega
  have hEhi : 18 * n^2 < 625 * (G.induce S).edgeSet.ncard := by
    have hm := Nat.mul_le_mul_right (5 * S.ncard + 3 * n) (show 3 * n ≤ 5 * S.ncard by omega)
    have hm' := Nat.mul_le_mul_left (5 * S.ncard) (show 3 * n ≤ 5 * S.ncard by omega)
    nlinarith only [hD, hm, hm']
  obtain ⟨W, hW, hE⟩ := h3 V G u v a b c hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
    hcompl hdeg hmin hheavy huv hmax hR hS hab hac hbc hT hDT hD hC4 hhi hEhi
  exact impossible hW hE

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1
