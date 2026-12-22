import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1
import Mathlib.Tactic

/-!
For a maximum-degree-sum edge, split the vertices into its two independent
neighborhoods and the remainder. Cuts supported on one neighborhood and the
remainder force more than two twenty-fifths of the squared order in edges
outside the union. Cuts supported on the two neighborhoods then bound the
size of the union. The remainder has a stronger edge bound in the larger case.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1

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

private lemma three_block_cost {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B R : Finset V)
    (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
    (hfull : (A ∪ B) ∪ R = Finset.univ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (F : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (Fintype.card V : ℚ)/2 ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (p q t : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (hm : (Fintype.card V : ℚ)/2 ≤ #A * p + #B * q + #R * t) :
    (Fintype.card V : ℚ)^2 <
      50 * (p * q * crossEdges G A B + p * t * crossEdges G A R +
        q * t * crossEdges G B R + t^2 * (G.induce (R : Set V)).edgeSet.ncard) := by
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
  have hmass : (Fintype.card V : ℚ)/2 ≤ ∑ x, w x := by
    rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB,
      Finset.sum_congr rfl hwA, Finset.sum_congr rfl hwB, Finset.sum_congr rfl hwR]
    simpa using hm
  have h := F w (fun x => by dsimp [w]; split_ifs <;> assumption) hmass
  have block (C D : Finset V) (i j : ℚ)
      (hi : ∀ x ∈ C, w x = i) (hj : ∀ x ∈ D, w x = j) :
      (∑ x ∈ C, ∑ y ∈ D, if G.Adj x y then w x * w y else 0) =
        i * j * (crossEdges G C D : ℚ) := by
    rw [crossEdges_eq_sum_ite]
    push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [hi x hx, hj y hy]
    split_ifs <;> ring
  have hAA : crossEdges G A A = 0 := by
    rw [crossEdges_eq_sum_ite]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
  have hBB : crossEdges G B B = 0 := by
    rw [crossEdges_eq_sum_ite]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hB x hx y hy)
  rw [← hfull, Finset.sum_union hSR, Finset.sum_union hAB] at h
  simp_rw [Finset.sum_union hSR, Finset.sum_union hAB, Finset.sum_add_distrib] at h
  rw [block A A p p hwA hwA, block A B p q hwA hwB, block A R p t hwA hwR,
    block B A q p hwB hwA, block B B q q hwB hwB, block B R q t hwB hwR,
    block R A t p hwR hwA, block R B t q hwR hwB, block R R t t hwR hwR,
    crossEdges_comm G B A, crossEdges_comm G R A, crossEdges_comm G R B,
    hAA, hBB, crossEdges_self_eq_two_mul_induce] at h
  push_cast at h
  ring_nf at h ⊢
  exact h

private lemma anchor_arithmetic (n a b r c x y z : ℚ)
    (ha : 0 < a) (hb : 0 < b)
    (ha' : 2*a < n) (hb' : 2*b < n)
    (hr : a + b + r = n) (hs : n ≤ 2*(a+b))
    (he : 8 * (c+x+y+z) ≤ n^2) (hrE : x+y+4*z ≤ r^2)
    (F : ∀ p q t : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ t → t ≤ 1 →
      n/2 ≤ a*p+b*q+r*t → n^2 < 50*(p*q*c+p*t*x+q*t*y+t^2*z)) :
    13*(a+b) < 9*n ∧ 200*c < 9*n^2 ∧ 2*n^2+75*z < 25*r^2 := by
  have hr' : 0 < r := by linarith
  let t := (n/2-a)/r
  have ht : t*r = n/2-a := div_mul_cancel₀ _ hr'.ne'
  have ht0 : 0 < t := div_pos (by linarith) hr'
  have ht1 : t < 1 := (div_lt_one hr').mpr (by linarith)
  have h1 := F 1 0 t (by norm_num) le_rfl le_rfl (by norm_num) ht0.le ht1.le (by
    rw [mul_comm r t, ht]
    linarith)
  have h2 := F 0 1 (1-t) le_rfl (by norm_num) (by norm_num) le_rfl
    (by linarith) (by linarith) (by
      rw [mul_sub, mul_comm r t, ht]
      linarith)
  have hc1 := mul_lt_mul_of_pos_left h1 (show 0 < 1-t by linarith)
  have hc2 := mul_lt_mul_of_pos_left h2 ht0
  have hmix : n^2 < t*(1-t)*(50*(x+y+z)) := by nlinarith only [hc1, hc2]
  have hpad : 2*n^2 < 25*(x+y+z) := by
    by_contra! hbad
    have h1' := mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ 2*t*(1-t) by exact mul_nonneg (by positivity) (by linarith))
    have h2' := mul_nonneg (sq_nonneg (2*t-1)) (sq_nonneg n)
    nlinarith only [hmix, h1', h2']
  have hc : 200*c < 9*n^2 := by linarith
  let p := (n/2-b)/a
  let q := (n/2-a)/b
  have hp : p*a = n/2-b := div_mul_cancel₀ _ ha.ne'
  have hq : q*b = n/2-a := div_mul_cancel₀ _ hb.ne'
  have hp0 : 0 ≤ p := div_nonneg (by linarith) ha.le
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hb.le
  have hp1 : p ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hq1 : q ≤ 1 := (div_le_one hb).mpr (by linarith)
  have h3 := mul_lt_mul_of_pos_left
    (F p 1 0 hp0 hp1 (by norm_num) le_rfl le_rfl (by norm_num) (by
      rw [mul_comm a p, hp]
      linarith)) ha
  have h4 := mul_lt_mul_of_pos_left
    (F 1 q 0 (by norm_num) le_rfl hq0 hq1 le_rfl (by norm_num) (by
      rw [mul_comm b q, hq]
      linarith)) hb
  simp at h3 h4
  have h3' : a*n^2 < 50*(n/2-b)*c := by
    calc
      _ < a*(50*(p*c)) := h3
      _ = _ := by rw [← hp]; ring
  have h4' : b*n^2 < 50*(n/2-a)*c := by
    calc
      _ < b*(50*(q*c)) := h4
      _ = _ := by rw [← hq]; ring
  have hcover : (a+b)*n^2 < 50*r*c := by
    rw [show r = n-a-b by linarith]
    nlinarith only [h3', h4']
  have hprod := mul_lt_mul_of_pos_left hc hr'
  have hscaled : (4*(a+b))*n^2 < (9*r)*n^2 := by nlinarith only [hcover, hprod]
  have hs' := lt_of_mul_lt_mul_right hscaled (sq_nonneg n)
  exact ⟨by linarith, hc, by linarith⟩

private lemma remainder_cross_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (A B R : Finset V)
    (hA : (A : Set V) = G.neighborSet u) (hB : (B : Set V) = G.neighborSet v)
    (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
    (hcard : #A + #B + #R = Fintype.card V)
    (hpair : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    crossEdges G A R + crossEdges G B R + 4*(G.induce (R : Set V)).edgeSet.ncard ≤ #R^2 := by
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
  have hsum : crossEdges G R A + crossEdges G R B + 2*crossEdges G R R ≤ #R^2 := by
    simp only [crossEdges, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show #R^2 = ∑ _w ∈ R, #R by simp [pow_two]]
    refine Finset.sum_le_sum fun w hw => ?_
    have h1 := out u w A B hA hAB hAR hBR hw
    have h2 := out v w B A hB hAB.symm hBR hAR hw
    omega
  rw [crossEdges_comm G R A, crossEdges_comm G R B, crossEdges_self_eq_two_mul_induce] at hsum
  omega

private lemma edge_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B R : Finset V)
    (hAB : Disjoint A B) (hSR : Disjoint (A ∪ B) R)
    (hfull : (A ∪ B) ∪ R = Finset.univ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    crossEdges G A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard ∧
    crossEdges G A B + crossEdges G A R + crossEdges G B R +
      (G.induce (R : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  have zero_self (P : Finset V) (hP : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) :
      crossEdges G P P = 0 := by
    rw [crossEdges_eq_sum_ite]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hP x hx y hy)
  have hS := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
    crossEdges_comm G B A, zero_self A hA, zero_self B hB] at hS
  have htot := crossEdges_univ_eq_two_mul G
  rw [← hfull, crossEdges_union_left G hSR, crossEdges_union_right G hSR, crossEdges_union_right G hSR,
    crossEdges_self_eq_two_mul_induce G (A ∪ B), crossEdges_self_eq_two_mul_induce G R,
    crossEdges_comm G R (A ∪ B), crossEdges_union_left G (C := R) hAB] at htot
  exact ⟨by omega, by omega⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 12 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    3 * n < 5 * S.ncard → 13 * S.ncard < 9 * n →
    200 * E S < 9 * n^2 → 2 * n^2 + 75 * E R < 25 * R.ncard^2 →
    3 * S.ncard ≤ 2 * n → 75 * E R < 2 * n^2 →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 12 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    3 * n < 5 * S.ncard → 13 * S.ncard < 9 * n →
    200 * E S < 9 * n^2 → 2 * n^2 + 75 * E R < 25 * R.ncard^2 →
    2 * n < 3 * S.ncard → 675 * E R < 7 * n^2 →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

theorem main :
    H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 V _ G u v a b c
  dsimp only
  intro hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax _hR _hS hab hac hbc hT hDT hDS hC4 hhi _hEhi
  classical
  by_contra! hNo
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
  have hRnum : U.ncard = #R := by rw [← hRco, Set.ncard_coe_finset]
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
  change 3*n < 5*S.ncard at hhi
  have hhalf : n ≤ 2*(#A+#B) := by rw [hSnum] at hhi; omega
  have F (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : (n : ℚ)/2 ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    by_contra! h
    obtain ⟨W, hW, hE⟩ := fractional_sparse_half_half G w hw hm h
    exact (hNo W hW).not_ge hE
  obtain ⟨hES, htotal⟩ := edge_budget G A B R hAB hSR hfull hAi hBi
  rw [hSco] at hES
  have hcross := remainder_cross_bound G u v A B R hA hB hAB hSR hcard hpair
  have heNat : 8 * (crossEdges G A B + crossEdges G A R + crossEdges G B R +
      (G.induce (R : Set V)).edgeSet.ncard) ≤ n^2 := by
    rw [htotal]
    exact heHi
  have hq := anchor_arithmetic n #A #B #R (crossEdges G A B) (crossEdges G A R)
    (crossEdges G B R) (G.induce (R : Set V)).edgeSet.ncard
    (by exact_mod_cast hApos) (by exact_mod_cast hBpos)
    (by exact_mod_cast (show 2*#A < n by omega))
    (by exact_mod_cast (show 2*#B < n by omega))
    (by exact_mod_cast hcard) (by exact_mod_cast hhalf)
    (by exact_mod_cast heNat)
    (by exact_mod_cast hcross)
    (fun p q t hp hp' hq hq' ht ht' hm =>
      three_block_cost G A B R hAB hSR hfull hAi hBi F p q t ⟨hp, hp'⟩ ⟨hq, hq'⟩ ⟨ht, ht'⟩ hm)
  have hcap : 13*S.ncard < 9*n := by rw [hSnum]; exact_mod_cast hq.1
  have hEScap : 200*(G.induce S).edgeSet.ncard < 9*n^2 := by rw [← hES]; exact_mod_cast hq.2.1
  have hERcap : 2*n^2+75*(G.induce U).edgeSet.ncard < 25*U.ncard^2 := by
    rw [hRnum, ← hRco]
    exact_mod_cast hq.2.2
  have impossible {W : Set V} (hW : n ≤ 2 * W.ncard + 1)
      (hE : 50 * (G.induce W).edgeSet.ncard ≤ n^2) : False := (hNo W hW).not_ge hE
  have hsize : S.ncard + U.ncard = n := by rw [hSnum, hRnum]; exact hcard
  have rsmall : 5*U.ncard < 2*n := by omega
  have square_small := Nat.mul_le_mul (show 5*U.ncard ≤ 2*n by omega)
    (show 5*U.ncard ≤ 2*n by omega)
  have resSmall : 75*(G.induce U).edgeSet.ncard < 2*n^2 := by
    nlinarith only [hERcap, square_small]
  by_cases small : 3*S.ncard ≤ 2*n
  · obtain ⟨W, hW, hE⟩ := h1 V G u v a b c hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin hheavy huv hmax hab hac hbc hT hDT hDS hC4 hhi hcap hEScap hERcap small resSmall F
    exact impossible hW hE
  · have square_large := Nat.mul_le_mul (show 3*U.ncard ≤ n by omega)
      (show 3*U.ncard ≤ n by omega)
    have resLarge : 675*(G.induce U).edgeSet.ncard < 7*n^2 := by
      nlinarith only [hERcap, square_large]
    obtain ⟨W, hW, hE⟩ := h2 V G u v a b c hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin hheavy huv hmax hab hac hbc hT hDT hDS hC4 hhi hcap hEScap hERcap
      (lt_of_not_ge small) resLarge F
    exact impossible hW hE

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1
