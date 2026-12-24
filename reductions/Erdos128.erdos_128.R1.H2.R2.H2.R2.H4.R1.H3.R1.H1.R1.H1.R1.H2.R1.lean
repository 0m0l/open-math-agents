import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
Split the non-bipartite remainder branch by whether the induced subgraph on
the remainder contains a 5-cycle or has odd girth at least 7. In both cases,
extract a remainder edge maximizing the sum of remainder degrees. When no
5-cycle exists in the remainder, a shortest odd cycle gives an edge in the
remainder whose remainder-degree sum is at most four sevenths of the remainder.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1

private lemma not_adj_of_cliqueFree3 {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    ¬ G.Adj a c := by
  classical
  intro hac
  exact hTF {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma r_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) [DecidablePred (· ∈ R)] (x : V) :
    (G.neighborSet x ∩ R).ncard = #(R.toFinset.filter (G.Adj x)) := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborSet, and_comm]

private lemma sum_r_eq_two_mul_E {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V) [DecidablePred (· ∈ R)] :
    ∑ x ∈ R.toFinset, (G.neighborSet x ∩ R).ncard =
      2 * (G.induce R).edgeSet.ncard := by
  classical
  have hdeg : ∀ x : R, (G.induce R).degree x = (G.neighborSet x.1 ∩ R).ncard := by
    intro x
    rw [r_eq_card_filter, SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ R))]
    congr 1
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coe_subtype, Set.mem_toFinset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, hadj⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  have h1 : (G.induce R).edgeSet.ncard = #(G.induce R).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [hdeg]
  rw [← Finset.sum_coe_sort R.toFinset (fun x => (G.neighborSet x ∩ R).ncard)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) _ _ (fun _ => rfl)

private lemma max_rem_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V)
    (hpos : 0 < (G.induce R).edgeSet.ncard) :
    ∃ z' ∈ R, ∃ t' ∈ R, G.Adj z' t' ∧
      4 * (G.induce R).edgeSet.ncard ≤
        R.ncard * ((G.neighborSet z' ∩ R).ncard + (G.neighborSet t' ∩ R).ncard) ∧
      ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
        (G.neighborSet x ∩ R).ncard + (G.neighborSet y ∩ R).ncard ≤
          (G.neighborSet z' ∩ R).ncard + (G.neighborSet t' ∩ R).ncard := by
  classical
  let r := fun x => (G.neighborSet x ∩ R).ncard
  let P : Finset (V × V) := (R.toFinset ×ˢ R.toFinset).filter (fun p => G.Adj p.1 p.2)
  have hsum_r : ∑ x ∈ R.toFinset, r x = 2 * (G.induce R).edgeSet.ncard :=
    sum_r_eq_two_mul_E G R
  have hPne : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : ∑ x ∈ R.toFinset, r x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      dsimp [r]
      rw [r_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hadj
      have hmem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
    omega
  obtain ⟨⟨z', t'⟩, hz'P, hmax⟩ := Finset.exists_max_image P (fun p => r p.1 + r p.2) hPne
  have hz'p := Finset.mem_filter.mp hz'P
  have hz'R : z' ∈ R := Set.mem_toFinset.mp (Finset.mem_product.mp hz'p.1).1
  have ht'R : t' ∈ R := Set.mem_toFinset.mp (Finset.mem_product.mp hz'p.1).2
  have hadj : G.Adj z' t' := hz'p.2
  have hbound : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → r x + r y ≤ r z' + r t' := by
    intro x hx y hy hxy
    exact hmax ⟨x, y⟩ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩, hxy⟩)
  have hsq : ∑ x ∈ R.toFinset, r x ^ 2 ≤ (G.induce R).edgeSet.ncard * (r z' + r t') := by
    have hexpand : ∑ x ∈ R.toFinset, r x ^ 2 =
        ∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hrx : r x = #(R.toFinset.filter (G.Adj x)) := by
        dsimp [r]
        exact r_eq_card_filter G R x
      rw [pow_two]
      nth_rw 1 [hrx]
      rw [← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    have hsym : 2 * ∑ x ∈ R.toFinset, r x ^ 2 =
        ∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r x + r y else 0 := by
      rw [two_mul, hexpand]
      nth_rw 2 [Finset.sum_comm]
      have h2 : (∑ y ∈ R.toFinset, ∑ x ∈ R.toFinset, if G.Adj x y then r x else 0) =
          ∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r y else 0 := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        simp [G.adj_comm]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have hle : (∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r x + r y else 0) ≤
        ∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r z' + r t' else 0 := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      split_ifs with hxy
      · exact hbound x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hxy
      · exact le_rfl
    have hrhs : (∑ x ∈ R.toFinset, ∑ y ∈ R.toFinset, if G.Adj x y then r z' + r t' else 0) =
        2 * (G.induce R).edgeSet.ncard * (r z' + r t') := by
      have hconst : ∀ x ∈ R.toFinset,
          (∑ y ∈ R.toFinset, if G.Adj x y then r z' + r t' else 0) =
          r x * (r z' + r t') := by
        intro x _
        dsimp [r]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← r_eq_card_filter]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hsum_r]
    linarith
  have hcs : (∑ x ∈ R.toFinset, r x) ^ 2 ≤ #R.toFinset * ∑ x ∈ R.toFinset, r x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum_r, ← Set.ncard_eq_toFinset_card'] at hcs
  have hmul : 4 * (G.induce R).edgeSet.ncard * (G.induce R).edgeSet.ncard ≤
      R.ncard * (r z' + r t') * (G.induce R).edgeSet.ncard := by
    calc 4 * (G.induce R).edgeSet.ncard * (G.induce R).edgeSet.ncard
        = (2 * (G.induce R).edgeSet.ncard) ^ 2 := by ring
      _ ≤ R.ncard * ∑ x ∈ R.toFinset, r x ^ 2 := hcs
      _ ≤ R.ncard * ((G.induce R).edgeSet.ncard * (r z' + r t')) :=
          Nat.mul_le_mul_left _ hsq
      _ = R.ncard * (r z' + r t') * (G.induce R).edgeSet.ncard := by ring
  have hfinal := Nat.le_of_mul_le_mul_right hmul hpos
  exact ⟨z', hz'R, t', ht'R, hadj, hfinal, hbound⟩

private lemma fin5_no_adj_count {P : Fin 5 → Prop} [DecidablePred P]
    (h : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1))) :
    #(Finset.univ.filter P) ≤ 2 := by
  have hb : ∀ b0 b1 b2 b3 b4 : Bool,
      (!(b0 && b1) && !(b1 && b2) && !(b2 && b3) && !(b3 && b4) && !(b4 && b0)) = true →
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 2 := by
    decide
  have hcond : (!(decide (P 0) && decide (P 1)) && !(decide (P 1) && decide (P 2)) &&
      !(decide (P 2) && decide (P 3)) && !(decide (P 3) && decide (P 4)) &&
      !(decide (P 4) && decide (P 0))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, ← not_and_or]
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩
  have hsum := hb (decide (P 0)) (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) hcond
  have hcard : #(Finset.univ.filter P) =
      (if decide (P 0) then 1 else 0) + (if decide (P 1) then 1 else 0) +
      (if decide (P 2) then 1 else 0) + (if decide (P 3) then 1 else 0) +
      (if decide (P 4) then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp [Nat.add_assoc]
  omega

private lemma c5_properties {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (R : Set V) (q : Fin 5 → V)
    (hq : ∀ i : Fin 5, q i ∈ R ∧ G.Adj (q i) (q (i + 1))) :
    (∀ i : Fin 5, q i ∈ R ∧ G.Adj (q i) (q (i + 1)) ∧ ¬ G.Adj (q i) (q (i + 2))) ∧
    Function.Injective q ∧
    (∑ i : Fin 5, (G.neighborSet (q i)).ncard) ≤ 2 * Fintype.card V ∧
    (∑ i : Fin 5, (G.neighborSet (q i) ∩ R).ncard) ≤ 2 * R.ncard := by
  classical
  have hno2 : ∀ i : Fin 5, ¬ G.Adj (q i) (q (i + 2)) := by
    intro i hadj
    have h1 := (hq i).2
    have h2 := (hq (i + 1)).2
    rw [add_assoc, show (1 + 1 : Fin 5) = 2 from rfl] at h2
    exact not_adj_of_cliqueFree3 hTF h1 h2 hadj
  have hinj : Function.Injective q := by
    intro i j hij
    have hstep : ∀ k : Fin 5, q k ≠ q (k + 1) ∧ q k ≠ q (k + 2) := by
      intro k
      refine ⟨fun heq => G.ne_of_adj (hq k).2 heq, fun heq => ?_⟩
      have h1 := (hq (k + 2)).2
      have h2 := (hq (k + 3)).2
      have h3 := (hq (k + 4)).2
      rw [add_assoc, show (2 + 1 : Fin 5) = 3 from rfl] at h1
      rw [add_assoc, show (3 + 1 : Fin 5) = 4 from rfl] at h2
      rw [add_assoc, show (4 + 1 : Fin 5) = 0 from rfl, add_zero, heq] at h3
      exact not_adj_of_cliqueFree3 hTF h1 h2 h3.symm
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq]
    all_goals first
      | rfl
      | exact absurd hij (hstep _).1
      | exact absurd hij.symm (hstep _).1
      | exact absurd hij (hstep _).2
      | exact absurd hij.symm (hstep _).2
  have hpt : ∀ x : V, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) ≤ 2 := by
    intro x
    refine fin5_no_adj_count fun i ⟨h0, h1⟩ => ?_
    exact not_adj_of_cliqueFree3 hTF h0 (hq i).2 h1
  have hd_sum : (∑ i : Fin 5, (G.neighborSet (q i)).ncard) ≤ 2 * Fintype.card V := by
    have hrewrite : ∀ i : Fin 5,
        (G.neighborSet (q i)).ncard = ∑ x : V, if G.Adj x (q i) then 1 else 0 := by
      intro i
      rw [Set.ncard_eq_toFinset_card']
      have hsf : (G.neighborSet (q i)).toFinset = Finset.univ.filter (fun x => G.Adj x (q i)) := by
        ext x
        simp [SimpleGraph.mem_neighborSet, G.adj_comm]
      rw [hsf, Finset.card_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc ∑ x : V, ∑ i : Fin 5, (if G.Adj x (q i) then 1 else 0)
        = ∑ x : V, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hr_sum : (∑ i : Fin 5, (G.neighborSet (q i) ∩ R).ncard) ≤ 2 * R.ncard := by
    have hrewrite : ∀ i : Fin 5,
        (G.neighborSet (q i) ∩ R).ncard = ∑ x ∈ R.toFinset, if G.Adj x (q i) then 1 else 0 := by
      intro i
      rw [r_eq_card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [G.adj_comm]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc ∑ x ∈ R.toFinset, ∑ i : Fin 5, (if G.Adj x (q i) then 1 else 0)
        = ∑ x ∈ R.toFinset, #(Finset.univ.filter (fun i : Fin 5 => G.Adj x (q i))) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x ∈ R.toFinset, 2 := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * R.ncard := by simp [Set.ncard_eq_toFinset_card', mul_comm]
  exact ⟨fun i => ⟨(hq i).1, (hq i).2, hno2 i⟩, hinj, hd_sum, hr_sum⟩

private lemma walk_not_nodup_split {W : Type} {H : SimpleGraph W} :
    ∀ {a b : W} (w : H.Walk a b), ¬ w.support.Nodup →
      ∃ x : W, ∃ w₁ : H.Walk a x, ∃ c : H.Walk x x, ∃ w₂ : H.Walk x b,
        1 ≤ c.length ∧ w₁.length + c.length + w₂.length = w.length := by
  classical
  intro a b w hnd
  induction w with
  | nil => exact absurd (List.nodup_singleton _) hnd
  | @cons a u b h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    by_cases ha : a ∈ q.support
    · refine ⟨a, .nil, .cons h (q.takeUntil a ha), q.dropUntil a ha, ?_, ?_⟩
      · simp
      · have hlen := congrArg SimpleGraph.Walk.length (q.take_spec ha)
        rw [SimpleGraph.Walk.length_append] at hlen
        simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
        omega
    · have hnd' : ¬ q.support.Nodup := fun hq => hnd ⟨ha, hq⟩
      obtain ⟨x, w₁, c, w₂, hc, hlen⟩ := ih hnd'
      exact ⟨x, .cons h w₁, c, w₂, hc, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma walk_min_edge {W : Type} {H : SimpleGraph W} (f : W → ℕ) :
    ∀ {a b : W} (w : H.Walk a b), 0 < w.length →
      ∃ x y : W, H.Adj x y ∧
        w.length * (f x + f y) + f a + f b ≤ 2 * (w.support.map f).sum := by
  intro a b w hw
  induction w with
  | nil => simp at hw
  | @cons a c b hadj q ih =>
    cases q with
    | nil =>
      refine ⟨a, c, hadj, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add, one_mul,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      omega
    | @cons c d b' hadj' q' =>
      set q2 := SimpleGraph.Walk.cons hadj' q'
      have hqpos : 0 < q2.length := by simp [q2]
      obtain ⟨x', y', hxy', hle⟩ := ih hqpos
      by_cases hcmp : f a + f c ≤ f x' + f y'
      · refine ⟨a, c, hadj, ?_⟩
        have hm : q2.length * (f a + f c) ≤ q2.length * (f x' + f y') :=
          Nat.mul_le_mul_left _ hcmp
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          List.map_cons, List.sum_cons]
        rw [add_mul, one_mul]
        omega
      · refine ⟨x', y', hxy', ?_⟩
        have hlt : f x' + f y' ≤ f a + f c := by omega
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons,
          List.map_cons, List.sum_cons]
        rw [add_mul, one_mul]
        omega

private lemma three_part_min_odd_walk {W : Type} {H : SimpleGraph W}
    (m : ℕ) (hm_odd : Odd m)
    (hmin : ∀ u' : W, ∀ p' : H.Walk u' u', Odd p'.length → m ≤ p'.length)
    (hTF : ∀ {x y z : W}, H.Adj x y → H.Adj y z → ¬ H.Adj x z)
    {x a b c : W} (hxa : H.Adj x a) (hxb : H.Adj x b) (hxc : H.Adj x c)
    (w1 : H.Walk a b) (w2 : H.Walk b c) (w3 : H.Walk c a)
    (hw1 : 1 ≤ w1.length) (hw2 : 1 ≤ w2.length) (hw3 : 1 ≤ w3.length)
    (hsum : w1.length + w2.length + w3.length = m) : False := by
  have hge2 : ∀ {u v : W} (w : H.Walk u v),
      H.Adj x u → H.Adj x v → 1 ≤ w.length → 2 ≤ w.length := by
    intro u v w hxu hxv hw1'
    by_contra! hlt
    have hlen1 : w.length = 1 := by omega
    cases w with
    | nil => simp at hw1'
    | @cons u v' v huv q =>
      cases q with
      | nil => exact hTF hxu huv hxv
      | cons _ _ => simp at hlen1
  have d1 : 2 ≤ w1.length := hge2 w1 hxa hxb hw1
  have d2 : 2 ≤ w2.length := hge2 w2 hxb hxc hw2
  have d3 : 2 ≤ w3.length := hge2 w3 hxc hxa hw3
  have check_branch : ∀ {u v : W} (w : H.Walk u v),
      H.Adj x u → H.Adj x v → Odd w.length → w.length + 4 ≤ m → False := by
    intro u v w hxu hxv hw_odd hbound
    let cyc : H.Walk x x := (SimpleGraph.Walk.cons hxu w).concat hxv.symm
    have hcyc_len : cyc.length = w.length + 2 := by
      simp [cyc, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
    have hcyc_odd : Odd cyc.length := by
      rw [hcyc_len]
      exact hw_odd.add_even (by decide)
    have hle := hmin x cyc hcyc_odd
    omega
  by_cases o1 : Odd w1.length
  · exact check_branch w1 hxa hxb o1 (by omega)
  · by_cases o2 : Odd w2.length
    · exact check_branch w2 hxb hxc o2 (by omega)
    · have o3 : Odd w3.length := by
        rw [Nat.odd_iff] at hm_odd ⊢
        have e1 : w1.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp o1; omega
        have e2 : w2.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp o2; omega
        omega
      exact check_branch w3 hxc hxa o3 (by omega)

private lemma odd_girth_ge7_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (R : Set V)
    (hnb : ¬ (G.induce R).Colorable 2)
    (hnoC5 : ¬ ∃ q : Fin 5 → V, ∀ i, q i ∈ R ∧ G.Adj (q i) (q (i + 1))) :
    ∃ z ∈ R, ∃ t ∈ R, G.Adj z t ∧
      7 * ((G.neighborSet z ∩ R).ncard + (G.neighborSet t ∩ R).ncard) ≤ 4 * R.ncard := by
  classical
  let H := G.induce R
  have hex : ∃ m : ℕ, Odd m ∧ ∃ u : R, ∃ p : H.Walk u u, p.length = m := by
    by_contra! hall
    apply hnb
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    rw [← Nat.not_odd_iff_even]
    intro ho
    exact hall w.length ho u w rfl
  set m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_odd : Odd m := hm_spec.1
  obtain ⟨u, p, hp_len⟩ := hm_spec.2
  change p.length = m at hp_len
  have hmin : ∀ u' : R, ∀ p' : H.Walk u' u', Odd p'.length → m ≤ p'.length := by
    intro u' p' hp'
    exact Nat.find_min' hex ⟨hp', u', p', rfl⟩
  have hm_ge7 : 7 ≤ m := by
    by_contra! hlt
    have hm1 : m ≠ 1 := by
      intro h1
      rw [h1] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v _ huv q =>
        cases q with
        | nil => exact H.loopless.irrefl u huv
        | cons _ _ => simp at hp_len
    have hm3 : m ≠ 3 := by
      intro h3
      rw [h3] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v1 _ h01 q1 =>
        cases q1 with
        | nil => simp at hp_len
        | @cons _ v2 _ h12 q2 =>
          cases q2 with
          | nil => simp at hp_len
          | @cons _ u' _ h20 q3 =>
            cases q3 with
            | nil => exact not_adj_of_cliqueFree3 hTF h01 h12 h20.symm
            | cons _ _ => simp at hp_len
    have hm5 : m ≠ 5 := by
      intro h5
      rw [h5] at hp_len
      cases p with
      | nil => simp at hp_len
      | @cons _ v1 _ h01 p1 =>
        cases p1 with
        | nil => simp at hp_len
        | @cons _ v2 _ h12 p2 =>
          cases p2 with
          | nil => simp at hp_len
          | @cons _ v3 _ h23 p3 =>
            cases p3 with
            | nil => simp at hp_len
            | @cons _ v4 _ h34 p4 =>
              cases p4 with
              | nil => simp at hp_len
              | @cons _ u' _ h40 p5 =>
                cases p5 with
                | cons _ _ => simp at hp_len
                | nil =>
                  apply hnoC5
                  refine ⟨![u.1, v1.1, v2.1, v3.1, v4.1], fun i => ?_⟩
                  fin_cases i
                  · exact ⟨u.2, h01⟩
                  · exact ⟨v1.2, h12⟩
                  · exact ⟨v2.2, h23⟩
                  · exact ⟨v3.2, h34⟩
                  · exact ⟨v4.2, h40⟩
    have hparity := hm_odd
    rw [Nat.odd_iff] at hparity
    omega
  have hp_ne_nil : ¬ p.Nil := by
    intro hnil
    rw [hnil.length_eq_zero] at hp_len
    omega
  have hp_tail_nodup : p.support.tail.Nodup := by
    by_contra hnd
    rcases p with _ | ⟨hadj, q⟩
    · simp at hp_len; omega
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      obtain ⟨x, w₁, c, w₂, hc1, hlen⟩ := walk_not_nodup_split q hnd
      let p' : H.Walk u u := (SimpleGraph.Walk.cons hadj w₁).append w₂
      have hp'len : p'.length + c.length = m := by
        simp only [p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        rw [SimpleGraph.Walk.length_cons] at hp_len
        omega
      have hp'pos : 1 ≤ p'.length := by simp [p']
      have hc_lt : c.length < m := by omega
      have hp'_lt : p'.length < m := by omega
      by_cases hc_odd : Odd c.length
      · exact absurd (hmin x c hc_odd) (not_le.mpr hc_lt)
      · have hp'_odd : Odd p'.length := by
          rw [Nat.odd_iff] at hm_odd ⊢
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hc_odd
          omega
        exact absurd (hmin u p' hp'_odd) (not_le.mpr hp'_lt)
  let C : Finset R := p.support.tail.toFinset
  have hH_TF : ∀ {x y z : R}, H.Adj x y → H.Adj y z → ¬ H.Adj x z :=
    fun hxy hyz hxz => not_adj_of_cliqueFree3 hTF hxy hyz hxz
  have hlen_pos_of_ne : ∀ {a b : R} (w : H.Walk a b), a ≠ b → 1 ≤ w.length := by
    intro a b w hab
    cases w with
    | nil => exact absurd rfl hab
    | cons _ _ => simp
  have hC_nbr : ∀ x : R, #(C.filter (H.Adj x)) ≤ 2 := by
    intro x
    by_contra! h3
    let Sx := C.filter (H.Adj x)
    have hSx_card : 2 < Sx.card := h3
    have hpos1 : Sx.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hpos1
    have hca := Finset.card_erase_of_mem ha
    have hpos2 : (Sx.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb'⟩ := hpos2
    have hcb := Finset.card_erase_of_mem hb'
    have hpos3 : ((Sx.erase a).erase b).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc'⟩ := hpos3
    have hab : a ≠ b := (Finset.mem_erase.mp hb').1.symm
    have hbc : b ≠ c := (Finset.mem_erase.mp hc').1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm
    have hb := (Finset.mem_erase.mp hb').2
    have hc := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
    obtain ⟨haC, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbC, hxb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcC, hxc⟩ := Finset.mem_filter.mp hc
    have ha_sup : a ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp haC)
    have hb_sup : b ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hbC)
    have hc_sup : c ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hcC)
    let p1 := p.rotate a ha_sup
    have hp1_len : p1.length = m := by simp [p1, hp_len]
    have hb1 : b ∈ p1.support := (SimpleGraph.Walk.mem_support_rotate_iff p a ha_sup).mpr hb_sup
    have hc1 : c ∈ p1.support := (SimpleGraph.Walk.mem_support_rotate_iff p a ha_sup).mpr hc_sup
    let w0 := p1.takeUntil b hb1
    let p2 := p1.dropUntil b hb1
    have hspec : w0.append p2 = p1 := p1.take_spec hb1
    have hsum12 : w0.length + p2.length = m := by
      rw [← hp1_len, ← hspec, SimpleGraph.Walk.length_append]
    have hc_mem : c ∈ w0.support ∨ c ∈ p2.support := by
      rw [← SimpleGraph.Walk.mem_support_append_iff, hspec]
      exact hc1
    rcases hc_mem with hcw0 | hcp2
    · let w1 := w0.takeUntil c hcw0
      let w2 := w0.dropUntil c hcw0
      have hspec0 : w1.append w2 = w0 := w0.take_spec hcw0
      have hlen0 : w1.length + w2.length = w0.length := by
        rw [← hspec0, SimpleGraph.Walk.length_append]
      exact three_part_min_odd_walk m hm_odd hmin hH_TF hxa hxc hxb w1 w2 p2
        (hlen_pos_of_ne w1 hac) (hlen_pos_of_ne w2 hbc.symm) (hlen_pos_of_ne p2 hab.symm)
        (by omega)
    · let w2 := p2.takeUntil c hcp2
      let w3 := p2.dropUntil c hcp2
      have hspec2 : w2.append w3 = p2 := p2.take_spec hcp2
      have hlen2 : w2.length + w3.length = p2.length := by
        rw [← hspec2, SimpleGraph.Walk.length_append]
      exact three_part_min_odd_walk m hm_odd hmin hH_TF hxa hxb hxc w0 w2 w3
        (hlen_pos_of_ne w0 hab) (hlen_pos_of_ne w2 hbc) (hlen_pos_of_ne w3 hac.symm)
        (by omega)
  have hsumC : ∑ v ∈ C, H.degree v ≤ 2 * R.ncard := by
    have hdeg_sum : ∀ v ∈ C, H.degree v = ∑ x : R, if H.Adj x v then 1 else 0 := by
      intro v _
      rw [SimpleGraph.degree, ← Finset.card_filter]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
    rw [Finset.sum_congr rfl hdeg_sum, Finset.sum_comm]
    calc ∑ x : R, ∑ v ∈ C, (if H.Adj x v then 1 else 0)
        = ∑ x : R, #(C.filter (H.Adj x)) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _x : R, 2 := Finset.sum_le_sum fun x _ => hC_nbr x
      _ = 2 * Fintype.card R := by simp [mul_comm]
      _ = 2 * R.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hdeg_r : ∀ v : R, H.degree v = (G.neighborSet v.1 ∩ R).ncard := by
    intro v
    rw [r_eq_card_filter, SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ R))]
    congr 1
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset,
      Function.Embedding.coe_subtype, Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, hadj⟩
    · rintro ⟨hy, hadj⟩
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
  obtain ⟨z0, t0, hzt0, hmin_edge⟩ := walk_min_edge (fun v => H.degree v) p (by omega)
  have hsup_eq : p.support = u :: p.support.tail := by
    cases p with
    | nil => simp at hp_ne_nil
    | cons _ _ => rfl
  have hmap_sum : (p.support.map (fun v => H.degree v)).sum = H.degree u + ∑ v ∈ C, H.degree v := by
    rw [hsup_eq, List.map_cons, List.sum_cons, ← List.sum_toFinset _ hp_tail_nodup]
  rw [hmap_sum, hp_len] at hmin_edge
  have h7 : 7 * (H.degree z0 + H.degree t0) ≤ 4 * R.ncard := by
    have hmul : 7 * (H.degree z0 + H.degree t0) ≤ m * (H.degree z0 + H.degree t0) :=
      Nat.mul_le_mul_right _ hm_ge7
    omega
  rw [hdeg_r z0, hdeg_r t0] at h7
  exact ⟨z0.1, z0.2, t0.1, t0.2, hzt0, h7⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v a b c z' t' : V) (q : Fin 5 → V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let M := fun k : ℕ => ∑ x, d x^k
  let E := fun X : Set V => (G.induce X).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  let T := N a ∪ N b ∪ N c
  let r := fun x => (N x ∩ R).ncard
  G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
  n*e ≤ 2*M 2 → 11240*M 2+931*n^3 < 14163*n*e →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*M 2+n^3 → 3*n*M 2+8*e^2 < 2*n^2*e+6*M 3 →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
  (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
  n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n →
  249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard → 2*T.ncard^2 < 25*E T →
  (16 ≤ n → ∃ w₀ w₁ w₂ w₃, w₀ ≠ w₂ ∧ w₁ ≠ w₃ ∧ G.Adj w₀ w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ ∧ G.Adj w₃ w₀) →
  (∀ x ∈ R, d x+r x < R.ncard) →
  (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n+2*(r x+r y) < 4*R.ncard) →
  z' ∈ R → t' ∈ R → G.Adj z' t' → 4*E R ≤ R.ncard*(r z'+r t') →
  (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → r x+r y ≤ r z'+r t') →
  (∀ i, q i ∈ R ∧ G.Adj (q i) (q (i+1)) ∧ ¬ G.Adj (q i) (q (i+2))) →
  Function.Injective q → (∑ i : Fin 5, d (q i)) ≤ 2*n → (∑ i : Fin 5, r (q i)) ≤ 2*R.ncard →
  (∀ x₀ x₁ : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
      decide (G.Adj x₀ x), decide (G.Adj x₁ x))
    ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
    ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
  False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v a b c z' t' z t : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let M := fun k : ℕ => ∑ x, d x^k
  let E := fun X : Set V => (G.induce X).edgeSet.ncard
  let S := N u ∪ N v
  let R := Set.univ \ S
  let T := N a ∪ N b ∪ N c
  let r := fun x => (N x ∩ R).ncard
  G.CliqueFree 3 → 12 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
  n*e ≤ 2*M 2 → 11240*M 2+931*n^3 < 14163*n*e →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*M 2+n^3 → 3*n*M 2+8*e^2 < 2*n^2*e+6*M 3 →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 87*n < 500*d x) → (∃ x, 4*d x ≤ n) → G.Adj u v →
  (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
  n ≤ 2*S.ncard → 20*S.ncard ≤ 11*n →
  249*n^2 < 22000*E R → 1000*E R < 43*n^2 → 2*S.ncard^2 < 25*E S →
  ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2*T.ncard → 2*T.ncard^2 < 25*E T →
  (16 ≤ n → ∃ w₀ w₁ w₂ w₃, w₀ ≠ w₂ ∧ w₁ ≠ w₃ ∧ G.Adj w₀ w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ ∧ G.Adj w₃ w₀) →
  (∀ x ∈ R, d x+r x < R.ncard) →
  (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n+2*(r x+r y) < 4*R.ncard) →
  z' ∈ R → t' ∈ R → G.Adj z' t' → 4*E R ≤ R.ncard*(r z'+r t') →
  (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → r x+r y ≤ r z'+r t') →
  ¬ (G.induce R).Colorable 2 →
  (¬ ∃ q : Fin 5 → V, ∀ i, q i ∈ R ∧ G.Adj (q i) (q (i+1))) →
  z ∈ R → t ∈ R → G.Adj z t → 7*(r z+r t) ≤ 4*R.ncard →
  (∀ x₀ x₁ : V, let p := fun x => (decide (G.Adj u x), decide (G.Adj v x),
      decide (G.Adj x₀ x), decide (G.Adj x₁ x))
    ∀ w : Bool × Bool × Bool × Bool → ℚ, (∀ i, w i ∈ Set.Icc 0 1) →
    ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ G _ u v a b c
  dsimp only
  intro hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin
    huv hmax hS hsmall hRlo hRhi hES hab hac hbc hT hDT hC4 hlocal hinside hnb hcut
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let S := N u ∪ N v
  let R := Set.univ \ S
  have hER_pos : 0 < (G.induce R).edgeSet.ncard := by
    have : 0 < n := by omega
    nlinarith [hRlo]
  obtain ⟨z', hz'R, t', ht'R, hz't', hER_avg, hER_max⟩ := max_rem_edge G R hER_pos
  by_cases hhasC5 : ∃ q : Fin 5 → V, ∀ i : Fin 5, q i ∈ R ∧ G.Adj (q i) (q (i + 1))
  · obtain ⟨q, hq⟩ := hhasC5
    obtain ⟨hq1, hqinj, hqd, hqr⟩ := c5_properties G hTF R q hq
    exact h1 V G u v a b c z' t' q hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin huv hmax hS hsmall hRlo hRhi hES hab hac hbc hT hDT hC4 hlocal hinside
      hz'R ht'R hz't' hER_avg hER_max hq1 hqinj hqd hqr hcut
  · obtain ⟨z, hzR, t, htR, hzt, h7⟩ := odd_girth_ge7_edge G hTF R hnb hhasC5
    exact h2 V G u v a b c z' t' z t hTF hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub
      hcompl hdeg hmin huv hmax hS hsmall hRlo hRhi hES hab hac hbc hT hDT hC4 hlocal hinside
      hz'R ht'R hz't' hER_avg hER_max hnb hhasC5 hzR htR hzt h7 hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
