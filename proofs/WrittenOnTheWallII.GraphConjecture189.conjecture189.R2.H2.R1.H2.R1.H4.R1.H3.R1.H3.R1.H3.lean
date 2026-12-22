import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Distance and separator lemmas from Graph 189, step
`WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H3.R1.H2`.
The five-edge geodesic argument is from Graph 189, reduction `R1`.

The count uses the even-distance bounds at the separator and its neighbors. Across
the cut, two high-degree vertices avoiding the separator lie at distance four.
When the common-neighbor side has no such vertex, the radius-two neighborhoods on
the other side are counted using their intersection and their edges. -/

-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end
-- Source module Graph189R1Metric
section
open SimpleGraph
open scoped BigOperators
namespace Graph189MixedMetric
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
private def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
private def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
private lemma sum_evenIndicator [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) : G.diam ≤ 5 := by
  have hb' : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end Graph189MixedMetric
end
-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open Graph189MixedMetric
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end
-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
end Graph189PortLabels
end
-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
end Graph189PortDifference
end
-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open Graph189MixedMetric
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
end Graph189TwofoldCover
end
-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end
-- Source module Graph189DeepPairData
section
open SimpleGraph Finset
open Graph189MixedMetric
namespace Graph189DeepCommonPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def Deep (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x : V) : Prop :=
  x∈A ∧ G.secondSmallestDegree ≤ G.degree x ∧ ∀i∈S, ¬G.Adj i x
theorem nearest (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {x y : V} (left : Deep G A S x) (right : Deep G B S y) :
    ∃a∈S,G.dist a x=2 ∧ G.dist a y=2 ∧ G.dist x y=4 := by
  have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  have five : G.dist x y≠5 := by
    intro eq
    rcases five_endpoints hc cap x y eq with h|h
    · exact (not_lt_of_ge left.2.1) h
    · exact (not_lt_of_ge right.2.1) h
  obtain ⟨p,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨a,sa,hit⟩ := sides.meets left.1 right.1 p
  have wt := congrArg Walk.length (Walk.take_spec p hit)
  rw [Walk.length_append] at wt
  have l := G.dist_le (p.takeUntil a hit)
  have r := G.dist_le (p.dropUntil a hit)
  rw [G.dist_comm (u:=x) (v:=a)] at l
  have left0 : G.dist a x≠0 := fun h => Finset.disjoint_left.mp sides.left_cut left.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have right0 : G.dist a y≠0 := fun h => Finset.disjoint_left.mp sides.right_cut right.1 ((hc.dist_eq_zero_iff.mp h) ▸ sa)
  have left1 : G.dist a x≠1 := fun h => left.2.2 a sa (dist_eq_one_iff_adj.mp h)
  have right1 : G.dist a y≠1 := fun h => right.2.2 a sa (dist_eq_one_iff_adj.mp h)
  exact ⟨a,sa,by omega,by omega,by omega⟩
theorem port_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1) {p : V}
    (pa : p∈A) (hit : ∀i∈S,G.Adj p i) :
    (B.filter (fun v => ∃i∈S,G.Adj i v)).card ≤ G.secondSmallestDegree := by
  classical
  let T := B.filter (fun v => ∃i∈S,G.Adj i v)
  have out : p∉T := fun h => Finset.disjoint_left.mp sides.apart pa (mem_filter.mp h).1
  have bound := Graph189TwofoldCover.outside_quota cap T out
  rwa [filter_eq_self.mpr (by
    intro v hv
    obtain ⟨vb,i,si,iv⟩ := mem_filter.mp hv
    rw [Graph189PortDifference.cross_two hc sides pa vb (hit i si) iv]
    decide)] at bound
end Graph189DeepCommonPair
end
-- Source module Graph189SmallMixedOrders
section
open SimpleGraph Finset
namespace Graph189SmallMixedPair
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem total (sides : Graph189CutSides.CutSides G A B S) (size : S.card=2) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪S=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,size,card_univ] at count
end Graph189SmallMixedPair
end
-- Source module Graph189CommonPortQuota
section
open SimpleGraph Finset Graph189DeepCommonPair
open Graph189MixedMetric
namespace Graph189ShallowCommonOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem radius (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (two : 2 ≤ G.vertexConnectivity) {x : V} (_xa : x∈A) (common : ∀i∈S,G.Adj x i)
    (few : (A.filter (fun v => G.dist x v=2)).card≤1) (v : V) (va : v∈A) :
    G.dist x v≤2 := by
  classical
  by_contra! far
  let T := A.filter (fun w => G.dist x w=2)
  let H := G.induce {w : V | w∉T}
  have small : T.card < G.vertexConnectivity := by
    change T.card≤1 at few
    omega
  have con : H.Connected := Graph189CutSides.connected_after_smaller_deletion T small
  have vx : v∉T := fun h => (Nat.ne_of_gt far) (mem_filter.mp h).2
  have xx : x∉T := by simp [T]
  obtain ⟨p⟩ := con ⟨v,vx⟩ ⟨x,xx⟩
  obtain ⟨a,b,⟨aa,fa⟩,nb,e,_⟩ := Graph189CutSides.walk_exits
    (fun w : {w : V | w∉T} => w.val∈A ∧ 2 < G.dist x w.val) p ⟨va,far⟩ (by simp)
  have near := hc.dist_triangle (u:=x) (v:=b.val) (w:=a.val)
  rw [dist_eq_one_iff_adj.mpr (show G.Adj b.val a.val from e.symm)] at near
  rcases sides.cover b.val with ba|bb|bs
  · have dist : G.dist x b.val≤2 := by by_contra! h; exact nb ⟨ba,h⟩
    exact b.property (mem_filter.mpr ⟨ba,by omega⟩)
  · exact sides.no_cross a.val aa b.val bb e
  · rw [dist_eq_one_iff_adj.mpr (common b.val bs)] at near
    omega
end Graph189ShallowCommonOrder
end
-- Source module Graph189MixedDeepCounts
section
open Finset SimpleGraph Graph189DeepCommonPair
open Graph189MixedMetric
namespace Graph189MixedDeepCounts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
def ports (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) :=
  X.filter (fun y => ∃i∈S,G.Adj i y)
theorem nonports (hc : G.Connected) (cap : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B S) (sc : S.card ≤ G.vertexConnectivity)
    {x : V} (deep : Deep G A S x) : (B\ports G B S).card+S.card ≤ G.secondSmallestDegree+1 := by
  classical
  let R := B\ports G B S
  let H := R.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have support : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨si,xi⟩ := mem_filter.mp hi
    exact deep.2.2 i si xi.symm
  have cover : H.filter (fun y => Even (G.dist x y))=H := filter_eq_self.mpr (by
    intro y hh
    obtain ⟨yr,hy⟩ := mem_filter.mp hh
    have low : Deep G B S y := ⟨(mem_sdiff.mp yr).1,hy,fun i si iy =>
      (mem_sdiff.mp yr).2 (mem_filter.mpr ⟨(mem_sdiff.mp yr).1,i,si,iy⟩)⟩
    obtain ⟨_,_,_,_,four⟩ := nearest hc sides cap deep low
    rw [four]; decide)
  have bd := Graph189BoundaryDebit.even_quota hc sides (fun T h =>
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (h.trans_le sc)) cap
    (show H⊆B from (filter_subset _ _).trans sdiff_subset) deep.1
  rw [cover,support,card_empty,Nat.add_zero] at bd
  have few : (R\H).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra diff
    exact (degree_pair (G:=G) u v diff).elim
      (fun high => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩))
      (fun high => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩))
  have pop := card_sdiff_add_card_eq_card (show H⊆R from filter_subset _ _)
  change R.card+S.card ≤ G.secondSmallestDegree+1
  omega
end Graph189MixedDeepCounts
end

namespace Graph189MixedCensus

open SimpleGraph Finset Graph189CutSides Graph189MixedMetric Graph189DeepCommonPair
open Graph189MixedDeepCounts (ports)

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]


private noncomputable def evenOther (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact (univ.filter (fun y => Even (G.dist x y))).erase x

private theorem mem_evenOther {x y : V} :
    y ∈ evenOther G x ↔ y ≠ x ∧ Even (G.dist x y) := by
  classical
  simp [evenOther]

private theorem evenOther_card (cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree + 1) (x : V) :
    (evenOther G x).card ≤ G.secondSmallestDegree := by
  classical
  have self : x ∈ univ.filter (fun y => Even (G.dist x y)) := by simp
  have h := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ G.secondSmallestDegree + 1 at h
  unfold evenOther
  rw [card_erase_of_mem self]
  omega

private theorem two_dist (hc : G.Connected) {x y z : V}
    (ne : x ≠ z) (no : ¬ G.Adj x z) (e : G.Adj x y) (f : G.Adj y z) :
    G.dist x z = 2 := by
  have hi := G.dist_le (Walk.cons e (Walk.cons f Walk.nil))
  change G.dist x z ≤ 2 at hi
  have lo := (hc x z).one_lt_dist_of_ne_of_not_adj ne no
  omega

private theorem cross_dist (hc : G.Connected) {A B S : Finset V}
    (cut : CutSides G A B S) {x y : V} (xa : x ∈ A) (yb : y ∈ B) :
    ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y := by
  obtain ⟨w, hw⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i, hi, hit⟩ := cut.meets xa yb w
  have sum := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append, hw] at sum
  have lo := G.dist_le (w.takeUntil i hit)
  have hi' := G.dist_le (w.dropUntil i hit)
  exact ⟨i, hi, le_antisymm (hc.dist_triangle (v := i)) (by omega)⟩

private theorem high_close (hc : G.Connected) (cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree + 1)
    {x y : V} (hx : G.secondSmallestDegree ≤ G.degree x) (hy : G.secondSmallestDegree ≤ G.degree y) :
    G.dist x y ≤ 4 := by
  have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
    (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
  by_contra! h'
  exact (five_endpoints hc cap x y (by omega)).elim (not_lt_of_ge hx) (not_lt_of_ge hy)

private theorem distinct_high {W : Finset V} (many : 2 ≤ W.card) :
    ∃ x ∈ W, G.secondSmallestDegree ≤ G.degree x := by
  by_contra! no
  have h : W.card ≤ 1 := card_le_one.mpr (fun x hx y hy => by
    by_contra ne
    exact (degree_pair (G := G) x y ne).elim (not_lt_of_ge · (no x hx))
      (not_lt_of_ge · (no y hy)))
  omega

private theorem bound_neighbor (T : Finset V) {x : V} (hx : x ∈ T)
    (h : ∀ y, G.Adj x y → y ∈ T) : G.degree x + 1 ≤ T.card := by
  classical
  have sub : insert x (G.neighborFinset x) ⊆ T := by
    intro y hy
    exact (mem_insert.mp hy).elim (· ▸ hx) (fun hy' => h y ((G.mem_neighborFinset x y).mp hy'))
  simpa [card_insert_of_notMem (G.notMem_neighborFinset_self x)] using card_le_card sub

private theorem side_neighbors {A B S : Finset V} (cut : CutSides G A B S)
    {x : V} (hx : x ∈ A) {y : V} (e : G.Adj x y) :
    y ∈ A ∨ y ∈ S := by
  rcases cut.cover y with ha | hb | hs
  · exact Or.inl ha
  · exact (cut.no_cross _ hx _ hb e).elim
  · exact Or.inr hs

private theorem side_two {A B S : Finset V} (cut : CutSides G A B S) (sz : S.card = 2)
    (minimum : 3 ≤ G.minDegree) : 2 ≤ A.card := by
  obtain ⟨x, hx⟩ := cut.left_nonempty
  have d := bound_neighbor (A ∪ S) (mem_union_left _ hx)
    (fun _ e => mem_union.mpr (side_neighbors cut hx e))
  rw [card_union_of_disjoint cut.left_cut, sz] at d
  have := G.minDegree_le_degree x
  omega

private theorem deep_size {A B S : Finset V} (cut : CutSides G A B S)
    {x : V} (dx : Deep G A S x) : G.secondSmallestDegree + 1 ≤ A.card := by
  have h := bound_neighbor A dx.1 (fun y e => (side_neighbors cut dx.1 e).resolve_right
    (fun ys => dx.2.2 y ys e.symm))
  have := dx.2.1
  omega

private theorem nondeep_count {A S : Finset V} (no : ¬ ∃ x, Deep G A S x) :
    (A \ ports G A S).card ≤ 1 := by
  by_contra! h
  obtain ⟨x,hx,high⟩ := distinct_high (G := G) (by omega : 2 ≤ (A \ ports G A S).card)
  obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
  exact no ⟨x,xa,high,fun i hi a => xn (mem_filter.mpr ⟨xa,i,hi,a⟩)⟩

private theorem even_boundary (hc : G.Connected) {A B S : Finset V}
    (cut : CutSides G A B S) (conn : G.vertexConnectivity = 2) (sz : S.card = 2)
    (cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree + 1)
    {X : Finset V} (sub : X ⊆ A) {v : V} (vb : v ∈ B)
    (each : ∀ x ∈ X, Even (G.dist v x)) :
    X.card + 2 ≤ G.secondSmallestDegree + (Graph189PortLabels.support G S v).card := by
  have h := Graph189BoundaryDebit.even_quota hc cut.swap
    (fun T h => connected_after_smaller_deletion T (by omega)) cap sub vb
  rwa [sz, filter_eq_self.mpr each] at h

private theorem second_in_side (hc : G.Connected) {B : Finset V}
    (conB : (G.induce (B : Set V)).Connected) {v w : V}
    (vb : v ∈ B) (wb : w ∈ B) (ne : v ≠ w) (na : ¬ G.Adj v w) :
    ∃ t ∈ B, G.dist v t = 2 := by
  classical
  let P (x : (B : Set V)) := x.val = v ∨ G.Adj v x.val
  obtain ⟨r⟩ := conB (⟨v,vb⟩ : (B : Set V)) ⟨w,wb⟩
  have out : ¬ P ⟨w,wb⟩ := fun p => p.elim (fun h => ne h.symm) na
  obtain ⟨s,t,hs,ht,e,_⟩ := walk_exits P r (Or.inl rfl) out
  change G.Adj s.val t.val at e
  have vs := hs.resolve_left (fun eq => ht (Or.inr (eq ▸ e)))
  exact ⟨t,t.property,two_dist hc (fun eq => ht (Or.inl eq.symm))
    (fun a => ht (Or.inr a)) vs e⟩

private theorem pair_port_bound {S B : Finset V} {p q : V}
    (pair : S = {p,q}) (ne : p ≠ q) (dis : Disjoint B S)
    (d : G.dist p q = 2) (cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree+1) :
    (B.filter (fun v => Even (G.dist p v))).card +
      (B.filter (fun v => Even (G.dist q v))).card ≤ 2*G.secondSmallestDegree-2 := by
  classical
  have row (x y : V) (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) (dist : G.dist x y = 2) :
      (B.filter (fun v => Even (G.dist x v))).card + 1 ≤ G.secondSmallestDegree := by
    let T := B.filter (fun v => Even (G.dist x v))
    have no : y ∉ T := fun h => disjoint_left.mp dis (mem_filter.mp h).1 ys
    have sub : insert y T ⊆ evenOther G x := by
      intro v hv
      apply mem_evenOther.mpr
      rcases mem_insert.mp hv with rfl | hv'
      · exact ⟨xy.symm, by simp [dist]⟩
      obtain ⟨vb,ev⟩ := mem_filter.mp hv'
      exact ⟨fun eq => disjoint_left.mp dis vb (eq.symm ▸ xs),ev⟩
    have h := (card_le_card sub).trans (evenOther_card cap x)
    rwa [card_insert_of_notMem no] at h
  have hp := row p q (by simp [pair]) (by simp [pair]) ne d
  rw [dist_comm] at d
  have hq := row q p (by simp [pair]) (by simp [pair]) ne.symm d
  omega


private theorem card_add_le {X Y Z : Finset V}
    (dis : Disjoint X Y) (hx : X ⊆ Z) (hy : Y ⊆ Z) :
    X.card + Y.card ≤ Z.card := by
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset hx hy)

private theorem add_even (cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree+1) {v : V} {X Y : Finset V}
    (dis : Disjoint X Y) (hx : X ⊆ evenOther G v) (hy : Y ⊆ evenOther G v) :
    X.card + Y.card ≤ G.secondSmallestDegree :=
  (card_add_le dis hx hy).trans (evenOther_card cap v)

private theorem card_cover {X Y Z : Finset V} (cov : ∀ x ∈ Z, x ∈ X ∨ x ∈ Y) :
    Z.card ≤ X.card + Y.card :=
  (card_le_card (fun x hx => mem_union.mpr (cov x hx))).trans (card_union_le _ _)

private theorem count_low (X : Finset V) :
    (X.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card + 1 ≥ X.card := by
  classical
  let H := X.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have rem : (X \ H).card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    by_contra ne
    obtain ⟨hx,hxn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hyn⟩ := mem_sdiff.mp hy
    exact (degree_pair (G := G) x y ne).elim (fun h => hxn (mem_filter.mpr ⟨hx,h⟩))
      (fun h => hyn (mem_filter.mpr ⟨hy,h⟩)))
  have split := card_sdiff_add_card_eq_card (show H ⊆ X from filter_subset _ _)
  change X.card ≤ H.card + 1
  omega

private structure Mixed (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (p q : V) : Prop where
  conn : G.Connected
  cap : ∀ x, G.distEven x ≤ G.secondSmallestDegree + 1
  seven : 7 ≤ G.secondSmallestDegree
  minimum : 3 ≤ G.minDegree
  connectivity : G.vertexConnectivity = 2
  cut : CutSides G A B {p,q}
  conA : (G.induce (A : Set V)).Connected
  conB : (G.induce (B : Set V)).Connected
  ne : p ≠ q
  nonedge : ¬ G.Adj p q
  common : ∃ u ∈ A, G.Adj u p ∧ G.Adj u q
  privateB : ∀ v ∈ B, ¬ (G.Adj v p ∧ G.Adj v q)

variable {A B : Finset V} {p q : V}

private theorem Mixed.swap_ports (h : Mixed G A B p q) : Mixed G A B q p where
  conn := h.conn
  cap := h.cap
  seven := h.seven
  minimum := h.minimum
  connectivity := h.connectivity
  cut := by simpa only [Finset.pair_comm q p] using h.cut
  conA := h.conA
  conB := h.conB
  ne := h.ne.symm
  nonedge := fun e => h.nonedge e.symm
  common := by obtain ⟨u,ua,up,uq⟩ := h.common; exact ⟨u,ua,uq,up⟩
  privateB := fun v vb vpq => h.privateB v vb ⟨vpq.2,vpq.1⟩

private abbrev contacts (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p : V) :=
  X.filter (G.Adj p)

private noncomputable def evenIn (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X ∩ evenOther G v

private theorem mem_evenIn {X : Finset V} {v x : V} :
    x ∈ evenIn G X v ↔ x ∈ X ∧ x ≠ v ∧ Even (G.dist v x) := by
  classical
  simp [evenIn,mem_evenOther]

private theorem Mixed.pairDist (h : Mixed G A B p q) : G.dist p q = 2 := by
  obtain ⟨u,_,up,uq⟩ := h.common
  exact two_dist h.conn h.ne h.nonedge up.symm uq

private theorem Mixed.marks_eq (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ports G X {p,q} = contacts G X p ∪ contacts G X q := by
  ext x
  simp [ports, and_or_left]

private theorem Mixed.contact (h : Mixed G A B p q) :
    ∃ v ∈ contacts G B p, ¬G.Adj v q := by
  obtain ⟨v,vb,vp⟩ := (h.cut.contacts_of_minimum
    (fun T lt => connected_after_smaller_deletion T (by simpa [h.ne,h.connectivity] using lt))
    (i := p) (by simp)).2
  exact ⟨v,mem_filter.mpr ⟨vb,vp.symm⟩,fun vq => h.privateB v vb ⟨vp,vq⟩⟩

private theorem Mixed.boundary (h : Mixed G A B p q) {X : Finset V} (sub : X ⊆ A)
    {v : V} (hv : v ∈ contacts G B p) (each : ∀ x ∈ X, Even (G.dist v x)) :
    X.card + 1 ≤ G.secondSmallestDegree := by
  obtain ⟨vb,pv⟩ := mem_filter.mp hv
  have vq : ¬G.Adj v q := fun vq => h.privateB v vb ⟨pv.symm,vq⟩
  have eq : Graph189PortLabels.support G {p,q} v = {p} := by
    ext x
    simp [Graph189PortLabels.support]
    constructor
    · rintro ⟨rfl | rfl, e⟩
      · rfl
      · exact (vq e).elim
    · rintro rfl
      exact ⟨Or.inl rfl,pv.symm⟩
  have bd := even_boundary h.conn h.cut h.connectivity (by simp [h.ne]) h.cap sub vb each
  rw [eq,card_singleton] at bd
  omega

private theorem Mixed.cross_marks_even (h : Mixed G A B p q) {v x : V}
    (vB : v ∈ contacts G B p) (xA : x ∈ contacts G A p) :
    G.dist v x = 2 := by
  obtain ⟨vb,pv⟩ := mem_filter.mp vB
  obtain ⟨xa,px⟩ := mem_filter.mp xA
  exact Graph189PortDifference.cross_two h.conn h.cut.swap vb xa pv.symm px

private theorem Mixed.aMarkBound (h : Mixed G A B p q) :
    (contacts G A p).card + 1 ≤ G.secondSmallestDegree := by
  obtain ⟨v,vp,_⟩ := h.contact
  apply h.boundary (filter_subset _ _) vp
  intro x hx
  simp [h.cross_marks_even vp hx]

private theorem Mixed.bMarkBound (h : Mixed G A B p q) :
    (ports G B {p,q}).card ≤ G.secondSmallestDegree := by
  obtain ⟨u,ua,up,uq⟩ := h.common
  apply port_bound h.conn h.cut h.cap ua
  intro i hi
  rcases (show i = p ∨ i = q by simpa using hi) with rfl | rfl
  · exact up
  · exact uq

private theorem Mixed.contact_counts (h : Mixed G A B p q) :
    (ports G A {p,q}).card + (contacts G A p ∩ contacts G A q).card =
      (contacts G A p).card + (contacts G A q).card ∧
    1 ≤ (contacts G A p ∩ contacts G A q).card := by
  constructor
  · rw [Mixed.marks_eq]
    exact card_union_add_card_inter _ _
  · obtain ⟨u,ua,up,uq⟩ := h.common
    exact card_pos.mpr ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨ua,up.symm⟩,
      mem_filter.mpr ⟨ua,uq.symm⟩⟩⟩

private theorem Mixed.bCounts (h : Mixed G A B p q) :
    (ports G B {p,q}).card = (contacts G B p).card + (contacts G B q).card := by
  rw [Mixed.marks_eq]
  apply card_union_of_disjoint
  exact disjoint_left.mpr (fun x xp xq =>
    h.privateB x (mem_filter.mp xp).1 ⟨(mem_filter.mp xp).2.symm,(mem_filter.mp xq).2.symm⟩)

private theorem Mixed.fullPortBudget (h : Mixed G A B p q) :
    (evenIn G A p).card + (evenIn G A q).card +
      (evenIn G B p).card + (evenIn G B q).card ≤ 2*G.secondSmallestDegree-2 := by
  classical
  have s (v : V) : A.filter (fun x => Even (G.dist v x)) ∪
      B.filter (fun x => Even (G.dist v x)) = (A ∪ B).filter (fun x => Even (G.dist v x)) := by
    ext x
    simp [or_and_right]
  have eq (X : Finset V) (v : V) (nv : v ∉ X) :
      evenIn G X v = X.filter (fun x => Even (G.dist v x)) := by
    ext x
    simp only [mem_evenIn,mem_filter]
    constructor
    · tauto
    · rintro ⟨hx,ex⟩
      exact ⟨hx,fun e => nv (e ▸ hx),ex⟩
  rw [eq A p (fun a => disjoint_left.mp h.cut.left_cut a (by simp)),
    eq A q (fun a => disjoint_left.mp h.cut.left_cut a (by simp)),
    eq B p (fun b => disjoint_left.mp h.cut.right_cut b (by simp)),
    eq B q (fun b => disjoint_left.mp h.cut.right_cut b (by simp))]
  have bound := pair_port_bound (S := {p,q}) rfl h.ne
    (disjoint_union_left.mpr ⟨h.cut.left_cut,h.cut.right_cut⟩) h.pairDist h.cap
  rw [← s p, ← s q, card_union_of_disjoint (h.cut.apart.mono (filter_subset _ _) (filter_subset _ _)),
    card_union_of_disjoint (h.cut.apart.mono (filter_subset _ _) (filter_subset _ _))] at bound
  omega

private theorem Mixed.aUpperMarks (h : Mixed G A B p q) :
    (ports G A {p,q}).card ≤ 2*G.secondSmallestDegree-3 := by
  have hp := h.aMarkBound
  have hq := h.swap_ports.aMarkBound
  obtain ⟨hs,hc⟩ := h.contact_counts
  omega

private theorem Mixed.common_all (h : Mixed G A B p q) {u : V}
    (ua : u ∈ A) (up : G.Adj u p) (uq : G.Adj u q)
    (rich : G.secondSmallestDegree-1 ≤ (ports G B {p,q}).card) :
    (A.filter (fun x => x ≠ u ∧ ¬G.Adj u x)).card + (ports G B {p,q}).card ≤ G.secondSmallestDegree := by
  classical
  let T := A.filter (fun x => x ≠ u ∧ ¬G.Adj u x)
  let P := ports G B {p,q}
  have eP : P ⊆ evenOther G u := by
    change ports G B {p,q} ⊆ evenOther G u
    rw [Mixed.marks_eq]
    intro x hx
    rcases mem_union.mp hx with hp | hq
    · obtain ⟨xb,px⟩ := mem_filter.mp hp
      exact mem_evenOther.mpr ⟨fun e => disjoint_left.mp h.cut.apart ua (e ▸ xb),
        by simp [Graph189PortDifference.cross_two h.conn h.cut ua xb up px]⟩
    · obtain ⟨xb,qx⟩ := mem_filter.mp hq
      exact mem_evenOther.mpr ⟨fun e => disjoint_left.mp h.cut.apart ua (e ▸ xb),
        by simp [Graph189PortDifference.cross_two h.conn h.cut ua xb uq qx]⟩
  let D := A.filter (fun x => G.dist u x = 2)
  have ds : D ⊆ evenOther G u := by
    intro x hx
    have dt := (mem_filter.mp hx).2
    exact mem_evenOther.mpr ⟨by rintro rfl; simp at dt, by simp [dt]⟩
  have apart : Disjoint D P := h.cut.apart.mono (filter_subset _ _) (filter_subset _ _)
  have sm := add_even h.cap apart ds eP
  have r : G.secondSmallestDegree-1 ≤ P.card := rich
  have vc := h.connectivity
  have rad := Graph189ShallowCommonOrder.radius h.conn h.cut (by omega : 2 ≤ G.vertexConnectivity)
    ua (fun i hi => by
      rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
      · exact up
      · exact uq) (by change D.card ≤ 1; omega)
  have sub : T ⊆ D := fun x hx => by
    obtain ⟨xa,xu,no⟩ := mem_filter.mp hx
    have lo := (h.conn u x).one_lt_dist_of_ne_of_not_adj xu.symm no
    exact mem_filter.mpr ⟨xa,by have := rad x xa; omega⟩
  have := card_le_card sub
  change T.card + P.card ≤ G.secondSmallestDegree
  omega


private theorem Mixed.nn (h : Mixed G A B p q) (X : Finset V)
    (dis : Disjoint X ({p,q} : Finset V)) {v : V} (hx : v ∈ X) :
    v ≠ p ∧ v ≠ q := by
  constructor <;> (rintro rfl; exact disjoint_left.mp dis hx (by simp))

private theorem Mixed.farB_dist (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) (far : G.dist q v ≠ 2) : G.dist q v = 3 := by
  obtain ⟨vb,pv⟩ := mem_filter.mp vp
  have ne := (h.nn B h.cut.right_cut vb).2.symm
  have lo := (h.conn q v).one_lt_dist_of_ne_of_not_adj ne
    (fun qv => h.privateB v vb ⟨pv.symm,qv.symm⟩)
  have hi := h.conn.dist_triangle (u := q) (v := p) (w := v)
  rw [G.dist_comm (u := q) (v := p), h.pairDist, dist_eq_one_iff_adj.mpr pv] at hi
  omega

private noncomputable abbrev missedMarks (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p q : V) :=
  contacts G A q \ (contacts G A p ∪ evenIn G A p)

private noncomputable abbrev nearMarks (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p : V) (q : V) :=
  (contacts G X q) ∩ evenIn G X p

private theorem Mixed.mark_trichotomy (_h : Mixed G A B p q) :
    (contacts G A p).card + (missedMarks G A p q).card +
      (nearMarks G A p q).card = (ports G A {p,q}).card := by
  classical
  have no : Disjoint (contacts G A p) (evenIn G A p) := disjoint_left.mpr (by
    intro x xp xe
    have d := dist_eq_one_iff_adj.mpr (mem_filter.mp xp).2
    simpa [d] using (mem_evenIn.mp xe).2.2)
  have eq : contacts G A p ∪ (missedMarks G A p q ∪ nearMarks G A p q) =
      ports G A {p,q} := by
    rw [Mixed.marks_eq]
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    by_cases ha : x ∈ contacts G A p
    · simp [ha]
    · by_cases he : x ∈ evenIn G A p <;> simp [ha,he]
  have d1 : Disjoint (missedMarks G A p q) (nearMarks G A p q) :=
    disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_inter.mp hy).2))
  have d2 : Disjoint (contacts G A p) (missedMarks G A p q ∪ nearMarks G A p q) :=
    disjoint_left.mpr (fun x hx hy => (mem_union.mp hy).elim
      (fun hm => (mem_sdiff.mp hm).2 (mem_union_left _ hx))
      (fun hn => disjoint_left.mp no hx (mem_inter.mp hn).2))
  have e := congrArg Finset.card eq
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at e
  omega

private theorem Mixed.far_marks_even (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) (far : G.dist q v ≠ 2)
    {x : V} (hx : x ∈ missedMarks G A p q) : G.dist v x = 4 := by
  obtain ⟨vb,pv⟩ := mem_filter.mp vp
  obtain ⟨xq,xn⟩ := mem_sdiff.mp hx
  obtain ⟨xa,qx⟩ := mem_filter.mp xq
  have vq : G.dist v q = 3 := by rw [dist_comm]; exact h.farB_dist vp far
  have px : ¬ G.Adj p x := fun a => xn (mem_union_left _ (mem_filter.mpr ⟨xa,a⟩))
  have np := (h.nn A h.cut.left_cut xa).1
  have lo := (h.conn p x).one_lt_dist_of_ne_of_not_adj np.symm px
  have not2 : G.dist p x ≠ 2 := fun d =>
    xn (mem_union_right _ (mem_evenIn.mpr ⟨xa,np,by simp [d]⟩))
  have hi := h.conn.dist_triangle (u := v) (v := q) (w := x)
  rw [vq,dist_eq_one_iff_adj.mpr qx] at hi
  obtain ⟨i,hiS,eq⟩ := cross_dist h.conn h.cut.swap vb xa
  rcases (show i=p ∨ i=q by simpa using hiS) with rfl | rfl
  · have one := dist_eq_one_iff_adj.mpr pv.symm
    omega
  · have one := dist_eq_one_iff_adj.mpr qx
    omega

private theorem Mixed.far_row (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) (far : G.dist q v ≠ 2) :
    (contacts G A p).card + (missedMarks G A p q).card + 1 ≤ G.secondSmallestDegree := by
  have dis : Disjoint (contacts G A p) (missedMarks G A p q) :=
    disjoint_left.mpr (fun x xp xm => (mem_sdiff.mp xm).2 (mem_union_left _ xp))
  have bd := h.boundary (X := contacts G A p ∪ missedMarks G A p q)
    (union_subset (filter_subset _ _) (sdiff_subset.trans (filter_subset _ _))) vp (by
      intro x hx
      rcases mem_union.mp hx with hp | hm
      · simp [h.cross_marks_even vp hp]
      · rw [h.far_marks_even vp far hm]; decide)
  rwa [card_union_of_disjoint dis] at bd

private theorem Mixed.near_row (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) (near : G.dist q v = 2) :
    (contacts G A p).card + (evenIn G B v).card + 1 ≤ G.secondSmallestDegree := by
  classical
  obtain ⟨vb,pv⟩ := mem_filter.mp vp
  let T := contacts G A p ∪ evenIn G B v
  have dis : Disjoint (contacts G A p) (evenIn G B v) :=
    h.cut.apart.mono (filter_subset _ _) (fun _ hx => (mem_evenIn.mp hx).1)
  have qT : q ∉ T := by
    intro hq
    rcases mem_union.mp hq with hq | hq
    · exact disjoint_left.mp h.cut.left_cut (mem_filter.mp hq).1 (by simp)
    · exact disjoint_left.mp h.cut.right_cut (mem_evenIn.mp hq).1 (by simp)
  have sub : insert q T ⊆ evenOther G v := by
    intro x hx
    apply mem_evenOther.mpr
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨(h.nn B h.cut.right_cut vb).2.symm, by rw [dist_comm,near]; decide⟩
    rcases mem_union.mp hx with ax | bx
    · exact ⟨fun e => disjoint_left.mp h.cut.apart (mem_filter.mp ax).1 (e.symm ▸ vb),
        by simp [h.cross_marks_even vp ax]⟩
    · exact (mem_evenIn.mp bx).2
  have le := (card_le_card sub).trans (evenOther_card h.cap v)
  rw [card_insert_of_notMem qT,card_union_of_disjoint dis] at le
  omega

private theorem Mixed.nonuniversality (h : Mixed G A B p q) {v w : V}
    (vb : v ∈ B) (wb : w ∈ B) (ne : v ≠ w) (na : ¬G.Adj v w) :
    1 ≤ (evenIn G B v).card := by
  obtain ⟨t,tb,dt⟩ := second_in_side h.conn h.conB vb wb ne na
  exact card_pos.mpr ⟨t,mem_evenIn.mpr ⟨tb,by rintro rfl; simp at dt,by simp [dt]⟩⟩

private abbrev unmarked (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p q : V) :=
  X \ ports G X {p,q}

private noncomputable abbrev highUnmarked (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (p q : V) :=
  (unmarked G X p q).filter (fun x => G.secondSmallestDegree ≤ G.degree x)

private theorem mem_highUnmarked {X : Finset V} {x : V} :
    x ∈ highUnmarked G X p q ↔ Deep G X {p,q} x := by
  simp only [highUnmarked,unmarked,Deep,ports,mem_filter,mem_sdiff]
  aesop

private theorem Mixed.deepEvenCount (h : Mixed G A B p q) (db : ∃ x, Deep G B {p,q} x) :
    (highUnmarked G A p q).card +
      (nearMarks G A p q).card + (nearMarks G A q p).card ≤
        (evenIn G A p).card + (evenIn G A q).card := by
  classical
  let X := highUnmarked G A p q
  change X.card + _ + _ ≤ _
  let E (i : V) := X ∩ evenIn G A i
  have cover : X.card ≤ (E p).card + (E q).card := by
    apply card_cover
    intro x hx
    obtain ⟨y,dy⟩ := db
    obtain ⟨i,hi,dist,_,_⟩ := nearest h.conn h.cut h.cap (mem_highUnmarked.mp hx) dy
    have atLayer (i : V) (di : G.dist i x = 2) : x ∈ E i := by
      have ne : x ≠ i := by rintro rfl; simp at di
      exact mem_inter.mpr ⟨hx,mem_evenIn.mpr ⟨(mem_highUnmarked.mp hx).1,ne,by simp [di]⟩⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl | rfl
    · exact Or.inl (atLayer i dist)
    · exact Or.inr (atLayer i dist)
  have bd (i j : V) (ij : i=p ∧ j=q ∨ i=q ∧ j=p) :
      (E i).card + (nearMarks G A i j).card ≤ (evenIn G A i).card := by
    refine card_add_le ?_ (fun _ hm => (mem_inter.mp hm).2) (fun _ hm => (mem_inter.mp hm).2)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,no⟩ := mem_highUnmarked.mp (mem_inter.mp hx).1
    have js : j ∈ ({p,q} : Finset V) := by rcases ij with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    exact no j js (mem_filter.mp (mem_inter.mp hy).1).2
  have bp := bd p q (Or.inl ⟨rfl,rfl⟩)
  have bq := bd q p (Or.inr ⟨rfl,rfl⟩)
  omega

private theorem Mixed.highBbudget (h : Mixed G A B p q) (da : ∃ x, Deep G A {p,q} x) :
    (highUnmarked G B p q).card +
      (nearMarks G B p q).card + (nearMarks G B q p).card ≤
        (evenIn G B p).card + (evenIn G B q).card := by
  classical
  let X := highUnmarked G B p q
  change X.card + _ + _ ≤ _
  let E (i : V) := X ∩ evenIn G B i
  have cover : X.card ≤ (E p).card + (E q).card := by
    apply card_cover
    intro x hx
    obtain ⟨y,dy⟩ := da
    obtain ⟨i,hi,dist,_,_⟩ := nearest h.conn h.cut.swap h.cap (mem_highUnmarked.mp hx) dy
    have atLayer (i : V) (di : G.dist i x = 2) : x ∈ E i := by
      have ne : x ≠ i := by rintro rfl; simp at di
      exact mem_inter.mpr ⟨hx,mem_evenIn.mpr ⟨(mem_highUnmarked.mp hx).1,ne,by simp [di]⟩⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl | rfl
    · exact Or.inl (atLayer i dist)
    · exact Or.inr (atLayer i dist)
  have bd (i j : V) (ij : i=p ∧ j=q ∨ i=q ∧ j=p) :
      (E i).card + (nearMarks G B i j).card ≤ (evenIn G B i).card := by
    refine card_add_le ?_ (fun _ hm => (mem_inter.mp hm).2) (fun _ hm => (mem_inter.mp hm).2)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,no⟩ := mem_highUnmarked.mp (mem_inter.mp hx).1
    have js : j ∈ ({p,q} : Finset V) := by rcases ij with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    exact no j js (mem_filter.mp (mem_inter.mp hy).1).2
  have bp := bd p q (Or.inl ⟨rfl,rfl⟩)
  have bq := bd q p (Or.inr ⟨rfl,rfl⟩)
  omega

private theorem Mixed.rich_count (h : Mixed G A B p q)
    (rich : G.secondSmallestDegree-1 ≤ (ports G B {p,q}).card) :
    A.card + (unmarked G A p q).card + 2 * (ports G B {p,q}).card ≤
      2*G.secondSmallestDegree + (contacts G A p ∩ contacts G A q).card +
        (evenIn G A p).card + (evenIn G A q).card := by
  classical
  obtain ⟨u,ua,up,uq⟩ := h.common
  let D := A.filter (fun x => x ≠ u ∧ ¬G.Adj u x)
  have bud := h.common_all ua up uq rich
  change D.card + (ports G B {p,q}).card ≤ G.secondSmallestDegree at bud
  have hp (i : V) (is : i ∈ ({p,q} : Finset V)) (ui : G.Adj u i) :
      A.card ≤ (contacts G A i).card + (evenIn G A i).card + D.card := by
    have cov : A ⊆ (contacts G A i ∪ evenIn G A i) ∪ D := by
      intro x xa
      by_cases ix : G.Adj i x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨xa,ix⟩))
      have xu : x ≠ u := fun e => ix (e.symm ▸ ui.symm)
      by_cases ux : G.Adj u x
      · have xi : x ≠ i := fun e => disjoint_left.mp h.cut.left_cut xa (e.symm ▸ is)
        exact mem_union_left _ (mem_union_right _ (mem_evenIn.mpr
          ⟨xa,xi,by simp [two_dist h.conn xi.symm ix ui.symm ux]⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨xa,xu,ux⟩)
    have h1 := (card_le_card cov).trans (card_union_le _ _)
    have h2 := card_union_le (contacts G A i) (evenIn G A i)
    omega
  have dp := hp p (by simp) up
  have dq := hp q (by simp) uq
  have split := card_sdiff_add_card_eq_card
    (show ports G A {p,q} ⊆ A from filter_subset _ _)
  have eq := h.contact_counts.1
  change (unmarked G A p q).card + _ = _ at split
  omega


private theorem ports_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ports G X {q,p} = ports G X {p,q} := by rw [Finset.pair_comm]

private theorem Mixed.aSplit (_h : Mixed G A B p q) :
    (unmarked G A p q).card + (ports G A {p,q}).card = A.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

private theorem Mixed.bSplit (_h : Mixed G A B p q) :
    (unmarked G B p q).card + (ports G B {p,q}).card = B.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

private theorem Mixed.highSum (h : Mixed G A B p q) :
    (unmarked G A p q).card + (unmarked G B p q).card ≤
    (highUnmarked G A p q).card + (highUnmarked G B p q).card + 1 := by
  let X := unmarked G A p q
  let Y := unmarked G B p q
  have dis : Disjoint X Y := h.cut.apart.mono sdiff_subset sdiff_subset
  have c := count_low (G := G) (X ∪ Y)
  rw [card_union_of_disjoint dis,filter_union,
    card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))] at c
  exact c

private theorem Mixed.near_saturates (h : Mixed G A B p q)
    (all : ∀ v ∈ contacts G B q, G.dist p v = 2) :
    nearMarks G B p q = contacts G B q := by
  apply inter_eq_left.mpr
  intro v vq
  have vb := (mem_filter.mp vq).1
  exact mem_evenIn.mpr ⟨vb,(h.nn B h.cut.right_cut vb).1,by simp [all v vq]⟩

private theorem Mixed.twoDeepSmall (h : Mixed G A B p q)
    (da : ∃ x, Deep G A {p,q} x) (db : ∃ x, Deep G B {p,q} x)
    (bsmall : (ports G B {p,q}).card ≤ G.secondSmallestDegree-2) :
    A.card ≤ 3*G.secondSmallestDegree-6 := by
  classical
  have seven := h.seven
  have asplit := h.aSplit
  have bsplit := h.bSplit
  have amax := h.aUpperMarks
  have ab := h.aMarkBound
  have aq := h.swap_ports.aMarkBound
  obtain ⟨acount, commonpos⟩ := h.contact_counts
  have triP := h.mark_trichotomy
  have triQ := h.swap_ports.mark_trichotomy
  rw [ports_comm] at triQ
  have arow := h.deepEvenCount db
  have brow := h.highBbudget da
  have sums := h.highSum
  have bcount := h.bCounts
  have budget := h.fullPortBudget
  have an := Graph189MixedDeepCounts.nonports h.conn h.cap h.cut.swap
    (by simp [h.ne,h.connectivity]) db.choose_spec
  rw [show ({p,q} : Finset V).card = 2 by simp [h.ne]] at an
  change (unmarked G A p q).card + 2 ≤ G.secondSmallestDegree+1 at an
  have bsize := deep_size h.cut.swap db.choose_spec
  have bnon : 3 ≤ (unmarked G B p q).card := by omega
  by_contra! aLarge
  by_cases fp : ∃ v ∈ contacts G B p, G.dist q v ≠ 2
  · obtain ⟨v,vp,fv⟩ := fp
    have rP := h.far_row vp fv
    by_cases fq : ∃ w ∈ contacts G B q, G.dist p w ≠ 2
    · obtain ⟨w,wq,fw⟩ := fq
      have rQ := h.swap_ports.far_row wq fw
      omega
    · push Not at fq
      have allQ := h.near_saturates fq
      rw [allQ] at brow
      obtain ⟨w,wq,_⟩ := h.swap_ports.contact
      have r := h.swap_ports.near_row wq (fq w wq)
      have vB := (mem_filter.mp vp).1
      have wB := (mem_filter.mp wq).1
      have notvw : ¬ G.Adj w v := by
        intro e
        have d := two_dist h.conn (h.nn B h.cut.right_cut vB).2.symm
          (fun qv => h.privateB v vB ⟨(mem_filter.mp vp).2.symm,qv.symm⟩)
          (mem_filter.mp wq).2 e
        exact fv d
      have ne : w ≠ v := fun e => h.privateB v vB ⟨(mem_filter.mp vp).2.symm,e ▸ (mem_filter.mp wq).2.symm⟩
      have bpos := h.nonuniversality wB vB ne notvw
      have cpos := card_pos.mpr (show (contacts G B q).Nonempty from ⟨w,wq⟩)
      omega
  · push Not at fp
    have allP := h.swap_ports.near_saturates fp
    by_cases fq : ∃ w ∈ contacts G B q, G.dist p w ≠ 2
    · obtain ⟨w,wq,fw⟩ := fq
      have rQ := h.swap_ports.far_row wq fw
      rw [allP] at brow
      obtain ⟨v,vp,_⟩ := h.contact
      have r := h.near_row vp (fp v vp)
      have vB := (mem_filter.mp vp).1
      have wB := (mem_filter.mp wq).1
      have notvw : ¬ G.Adj v w := by
        intro e
        have d := two_dist h.conn (h.nn B h.cut.right_cut wB).1.symm
          (fun pw => h.privateB w wB ⟨pw.symm,(mem_filter.mp wq).2.symm⟩)
          (mem_filter.mp vp).2 e
        exact fw d
      have ne : v ≠ w := fun e => h.privateB w wB ⟨e ▸ (mem_filter.mp vp).2.symm,(mem_filter.mp wq).2.symm⟩
      have bpos := h.nonuniversality vB wB ne notvw
      have cpos := card_pos.mpr (show (contacts G B p).Nonempty from ⟨v,vp⟩)
      omega
    · push Not at fq
      have allQ := h.near_saturates fq
      rw [allP,allQ] at brow
      have am : (ports G A {p,q}).card = 2*G.secondSmallestDegree-3 := by omega
      obtain ⟨v,vp,_⟩ := h.contact
      obtain ⟨w,wq,_⟩ := h.swap_ports.contact
      have rv := h.near_row vp (fp v vp)
      have rw' := h.swap_ports.near_row wq (fq w wq)
      have adj (x : V) (xb : x ∈ B) :
          x ∈ highUnmarked G B p q → G.Adj v x ∧ G.Adj w x := by
        intro xu
        obtain ⟨_,_, no⟩ := mem_highUnmarked.mp xu
        have nv : v ≠ x := fun e => no p (by simp) (e ▸ (mem_filter.mp vp).2)
        have nw : w ≠ x := fun e => no q (by simp) (e ▸ (mem_filter.mp wq).2)
        constructor
        · by_contra n
          have := h.nonuniversality (mem_filter.mp vp).1 xb nv n
          omega
        · by_contra n
          have := h.nonuniversality (mem_filter.mp wq).1 xb nw n
          omega
      have dbl (i : V) (wi : i ∈ ({p,q} : Finset V)) {z : V}
          {j : V} (ij : i=p ∧ j=q ∨ i=q ∧ j=p)
          (zb : z ∈ contacts G B i) (za : ∀ x ∈ highUnmarked G B p q, G.Adj z x) :
          (highUnmarked G B p q).card + (nearMarks G B i j).card ≤ (evenIn G B i).card := by
        have hi : highUnmarked G B p q ⊆ evenIn G B i := by
          intro x hx
          obtain ⟨xb,_,no⟩ := mem_highUnmarked.mp hx
          have ne : x ≠ i := fun e => disjoint_left.mp h.cut.right_cut xb (e.symm ▸ wi)
          exact mem_evenIn.mpr ⟨xb,ne,by simp [two_dist h.conn ne.symm (no i wi)
            (mem_filter.mp zb).2 (za x hx)]⟩
        refine card_add_le ?_ hi (fun _ hx => (mem_inter.mp hx).2)
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have js : j ∈ ({p,q} : Finset V) := by rcases ij with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
        exact (mem_highUnmarked.mp hx).2.2 j js (mem_filter.mp (mem_inter.mp hy).1).2
      have dp := dbl p (by simp) (Or.inl ⟨rfl,rfl⟩) vp
        (fun x hx => (adj x (mem_highUnmarked.mp hx).1 hx).1)
      have dq := dbl q (by simp) (Or.inr ⟨rfl,rfl⟩) wq
        (fun x hx => (adj x (mem_highUnmarked.mp hx).1 hx).2)
      rw [allP] at dq
      rw [allQ] at dp
      have low := count_low (G := G) (unmarked G B p q)
      change (unmarked G B p q).card ≤ (highUnmarked G B p q).card+1 at low
      omega

private theorem Mixed.bMarkDegree (h : Mixed G A B p q) {x : V} (xb : x ∈ B) :
    G.degree x ≤ B.card := by
  by_cases xp : G.Adj x p
  · have step := bound_neighbor (insert p B) (mem_insert_of_mem xb) (fun y xy => by
      rcases side_neighbors h.cut.swap xb xy with yb | ys
      · exact mem_insert_of_mem yb
      · rcases (show y=p ∨ y=q by simpa using ys) with rfl | rfl
        · exact mem_insert_self _ _
        · exact (h.privateB x xb ⟨xp,xy⟩).elim)
    rw [card_insert_of_notMem (fun pb => (h.nn B h.cut.right_cut pb).1 rfl)] at step
    omega
  · have step := bound_neighbor (insert q B) (mem_insert_of_mem xb) (fun y xy => by
      rcases side_neighbors h.cut.swap xb xy with yb | ys
      · exact mem_insert_of_mem yb
      · rcases (show y=p ∨ y=q by simpa using ys) with rfl | rfl
        · exact (xp xy).elim
        · exact mem_insert_self _ _)
    rw [card_insert_of_notMem (fun qb => (h.nn B h.cut.right_cut qb).2 rfl)] at step
    omega

private theorem Mixed.aHigh (h : Mixed G A B p q) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x :=
  distinct_high (side_two h.cut (by simp [h.ne]) h.minimum)

private theorem Mixed.bHigh (h : Mixed G A B p q) :
    ∃ x ∈ B, G.secondSmallestDegree ≤ G.degree x :=
  distinct_high (side_two h.cut.swap (by simp [h.ne]) h.minimum)

private theorem Mixed.aSize (h : Mixed G A B p q) : G.secondSmallestDegree-1 ≤ A.card := by
  obtain ⟨x,xa,hi⟩ := h.aHigh
  have sz := bound_neighbor (A ∪ {p,q}) (mem_union_left _ xa)
    (fun y xy => mem_union.mpr (side_neighbors h.cut xa xy))
  rw [card_union_of_disjoint h.cut.left_cut,show ({p,q} : Finset V).card = 2 by simp [h.ne]] at sz
  omega

private theorem Mixed.deepA_counts (h : Mixed G A B p q)
    (da : ∃ x, Deep G A {p,q} x) :
    A.card ≤ 3*G.secondSmallestDegree-6 ∧ B.card ≤ 2*G.secondSmallestDegree-1 ∧
      (unmarked G A p q).card ≤ 2*G.secondSmallestDegree-3 ∧ A.card+B.card ≤ 5*G.secondSmallestDegree-8 := by
  have seven := h.seven
  have brem := Graph189MixedDeepCounts.nonports h.conn h.cap h.cut
    (by simp [h.ne,h.connectivity]) da.choose_spec
  rw [show ({p,q} : Finset V).card = 2 by simp [h.ne]] at brem
  change (unmarked G B p q).card + 2 ≤ G.secondSmallestDegree+1 at brem
  have bmax := h.bMarkBound
  have bsplit := h.bSplit
  have asplit := h.aSplit
  by_cases rich : G.secondSmallestDegree-1 ≤ (ports G B {p,q}).card
  · have r := h.rich_count rich
    have b := h.fullPortBudget
    obtain ⟨cs,cp⟩ := h.contact_counts
    have markp := h.aMarkBound
    have markq := h.swap_ports.aMarkBound
    have i := card_le_card (inter_subset_left :
      contacts G A p ∩ contacts G A q ⊆ contacts G A p)
    have i' := card_le_card (inter_subset_right :
      contacts G A p ∩ contacts G A q ⊆ contacts G A q)
    omega
  · have db : ∃ x, Deep G B {p,q} x := by
      by_contra no
      have small := nondeep_count no
      change (unmarked G B p q).card ≤ 1 at small
      obtain ⟨x,xb,hi⟩ := h.bHigh
      have := h.bMarkDegree xb
      omega
    have amax := h.twoDeepSmall da db (by omega)
    have arem := Graph189MixedDeepCounts.nonports h.conn h.cap h.cut.swap
      (by simp [h.ne,h.connectivity]) db.choose_spec
    rw [show ({p,q} : Finset V).card = 2 by simp [h.ne]] at arem
    change (unmarked G A p q).card + 2 ≤ G.secondSmallestDegree+1 at arem
    omega


private theorem Mixed.aUniversal (h : Mixed G A B p q) (size : A.card = G.secondSmallestDegree-1)
    {x : V} (xa : x ∈ A) (hi : G.secondSmallestDegree ≤ G.degree x) {y : V}
    (ys : y ∈ A ∪ {p,q}) (ne : y ≠ x) : G.Adj x y := by
  classical
  have sub : insert x (G.neighborFinset x) ⊆ A ∪ {p,q} := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_union_left _ xa
    · exact mem_union.mpr (side_neighbors h.cut xa ((G.mem_neighborFinset x z).mp hz))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint h.cut.left_cut,card_insert_of_notMem (G.notMem_neighborFinset_self x),
      show ({p,q}:Finset V).card=2 by simp [h.ne], size, G.card_neighborFinset_eq_degree]
    have := h.seven
    omega)
  rw [← eq] at ys
  exact (G.mem_neighborFinset x y).mp ((mem_insert.mp ys).resolve_left ne)

private theorem Mixed.offset_cover (h : Mixed G A B p q) {u z : V}
    (ua : u ∈ A) (up : G.Adj u p) (uq : G.Adj u q) (za : z ∈ A)
    (zp : ¬G.Adj z p) (zq : ¬G.Adj z q) (zu : G.Adj z u) : B.card ≤ 2*G.secondSmallestDegree-2 := by
  classical
  let X := evenIn G B u
  let Y := evenIn G B z
  have sub : X ⊆ evenOther G u := fun _ hx => (mem_evenIn.mp hx).2 |> mem_evenOther.mpr
  have xc := (card_le_card sub).trans (evenOther_card h.cap u)
  have bd := even_boundary h.conn h.cut.swap h.connectivity (by simp [h.ne]) h.cap
    (X := Y) (fun _ hx => (mem_evenIn.mp hx).1) za (fun _ hx => (mem_evenIn.mp hx).2.2)
  have e : Graph189PortLabels.support G {p,q} z = ∅ := by
    ext v
    simp [Graph189PortLabels.support]
    rintro (rfl | rfl) <;> assumption
  rw [e,card_empty,Nat.add_zero] at bd
  have cov : B.card ≤ X.card + Y.card := card_cover (by
    intro v vb
    obtain ⟨i,is,eq⟩ := cross_dist h.conn h.cut za vb
    have low (i : V) (is : i ∈ ({p,q} : Finset V)) : 2 ≤ G.dist z i := by
      apply (h.conn z i).one_lt_dist_of_ne_of_not_adj
        (fun e => disjoint_left.mp h.cut.left_cut za (e.symm ▸ is))
      rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl
      · exact zp
      · exact zq
    have hit (i : V) (is : i ∈ ({p,q} : Finset V)) : G.dist u i = 1 := by
      rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl
      · exact dist_eq_one_iff_adj.mpr up
      · exact dist_eq_one_iff_adj.mpr uq
    have d1 := h.conn.dist_triangle (u:=z) (v:=u) (w:=v)
    have d2 := h.conn.dist_triangle (u:=u) (v:=i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr zu] at d1
    rw [hit i is] at d2
    have hh := low i is
    have d : G.dist z v = G.dist u v+1 := by omega
    by_cases ev : Even (G.dist u v)
    · exact Or.inl (mem_evenIn.mpr ⟨vb,fun r => disjoint_left.mp h.cut.apart ua (r ▸ vb),ev⟩)
    · exact Or.inr (mem_evenIn.mpr ⟨vb,fun r => disjoint_left.mp h.cut.apart za (r ▸ vb),by
        rw [d,Nat.even_iff] at *; omega⟩))
  omega

private theorem Mixed.internalSecond (h : Mixed G A B p q) {y : V}
    (yb : y ∈ B) (yp : 3 ≤ G.dist y p) (yq : 3 ≤ G.dist y q) :
    2 ≤ (B.filter (fun v => G.dist y v = 2)).card := by
  classical
  by_contra! sm
  let T := B.filter (fun v => G.dist y v = 2)
  have vc := h.connectivity
  have con := connected_after_smaller_deletion (G := G) T (by change T.card < 2 at sm; omega)
  obtain ⟨u,ua⟩ := h.cut.left_nonempty
  have yt : y ∉ T := by simp [T]
  have ut : u ∉ T := fun ht => disjoint_left.mp h.cut.apart ua (mem_filter.mp ht).1
  let W := {x : V | x ∉ T}
  obtain ⟨w⟩ := con (⟨y,yt⟩ : W) (⟨u,ut⟩ : W)
  let P (x : W) := x.val ∈ B ∧ G.dist y x.val ≤ 1
  obtain ⟨a,b,ha,hb,e,_⟩ := walk_exits P w ⟨yb,by simp⟩
    (fun hp => disjoint_left.mp h.cut.apart ua hp.1)
  have e' : G.Adj a.val b.val := e
  have d := h.conn.dist_triangle (u:=y) (v:=a.val) (w:=b.val)
  rw [dist_eq_one_iff_adj.mpr e'] at d
  rcases side_neighbors h.cut.swap ha.1 e' with bb | bs
  · exact b.property (mem_filter.mpr ⟨bb,by have := ha.2; by_contra nd; exact hb ⟨bb,by omega⟩⟩)
  · rcases (show b.val=p ∨ b.val=q by simpa using bs) with eq | eq
    · rw [eq] at d
      have := ha.2
      omega
    · rw [eq] at d
      have := ha.2
      omega

private theorem Mixed.small_of_high_far (h : Mixed G A B p q) {y : V}
    (yb : y ∈ B) (yh : G.secondSmallestDegree ≤ G.degree y)
    (yp : 3 ≤ G.dist y p) (yq : 3 ≤ G.dist y q) : B.card ≤ 2*G.secondSmallestDegree-2 := by
  classical
  let D := A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)
  have tD (a : V) (aa : a ∈ D) : G.dist y a = 4 := by
    obtain ⟨aa,ah⟩ := mem_filter.mp aa
    have hi := high_close h.conn h.cap yh ah
    obtain ⟨i,is,eq⟩ := cross_dist h.conn h.cut.swap yb aa
    have pos : 0 < G.dist i a := Nat.pos_of_ne_zero (fun e =>
      disjoint_left.mp h.cut.left_cut aa ((h.conn.dist_eq_zero_iff.mp e) ▸ is))
    rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl <;> omega
  have support : Graph189PortLabels.support G {p,q} y = ∅ := by
    ext x
    simp [Graph189PortLabels.support]
    rintro (rfl | rfl) e
    · have := dist_eq_one_iff_adj.mpr e; omega
    · have := dist_eq_one_iff_adj.mpr e; omega
  have bound := even_boundary h.conn h.cut h.connectivity (by simp [h.ne]) h.cap
    (X := D) (filter_subset _ _) yb (fun a aa => by rw [tD a aa]; decide)
  rw [support,card_empty,Nat.add_zero] at bound
  have lc := count_low (G := G) A
  change A.card ≤ D.card+1 at lc
  have aSz := h.aSize
  have aeq : A.card = G.secondSmallestDegree-1 := by omega
  have amiss : (A \ D).Nonempty := by
    have e := card_sdiff_add_card_eq_card (show D ⊆ A from filter_subset _ _)
    exact card_pos.mp (by omega)
  obtain ⟨z,zm⟩ := amiss
  obtain ⟨za,zn⟩ := mem_sdiff.mp zm
  have zl : G.degree z < G.secondSmallestDegree := by
    by_contra! hi
    exact zn (mem_filter.mpr ⟨za,hi⟩)
  have both (i : V) (is : i ∈ ({p,q} : Finset V)) (lo : 3 ≤ G.dist y i) : G.dist y i = 3 := by
    have iz : i ≠ z := fun e => disjoint_left.mp h.cut.left_cut za (e ▸ is)
    have ih := (degree_pair (G := G) i z iz).resolve_right (by omega)
    have hi := high_close h.conn h.cap yh ih
    by_contra no
    have eq : G.dist y i = 4 := by omega
    let T := B.filter (fun v => G.dist y v = 2)
    have ts := h.internalSecond yb yp yq
    change 2 ≤ T.card at ts
    have d : Disjoint D T := h.cut.apart.mono (filter_subset _ _) (filter_subset _ _)
    have ni : i ∉ D ∪ T := by
      intro hx
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp h.cut.left_cut (mem_filter.mp hx).1 is
      · exact disjoint_left.mp h.cut.right_cut (mem_filter.mp hx).1 is
    have sub : insert i (D ∪ T) ⊆ evenOther G y := by
      intro v hv
      apply mem_evenOther.mpr
      have dist : G.dist y v = 2 ∨ G.dist y v = 4 := by
        rcases mem_insert.mp hv with rfl | hv
        · exact Or.inr eq
        rcases mem_union.mp hv with va | vb
        · exact Or.inr (tD v va)
        · exact Or.inl (mem_filter.mp vb).2
      rcases dist with d | d <;> exact ⟨by rintro rfl; simp at d,by rw [d]; decide⟩
    have cnt := (card_le_card sub).trans (evenOther_card h.cap y)
    rw [card_insert_of_notMem ni,card_union_of_disjoint d] at cnt
    omega
  have dyp := both p (by simp) yp
  have dyq := both q (by simp) yq
  have zNo (i : V) (is : i ∈ ({p,q} : Finset V)) : ¬G.Adj z i := by
    intro zi
    have hi := h.conn.dist_triangle (u:=y) (v:=i) (w:=z)
    have di : G.dist y i = 3 := by
      rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl <;> assumption
    rw [di, dist_eq_one_iff_adj.mpr zi.symm] at hi
    obtain ⟨j,js,eq⟩ := cross_dist h.conn h.cut.swap yb za
    have dj : G.dist y j = 3 := by
      rcases (show j=p ∨ j=q by simpa using js) with rfl | rfl <;> assumption
    have djz : 0 < G.dist j z := Nat.pos_of_ne_zero (fun e =>
      disjoint_left.mp h.cut.left_cut za ((h.conn.dist_eq_zero_iff.mp e) ▸ js))
    have four : G.dist y z = 4 := by omega
    have hs : insert z D ⊆ A :=
      fun x hx => (mem_insert.mp hx).elim (· ▸ za) (fun hd => (mem_filter.mp hd).1)
    have b := even_boundary h.conn h.cut h.connectivity (by simp [h.ne]) h.cap hs yb (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [four]; decide
      · rw [tD x hx]; decide)
    rw [support,card_empty,Nat.add_zero,card_insert_of_notMem zn] at b
    omega
  obtain ⟨u,ua,uh⟩ := h.aHigh
  have zu : z ≠ u := fun eq => zl.not_ge (eq ▸ uh)
  exact h.offset_cover ua
    (h.aUniversal aeq ua uh (mem_union_right _ (by simp))
      (h.nn A h.cut.left_cut ua).1.symm)
    (h.aUniversal aeq ua uh (mem_union_right _ (by simp))
      (h.nn A h.cut.left_cut ua).2.symm)
    za (zNo p (by simp)) (zNo q (by simp))
    ((h.aUniversal aeq ua uh (mem_union_left _ za) zu).symm)

private noncomputable def nearSide (G : SimpleGraph V) (B : Finset V) (p : V) : Finset V := by
  classical
  exact B.filter (fun x => G.dist p x ≤ 2)

private noncomputable def layer (G : SimpleGraph V) (B : Finset V) (p : V) (d : ℕ) : Finset V := by
  classical
  exact B.filter (fun x => G.dist p x = d)

private noncomputable abbrev overlap (G : SimpleGraph V) (B : Finset V) (p q : V) :=
  nearSide G B p ∩ nearSide G B q

private noncomputable abbrev farSide (G : SimpleGraph V) (B : Finset V) (p q : V) :=
  B \ (nearSide G B p ∪ nearSide G B q)

private theorem mem_nearSide {x : V} :
    x ∈ nearSide G B p ↔ x ∈ B ∧ G.dist p x ≤ 2 := by classical simp [nearSide]

private theorem mem_layer {x : V} {d : ℕ} :
    x ∈ layer G B p d ↔ x ∈ B ∧ G.dist p x = d := by classical simp [layer]

private theorem Mixed.nearSplit (h : Mixed G A B p q) :
    nearSide G B p = contacts G B p ∪ layer G B p 2 := by
  ext x
  simp only [mem_nearSide,mem_union,mem_filter,mem_layer,← dist_eq_one_iff_adj]
  constructor
  · rintro ⟨xb,le⟩
    have nz : G.dist p x ≠ 0 := fun e =>
      (h.nn B h.cut.right_cut xb).1 (h.conn.dist_eq_zero_iff.mp e).symm
    by_cases e : G.dist p x = 1
    · exact Or.inl ⟨xb,e⟩
    · exact Or.inr ⟨xb,by omega⟩
  · rintro (⟨xb,e⟩ | ⟨xb,e⟩) <;> exact ⟨xb,by omega⟩

private theorem Mixed.savings (h : Mixed G A B p q) :
    (unmarked G B p q).card + (overlap G B p q).card +
      (layer G B p 4).card + (layer G B q 4).card +
      (evenIn G A p).card + (evenIn G A q).card ≤ 2*G.secondSmallestDegree-2+(farSide G B p q).card := by
  classical
  have nearSub : nearSide G B p ∪ nearSide G B q ⊆ B :=
    union_subset (fun _ hx => (mem_nearSide.mp hx).1) (fun _ hx => (mem_nearSide.mp hx).1)
  have all := card_sdiff_add_card_eq_card nearSub
  have int := card_union_add_card_inter (nearSide G B p) (nearSide G B q)
  have cnt (i : V) (eq : nearSide G B i = contacts G B i ∪ layer G B i 2) :
      (nearSide G B i).card = (contacts G B i).card + (layer G B i 2).card := by
    rw [eq,card_union_of_disjoint]
    exact disjoint_left.mpr (fun x x1 x2 => by
      have d1 := dist_eq_one_iff_adj.mpr (mem_filter.mp x1).2
      have d2 := (mem_layer.mp x2).2
      omega)
  have cntp := cnt p h.nearSplit
  have cntq := cnt q h.swap_ports.nearSplit
  have row (i : V) :
      (layer G B i 2).card + (layer G B i 4).card ≤ (evenIn G B i).card := by
    apply card_add_le
    · exact disjoint_left.mpr (fun x xp xq => by
        have := (mem_layer.mp xp).2
        have := (mem_layer.mp xq).2
        omega)
    · intro x hx
      obtain ⟨xb,d⟩ := mem_layer.mp hx
      exact mem_evenIn.mpr ⟨xb,by rintro rfl; simp at d,by simp [d]⟩
    · intro x hx
      obtain ⟨xb,d⟩ := mem_layer.mp hx
      exact mem_evenIn.mpr ⟨xb,by rintro rfl; simp at d,by rw [d]; decide⟩
  have rp := row p
  have rq := row q
  have bd := h.fullPortBudget
  have b := h.bCounts
  have s := h.bSplit
  change (farSide G B p q).card + _ = _ at all
  change _ + (overlap G B p q).card = _ at int
  omega

private theorem Mixed.far_info (_h : Mixed G A B p q) {y : V}
    (fy : y ∈ farSide G B p q) : y ∈ B ∧ 3 ≤ G.dist y p ∧ 3 ≤ G.dist y q := by
  obtain ⟨yb,notnear⟩ := mem_sdiff.mp fy
  have np := fun d : G.dist p y ≤ 2 => notnear (mem_union_left _ (mem_nearSide.mpr ⟨yb,d⟩))
  have nq := fun d : G.dist q y ≤ 2 => notnear (mem_union_right _ (mem_nearSide.mpr ⟨yb,d⟩))
  rw [G.dist_comm (u:=p) (v:=y)] at np
  rw [G.dist_comm (u:=q) (v:=y)] at nq
  exact ⟨yb,by by_contra! h; exact np (by omega),by by_contra! h; exact nq (by omega)⟩


private theorem predecessor (hc : G.Connected) {x y : V} {d : ℕ}
    (eq : G.dist x y = d+1) : ∃ t, G.dist x t = d ∧ G.Adj t y := by
  obtain ⟨w,hw⟩ := (hc x y).exists_walk_length_eq_dist
  have l : w.length = d+1 := hw.trans eq
  have e := w.adj_getVert_succ (i := d) (by omega)
  rw [← l, w.getVert_length] at e
  have dist := geodesic hc w hw 0 d (by omega) (by omega)
  rw [w.getVert_zero, Nat.sub_zero] at dist
  exact ⟨w.getVert d,dist,e⟩

private theorem Mixed.attach (h : Mixed G A B p q) {x : V} (hx : x ∈ layer G B p 2) :
    ∃ v ∈ contacts G B p, G.Adj v x := by
  obtain ⟨xb,d⟩ := mem_layer.mp hx
  obtain ⟨v,dv,vx⟩ := predecessor h.conn (d : G.dist p x = 1+1)
  have pv := dist_eq_one_iff_adj.mp dv
  rcases side_neighbors h.cut.swap xb vx.symm with vb | vs
  · exact ⟨v,mem_filter.mpr ⟨vb,pv⟩,vx⟩
  · rcases (show v=p ∨ v=q by simpa using vs) with rfl | rfl
    · exact (pv.ne rfl).elim
    · exact (h.nonedge pv).elim

private theorem Mixed.mark_neighbor_near (h : Mixed G A B p q) {v x : V}
    (vp : v ∈ contacts G B p) (xb : x ∈ B) (vx : G.Adj v x) : x ∈ nearSide G B p := by
  have t := h.conn.dist_triangle (u := p) (v := v) (w := x)
  rw [dist_eq_one_iff_adj.mpr (mem_filter.mp vp).2,dist_eq_one_iff_adj.mpr vx] at t
  exact mem_nearSide.mpr ⟨xb,t⟩

private theorem Mixed.mark_near (h : Mixed G A B p q) {v : V} (vp : v ∈ contacts G B p) :
    v ∈ nearSide G B p := by rw [h.nearSplit]; exact mem_union_left _ vp

private theorem Mixed.far_capacity (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) (far : G.dist q v ≠ 2) :
    (evenIn G B v).card + (ports G A {p,q}).card ≤ G.secondSmallestDegree + (nearMarks G A p q).card := by
  let X := contacts G A p ∪ missedMarks G A p q
  have xd : Disjoint (contacts G A p) (missedMarks G A p q) :=
    Finset.disjoint_left.mpr (fun x xp xm => (mem_sdiff.mp xm).2 (mem_union_left _ xp))
  have xb : X ⊆ A := union_subset (filter_subset _ _) (sdiff_subset.trans (filter_subset _ _))
  have vB := (mem_filter.mp vp).1
  have exc : X ⊆ evenOther G v := by
    intro x hx
    apply mem_evenOther.mpr
    refine ⟨fun ne => Finset.disjoint_left.mp h.cut.apart (xb hx) (ne.symm ▸ vB),?_⟩
    rcases mem_union.mp hx with hp | hm
    · simp [h.cross_marks_even vp hp]
    · rw [h.far_marks_even vp far hm]; decide
  have s := add_even h.cap (h.cut.apart.mono xb (fun _ hx => (mem_evenIn.mp hx).1)) exc
    (fun _ hx => mem_evenOther.mpr (mem_evenIn.mp hx).2)
  change X.card + (evenIn G B v).card ≤ G.secondSmallestDegree at s
  dsimp only [X] at s
  rw [card_union_of_disjoint xd] at s
  have := h.mark_trichotomy
  omega

private theorem Mixed.degree_inside_row (h : Mixed G A B p q) {v : V}
    (vp : v ∈ contacts G B p) :
    G.degree v ≤ (contacts G B v).card+1 := by
  obtain ⟨vb,pv⟩ := mem_filter.mp vp
  have sub : G.neighborFinset v ⊆ insert p (contacts G B v) := by
    intro x hx
    have vx := (G.mem_neighborFinset v x).mp hx
    rcases side_neighbors h.cut.swap vb vx with xb | xs
    · exact mem_insert_of_mem (mem_filter.mpr ⟨xb,vx⟩)
    · rcases (show x=p ∨ x=q by simpa using xs) with rfl | rfl
      · exact mem_insert_self _ _
      · exact (h.privateB v vb ⟨pv.symm,vx⟩).elim
  have c := card_le_card sub
  rw [G.card_neighborFinset_eq_degree] at c
  exact c.trans (card_insert_le _ _)

private theorem Mixed.adjacent_overlap (h : Mixed G A B p q) {v w : V}
    (vp : v ∈ contacts G B p) (wq : w ∈ contacts G B q)
    (vw : G.Adj v w) (vh : G.secondSmallestDegree ≤ G.degree v) :
    (contacts G A q).card ≤ (overlap G B p q).card := by
  have vb := (mem_filter.mp vp).1
  have wb := (mem_filter.mp wq).1
  have near := two_dist h.conn (h.nn B h.cut.right_cut wb).1.symm
    (fun e => h.privateB w wb ⟨e.symm,(mem_filter.mp wq).2.symm⟩)
    (mem_filter.mp vp).2 vw
  have row := h.swap_ports.near_row wq near
  have cov : (contacts G B v).card ≤ (overlap G B p q).card + (evenIn G B w).card := by
    apply card_cover
    intro x hx
    obtain ⟨xb,vx⟩ := mem_filter.mp hx
    have np := h.mark_neighbor_near vp xb vx
    by_cases nq : x ∈ nearSide G B q
    · exact Or.inl (mem_inter.mpr ⟨np,nq⟩)
    have ne : w ≠ x := fun e => nq (e ▸ h.swap_ports.mark_near wq)
    have no : ¬G.Adj w x := fun e => nq (h.swap_ports.mark_neighbor_near wq xb e)
    exact Or.inr (mem_evenIn.mpr ⟨xb,ne.symm,by simp [two_dist h.conn ne no vw.symm vx]⟩)
  have := h.degree_inside_row vp
  omega

private theorem Mixed.adjacent_two (h : Mixed G A B p q) {v w : V}
    (vp : v ∈ contacts G B p) (wq : w ∈ contacts G B q) (vw : G.Adj v w) :
    2 ≤ (overlap G B p q).card := by
  have vO := mem_inter.mpr ⟨h.mark_near vp,h.swap_ports.mark_neighbor_near wq (mem_filter.mp vp).1 vw.symm⟩
  have wO := mem_inter.mpr ⟨h.mark_neighbor_near vp (mem_filter.mp wq).1 vw,h.swap_ports.mark_near wq⟩
  exact one_lt_card.mpr ⟨v,vO,w,wO,vw.ne⟩

private theorem Mixed.mark_is_far (h : Mixed G A B p q)
    (no : ∀ v ∈ contacts G B p, ∀ w ∈ contacts G B q, ¬G.Adj v w)
    {v : V} (vp : v ∈ contacts G B p) : G.dist q v ≠ 2 := by
  intro eq
  obtain ⟨w,wq,wv⟩ := h.swap_ports.attach (mem_layer.mpr ⟨(mem_filter.mp vp).1,eq⟩)
  exact no v vp w wq wv.symm

private theorem Mixed.shared_degree (h : Mixed G A B p q)
    (no : ∀ v ∈ contacts G B p, ∀ w ∈ contacts G B q, ¬G.Adj v w)
    {z : V} (zo : z ∈ overlap G B p q) :
    G.degree z + 1 + 2*(ports G A {p,q}).card ≤
      (overlap G B p q).card + 2*G.secondSmallestDegree + (nearMarks G A p q).card + (nearMarks G A q p).card := by
  have zb := (mem_nearSide.mp (mem_inter.mp zo).1).1
  have d2 (i j : V) (hs : Mixed G A B i j)
      (no' : ∀ v ∈ contacts G B i, ∀ w ∈ contacts G B j, ¬G.Adj v w)
      (zn : z ∈ nearSide G B i) (zm : z ∈ nearSide G B j) : z ∈ layer G B i 2 := by
    rw [hs.nearSplit] at zn
    rcases mem_union.mp zn with zi | zi
    · rw [hs.swap_ports.nearSplit] at zm
      rcases mem_union.mp zm with zj | zj
      · exact (hs.privateB z zb ⟨(mem_filter.mp zi).2.symm,(mem_filter.mp zj).2.symm⟩).elim
      · obtain ⟨w,wj,wz⟩ := hs.swap_ports.attach zj
        exact (no' z zi w wj wz.symm).elim
    · exact zi
  have nop : ∀ w ∈ contacts G B q, ∀ v ∈ contacts G B p, ¬G.Adj w v :=
    fun w wq v vp e => no v vp w wq e.symm
  obtain ⟨v,vp,vz⟩ := h.attach (d2 p q h no (mem_inter.mp zo).1 (mem_inter.mp zo).2)
  obtain ⟨w,wq,wz⟩ := h.swap_ports.attach
    (d2 q p h.swap_ports nop (mem_inter.mp zo).2 (mem_inter.mp zo).1)
  have bounds := h.far_capacity vp (h.mark_is_far no vp)
  have boundt := h.swap_ports.far_capacity wq (h.swap_ports.mark_is_far nop wq)
  rw [ports_comm] at boundt
  have sub : insert z (G.neighborFinset z) ⊆ (overlap G B p q ∪ evenIn G B v) ∪ evenIn G B w := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ (mem_union_left _ zo)
    have zx := (G.mem_neighborFinset z x).mp hx
    have zp : ¬G.Adj z p := by
      have := (mem_layer.mp (d2 p q h no (mem_inter.mp zo).1 (mem_inter.mp zo).2)).2
      intro zp
      have := dist_eq_one_iff_adj.mpr zp.symm
      omega
    have zq : ¬G.Adj z q := by
      have := (mem_layer.mp (d2 q p h.swap_ports nop (mem_inter.mp zo).2 (mem_inter.mp zo).1)).2
      intro zq
      have := dist_eq_one_iff_adj.mpr zq.symm
      omega
    rcases side_neighbors h.cut.swap zb zx with xb | xs
    · by_cases xp : x ∈ nearSide G B p
      · by_cases xq : x ∈ nearSide G B q
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨xp,xq⟩))
        · have ne : w ≠ x := fun e => xq (e ▸ h.swap_ports.mark_near wq)
          have no : ¬G.Adj w x := fun e => xq (h.swap_ports.mark_neighbor_near wq xb e)
          exact mem_union_right _ (mem_evenIn.mpr ⟨xb,ne.symm,by simp [two_dist h.conn ne no wz zx]⟩)
      · have ne : v ≠ x := fun e => xp (e ▸ h.mark_near vp)
        have no : ¬G.Adj v x := fun e => xp (h.mark_neighbor_near vp xb e)
        exact mem_union_left _ (mem_union_right _ (mem_evenIn.mpr ⟨xb,ne.symm,
          by simp [two_dist h.conn ne no vz zx]⟩))
    · rcases (show x=p ∨ x=q by simpa using xs) with rfl | rfl
      · exact (zp zx).elim
      · exact (zq zx).elim
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self z),G.card_neighborFinset_eq_degree] at c
  have d := card_union_le (overlap G B p q) (evenIn G B v)
  omega


private theorem Mixed.noOpp (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0) :
    ∀ v ∈ contacts G B p, ∀ w ∈ contacts G B q, ¬G.Adj v w := by
  intro v vp w wq vw
  have := h.adjacent_two vp wq vw
  omega

private theorem Mixed.atFour (h : Mixed G A B p q) {x : V}
    (xp : x ∈ layer G B p 2) (xq : x ∉ nearSide G B q)
    (no : ∀ t ∈ nearSide G B q, ¬G.Adj x t) : x ∈ layer G B q 4 := by
  obtain ⟨xb,d⟩ := mem_layer.mp xp
  have dqp : G.dist q p = 2 := by rw [dist_comm]; exact h.pairDist
  have hi := h.conn.dist_triangle (u:=q) (v:=p) (w:=x)
  have lo : 2 < G.dist q x := by
    by_contra! h'
    exact xq (mem_nearSide.mpr ⟨xb,h'⟩)
  have no3 : G.dist q x ≠ 3 := by
    intro ht
    obtain ⟨t,two,tx⟩ := predecessor h.conn (d := 2) ht
    rcases side_neighbors h.cut.swap xb tx.symm with tb | ts
    · exact no t (mem_nearSide.mpr ⟨tb,two.le⟩) tx.symm
    · rcases (show t=p ∨ t=q by simpa using ts) with rfl | rfl
      · have := dist_eq_one_iff_adj.mpr tx
        omega
      · simp at two
  exact mem_layer.mpr ⟨xb,by omega⟩

private noncomputable abbrev localCap (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (p q : V) :=
  G.secondSmallestDegree + (nearMarks G A p q).card - (ports G A {p,q}).card

private theorem Mixed.localCap_le (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0)
    {v : V} (vp : v ∈ contacts G B p) :
    (evenIn G B v).card ≤ localCap G A p q := by
  have := h.far_capacity vp (h.mark_is_far (h.noOpp empty) vp)
  dsimp only [localCap]
  omega

private theorem Mixed.localCapEq (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0) :
    localCap G A p q + (ports G A {p,q}).card = G.secondSmallestDegree + (nearMarks G A p q).card ∧
    1 ≤ localCap G A p q := by
  obtain ⟨v,vp,_⟩ := h.contact
  have fr := h.far_row vp (h.mark_is_far (h.noOpp empty) vp)
  have tr := h.mark_trichotomy
  dsimp only [localCap]
  omega

private theorem Mixed.edge_to_other (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0)
    {v x : V} (vp : v ∈ contacts G B p) (vx : G.Adj v x) :
    (contacts G (nearSide G B q) x).card ≤ localCap G A p q := by
  have notOverlap (z : V) (zq : z ∈ nearSide G B q) : z ∉ nearSide G B p := by
    intro zp
    have m : z ∈ overlap G B p q := mem_inter.mpr ⟨zp,zq⟩
    rw [card_eq_zero.mp empty] at m
    simp at m
  have sub : contacts G (nearSide G B q) x ⊆ evenIn G B v := by
    intro z hz
    obtain ⟨zq,xz⟩ := mem_filter.mp hz
    have zb := (mem_nearSide.mp zq).1
    have nz := notOverlap z zq
    have ne : v ≠ z := fun e => nz (e ▸ h.mark_near vp)
    have no : ¬G.Adj v z := fun e => nz (h.mark_neighbor_near vp zb e)
    exact mem_evenIn.mpr ⟨zb,ne.symm,by simp [two_dist h.conn ne no vx xz]⟩
  exact (card_le_card sub).trans (h.localCap_le empty vp)

private theorem Mixed.bridge_count (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0)
    {v : V} (vp : v ∈ contacts G B p) :
    (contacts G (layer G B p 2) v).card ≤
      localCap G A p q * localCap G A q p + (layer G B q 4).card := by
  classical
  let R := contacts G (layer G B p 2) v
  let W := (nearSide G B q).filter (fun z => ∃ x ∈ R, G.Adj x z)
  have sw : W ⊆ evenIn G B v := by
    intro z zw
    obtain ⟨zq,x,xr,xz⟩ := mem_filter.mp zw
    have zb := (mem_nearSide.mp zq).1
    have nz : z ∉ nearSide G B p := by
      intro zp
      have m : z ∈ overlap G B p q := mem_inter.mpr ⟨zp,zq⟩
      rw [card_eq_zero.mp empty] at m
      simp at m
    have ne : v ≠ z := fun e => nz (e ▸ h.mark_near vp)
    have no : ¬G.Adj v z := fun e => nz (h.mark_neighbor_near vp zb e)
    exact mem_evenIn.mpr ⟨zb,ne.symm,by simp [two_dist h.conn ne no (mem_filter.mp xr).2 xz]⟩
  have wc := (card_le_card sw).trans (h.localCap_le empty vp)
  let T (z : V) := contacts G (nearSide G B p) z
  have bound (z : V) (hz : z ∈ W) : (T z).card ≤ localCap G A q p := by
    obtain ⟨zq,x,xr,xz⟩ := mem_filter.mp hz
    rw [h.swap_ports.nearSplit] at zq
    rcases mem_union.mp zq with zm | zd
    · have xp := (mem_filter.mp xr).1
      have xnp := mem_nearSide.mpr ⟨(mem_layer.mp xp).1,(mem_layer.mp xp).2.le⟩
      have xnq := h.swap_ports.mark_neighbor_near zm (mem_layer.mp xp).1 xz.symm
      have m : x ∈ overlap G B p q := mem_inter.mpr ⟨xnp,xnq⟩
      rw [card_eq_zero.mp empty] at m
      simp at m
    · obtain ⟨w,wq,wz⟩ := h.swap_ports.attach zd
      have empty' : (overlap G B q p).card = 0 := by simpa only [inter_comm] using empty
      exact h.swap_ports.edge_to_other empty' wq wz
  have Wcount : (W.biUnion T).card ≤ localCap G A p q * localCap G A q p := calc
    _ ≤ ∑ z ∈ W, (T z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ W, localCap G A q p := sum_le_sum bound
    _ = W.card * localCap G A q p := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ wc
  have cover : R.card ≤ (W.biUnion T).card + (layer G B q 4).card := by
    apply card_cover
    intro x xr
    have xp := (mem_filter.mp xr).1
    have xnp := mem_nearSide.mpr ⟨(mem_layer.mp xp).1,(mem_layer.mp xp).2.le⟩
    by_cases c : ∃ z ∈ nearSide G B q, G.Adj x z
    · obtain ⟨z,zq,xz⟩ := c
      exact Or.inl (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zq,x,xr,xz⟩,mem_filter.mpr ⟨xnp,xz.symm⟩⟩)
    · have nq : x ∉ nearSide G B q := by
        intro nq
        have m : x ∈ overlap G B p q := mem_inter.mpr ⟨xnp,nq⟩
        rw [card_eq_zero.mp empty] at m
        simp at m
      exact Or.inr (h.atFour xp nq (fun z hz e => c ⟨z,hz,e⟩))
  change R.card ≤ _
  omega

private theorem Mixed.highBridge (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0)
    {v : V} (vp : v ∈ contacts G B p) (vh : G.secondSmallestDegree ≤ G.degree v) :
    G.secondSmallestDegree ≤ (contacts G B p).card + localCap G A p q * localCap G A q p +
      (layer G B q 4).card := by
  let R := contacts G (layer G B p 2) v
  have cv := h.bridge_count empty vp
  have sub : insert v (contacts G B v) ⊆ contacts G B p ∪ R := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ vp
    obtain ⟨xb,vx⟩ := mem_filter.mp hx
    have n := h.mark_neighbor_near vp xb vx
    rw [h.nearSplit] at n
    exact (mem_union.mp n).elim (mem_union_left _) (fun xl => mem_union_right _ (mem_filter.mpr ⟨xl,vx⟩))
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [card_insert_of_notMem (by simp [contacts])] at b
  have d := h.degree_inside_row vp
  change _ ≤ (contacts G B p).card + R.card at b
  change R.card ≤ _ at cv
  omega

private theorem Mixed.lowBridge (h : Mixed G A B p q) (empty : (overlap G B p q).card = 0)
    (fzero : (farSide G B p q).card = 0)
    (low : ¬ ∃ v ∈ contacts G B p, G.secondSmallestDegree ≤ G.degree v) :
    G.secondSmallestDegree ≤ localCap G A p q + localCap G A p q * localCap G A q p +
      (layer G B q 4).card := by
  classical
  obtain ⟨v,vp,_⟩ := h.contact
  have vl : G.degree v < G.secondSmallestDegree := by by_contra! a; exact low ⟨v,vp,a⟩
  have only (z : V) (zp : z ∈ contacts G B p) : z = v := by
    by_contra ne
    exact (degree_pair (G := G) z v ne).elim (fun hi => low ⟨z,zp,hi⟩) vl.not_ge
  have pc : (contacts G B p).card ≤ 1 := card_le_one.mpr (fun x xp y yp =>
    (only x xp).trans (only y yp).symm)
  have cov : (layer G B p 2) ⊆ contacts G (layer G B p 2) v := by
    intro x xp
    obtain ⟨z,zp,zx⟩ := h.attach xp
    exact mem_filter.mpr ⟨xp,only z zp ▸ zx⟩
  have de := h.degree_inside_row vp
  have mv := G.minDegree_le_degree v
  have minimum := h.minimum
  obtain ⟨x,xx⟩ : (contacts G B v).Nonempty := card_pos.mp (by omega)
  obtain ⟨xb,vx⟩ := mem_filter.mp xx
  have ne := vx.ne.symm
  have xh := (degree_pair (G := G) x v ne).resolve_right vl.not_ge
  have xp := h.mark_neighbor_near vp xb vx
  have xNo (y : V) (xy : G.Adj x y) : y ∈ B := by
    rcases side_neighbors h.cut.swap xb xy with yb | ys
    · exact yb
    · rcases (show y=p ∨ y=q by simpa using ys) with eq | eq
      · rw [eq] at xy
        exact (ne (only x (mem_filter.mpr ⟨xb,xy.symm⟩))).elim
      · rw [eq] at xy
        have xq := h.swap_ports.mark_near (mem_filter.mpr ⟨xb,xy.symm⟩)
        have m : x ∈ overlap G B p q := mem_inter.mpr ⟨xp,xq⟩
        rw [card_eq_zero.mp empty] at m
        simp at m
  have bd := bound_neighbor (nearSide G B p ∪ contacts G (nearSide G B q) x)
    (mem_union_left _ xp) (fun y xy => by
      have yb := xNo y xy
      have yn : y ∈ nearSide G B p ∪ nearSide G B q := by
        by_contra no
        have m : y ∈ farSide G B p q := mem_sdiff.mpr ⟨yb,no⟩
        rw [card_eq_zero.mp fzero] at m
        simp at m
      exact (mem_union.mp yn).elim (mem_union_left _)
        (fun yq => mem_union_right _ (mem_filter.mpr ⟨yq,xy⟩)))
  have ub := card_union_le (nearSide G B p) (contacts G (nearSide G B q) x)
  have pd := h.edge_to_other empty vp vx
  have nc : (nearSide G B p).card ≤ (contacts G B p).card + (layer G B p 2).card := by
    rw [h.nearSplit]
    exact card_union_le _ _
  have bc := h.bridge_count empty vp
  have cc := card_le_card cov
  omega


private theorem Mixed.marked_of_far_low (h : Mixed G A B p q) (da : ¬∃ x, Deep G A {p,q} x)
    {y : V} (yb : y ∈ B) (yl : G.degree y < G.secondSmallestDegree) :
    ports G A {p,q} = A := by
  apply eq_of_subset_of_card_le (filter_subset _ _)
  apply card_le_card
  intro x xa
  have ne : x ≠ y := fun eq => Finset.disjoint_left.mp h.cut.apart xa (eq ▸ yb)
  have xh := (degree_pair (G := G) x y ne).resolve_right yl.not_ge
  by_contra no
  exact da ⟨x,xa,xh,fun i hi e => no (mem_filter.mpr ⟨xa,i,hi,e⟩)⟩

private theorem Mixed.farHasBonus (h : Mixed G A B p q)
    (da : ¬∃ x, Deep G A {p,q} x) (wide : 2*G.secondSmallestDegree-1 < B.card)
    (fpos : 0 < (farSide G B p q).card) :
    1 ≤ (layer G B p 4).card + (layer G B q 4).card := by
  classical
  obtain ⟨y,yf⟩ := card_pos.mp fpos
  obtain ⟨yb,yp,yq⟩ := h.far_info yf
  have yl : G.degree y < G.secondSmallestDegree := by
    by_contra! hi
    have := h.small_of_high_far yb hi yp yq
    omega
  have notp : ¬G.Adj y p := fun e => by have := dist_eq_one_iff_adj.mpr e; omega
  have notq : ¬G.Adj y q := fun e => by have := dist_eq_one_iff_adj.mpr e; omega
  have existsx := h.conn.preconnected.exists_adj_of_nontrivial y
  obtain ⟨x,yx⟩ := existsx
  have xb := (side_neighbors h.cut.swap yb yx).resolve_right (fun xs => by
    rcases (show x=p ∨ x=q by simpa using xs) with rfl | rfl
    · exact notp yx
    · exact notq yx)
  have xh := (degree_pair (G := G) x y yx.ne.symm).resolve_right yl.not_ge
  have xn : x ∈ nearSide G B p ∨ x ∈ nearSide G B q := by
    apply mem_union.mp
    by_contra no
    obtain ⟨_,xp,xq⟩ := h.far_info (mem_sdiff.mpr ⟨xb,no⟩)
    have := h.small_of_high_far xb xh xp xq
    omega
  have tri (i : V) := h.conn.dist_triangle (u:=y) (v:=x) (w:=i)
  have dx (i : V) : G.dist y i ≤ 1 + G.dist i x := by
    simpa only [dist_eq_one_iff_adj.mpr yx,G.dist_comm (u:=x) (v:=i)] using tri i
  have minimum : G.dist y p = 3 ∨ G.dist y q = 3 := by
    rcases xn with xp | xq
    · left; have := (mem_nearSide.mp xp).2; have := dx p; omega
    · right; have := (mem_nearSide.mp xq).2; have := dx q; omega
  have notboth : ¬ (G.dist y p = 3 ∧ G.dist y q = 3) := by
    rintro ⟨dp,dq⟩
    have ev (a : V) (aa : a ∈ A) : Even (G.dist y a) := by
      have ap : a ∈ ports G A {p,q} := by rwa [h.marked_of_far_low da yb yl]
      obtain ⟨_,i,is,ia⟩ := mem_filter.mp ap
      have dd (j : V) (js : j ∈ ({p,q}:Finset V)) : G.dist y j = 3 := by
        rcases (show j=p ∨ j=q by simpa using js) with rfl | rfl <;> assumption
      have hi := h.conn.dist_triangle (u:=y) (v:=i) (w:=a)
      rw [dd i is,dist_eq_one_iff_adj.mpr ia] at hi
      obtain ⟨j,js,eq⟩ := cross_dist h.conn h.cut.swap yb aa
      have pos : 0 < G.dist j a := Nat.pos_of_ne_zero (fun e =>
        disjoint_left.mp h.cut.left_cut aa ((h.conn.dist_eq_zero_iff.mp e) ▸ js))
      have dj := dd j js
      have four : G.dist y a = 4 := by omega
      rw [four]
      decide
    have b := even_boundary h.conn h.cut h.connectivity (by simp [h.ne]) h.cap
      (X := A) (fun _ hx => hx) yb ev
    have e : Graph189PortLabels.support G {p,q} y = ∅ := by
      ext v
      simp [Graph189PortLabels.support]
      rintro (rfl | rfl) <;> assumption
    rw [e,card_empty,Nat.add_zero] at b
    have := h.aSize
    have := h.seven
    omega
  have step (i j : V) (hs : Mixed G A B i j)
      (di : G.dist y i = 3) (dj : 4 ≤ G.dist y j) :
      1 ≤ (layer G B j 4).card := by
    by_cases four : G.dist y j = 4
    · exact card_pos.mpr ⟨y,mem_layer.mpr ⟨yb,by rwa [dist_comm]⟩⟩
    have xj : x ∉ nearSide G B j := fun z => by have := (mem_nearSide.mp z).2; have := dx j; omega
    have xi : x ∈ nearSide G B i := by
      by_contra no
      have fy : x ∈ farSide G B i j := mem_sdiff.mpr ⟨xb,fun hy => (mem_union.mp hy).elim no xj⟩
      obtain ⟨_,a,b⟩ := hs.far_info fy
      have := hs.small_of_high_far xb xh a b
      omega
    have dl : G.dist i x = 2 := by
      have := (mem_nearSide.mp xi).2
      have := dx i
      omega
    have no (z : V) (zj : z ∈ nearSide G B j) (xz : G.Adj x z) : False := by
      have a := (mem_nearSide.mp zj).2
      have b := h.conn.dist_triangle (u:=j) (v:=z) (w:=x)
      rw [dist_eq_one_iff_adj.mpr xz.symm] at b
      have := dx j
      omega
    exact card_pos.mpr ⟨x,hs.atFour (mem_layer.mpr ⟨xb,dl⟩) xj no⟩
  rcases minimum with dp | dq
  · have := step p q h dp (by by_contra! lt; exact notboth ⟨dp,by omega⟩)
    omega
  · have := step q p h.swap_ports dq (by by_contra! lt; exact notboth ⟨by omega,dq⟩)
    omega

private theorem Mixed.nearMark_low (h : Mixed G A B p q) (sz : A.card = G.secondSmallestDegree-1) :
    (nearMarks G A p q).card + (nearMarks G A q p).card ≤ 1 := by
  classical
  let L := A.filter (fun x => G.degree x < G.secondSmallestDegree)
  have lc : L.card ≤ 1 := card_le_one.mpr (fun x hx y hy => by
    by_contra ne
    exact (degree_pair (G := G) x y ne).elim (mem_filter.mp hx).2.not_ge
      (mem_filter.mp hy).2.not_ge)
  have incl (i j : V) (hs : Mixed G A B i j) (x : V)
      (hx : x ∈ nearMarks G A i j) : x ∈ L := by
    obtain ⟨_,ev⟩ := mem_inter.mp hx
    obtain ⟨xa,ne,ex⟩ := mem_evenIn.mp ev
    apply mem_filter.mpr
    refine ⟨xa,?_⟩
    by_contra! hi
    have e := hs.aUniversal sz xa hi (mem_union_right _ (by simp)) ne.symm
    rw [dist_eq_one_iff_adj.mpr e.symm] at ex
    simp at ex
  have ds : Disjoint (nearMarks G A p q) (nearMarks G A q p) := Finset.disjoint_left.mpr (by
    intro x hx hy
    have e := (mem_evenIn.mp (mem_inter.mp hx).2).2.2
    rw [dist_eq_one_iff_adj.mpr (mem_filter.mp (mem_inter.mp hy).1).2] at e
    simp at e)
  exact (card_add_le ds (incl p q h) (incl q p h.swap_ports)).trans lc

private theorem Mixed.low_unmarked_pay (h : Mixed G A B p q)
    (wide : 2*G.secondSmallestDegree-1 < B.card) (sm : A.card ≤ G.secondSmallestDegree)
    (non : 0 < (unmarked G A p q).card)
    (da : ¬∃ x, Deep G A {p,q} x) :
    G.secondSmallestDegree ≤ A.card ∧ 4 ≤ (evenIn G A p).card + (evenIn G A q).card := by
  classical
  obtain ⟨z,zu⟩ := card_pos.mp non
  obtain ⟨za,zn⟩ := mem_sdiff.mp zu
  have zn' (i : V) (is : i ∈ ({p,q}:Finset V)) : ¬ G.Adj z i :=
    fun e => zn (mem_filter.mpr ⟨za,i,is,e.symm⟩)
  have zl : G.degree z < G.secondSmallestDegree := by
    by_contra! hr
    exact da ⟨z,za,hr,fun i is e => zn' i is e.symm⟩
  have noCommon (u : V) (ua : u ∈ A) (up : G.Adj u p) (uq : G.Adj u q) : ¬ G.Adj z u := by
    intro e
    have := h.offset_cover ua up uq za (zn' p (by simp)) (zn' q (by simp)) e
    omega
  have aSz := h.aSize
  have ag : G.secondSmallestDegree ≤ A.card := by
    by_contra! lt
    have sz : A.card = G.secondSmallestDegree-1 := by omega
    obtain ⟨u,ua,uh⟩ := h.aHigh
    have ne : z ≠ u := fun eq => zl.not_ge (eq ▸ uh)
    have up := h.aUniversal sz ua uh (mem_union_right _ (show p∈({p,q}:Finset V) by simp))
      (h.nn A h.cut.left_cut ua).1.symm
    have uq := h.aUniversal sz ua uh (mem_union_right _ (show q∈({p,q}:Finset V) by simp))
      (h.nn A h.cut.left_cut ua).2.symm
    exact noCommon u ua up uq (h.aUniversal sz ua uh (mem_union_left _ za) ne).symm
  obtain ⟨u,ua,up,uq⟩ := h.common
  let N := G.neighborFinset z
  have ns : N ⊆ A := by
    intro x hx
    have e := (G.mem_neighborFinset z x).mp hx
    exact (side_neighbors h.cut za e).resolve_right (fun xs => zn' x xs e)
  have ub (x : V) (xn : x ∈ N) : x ∈ evenIn G A p ∨ x ∈ evenIn G A q := by
    have zx := (G.mem_neighborFinset z x).mp xn
    have xh := (degree_pair (G := G) x z zx.ne.symm).resolve_right zl.not_ge
    have xa := ns xn
    have xport : x ∈ ports G A {p,q} := by
      by_contra no
      exact da ⟨x,xa,xh,fun i is e => no (mem_filter.mpr ⟨xa,i,is,e⟩)⟩
    obtain ⟨_,i,is,ix⟩ := mem_filter.mp xport
    have opp (j : V) (js : j ∈ ({p,q}:Finset V)) (nij : i ≠ j) (uj : G.Adj u j)
        (no : ¬G.Adj x j) : x ∈ evenIn G A j := by
      have pair : ({i,j}:Finset V) = {p,q} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          rcases (show w=i ∨ w=j by simpa using hw) with wi | wj
          · exact wi.symm ▸ is
          · exact wj.symm ▸ js
        · simp [nij,h.ne]
      have sub : insert x (G.neighborFinset x) ⊆ insert i A := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_insert_of_mem xa
        have e := (G.mem_neighborFinset x w).mp hw
        rcases side_neighbors h.cut xa e with wa | ws
        · exact mem_insert_of_mem wa
        · rw [← pair] at ws
          rcases (show w=i ∨ w=j by simpa using ws) with wi | wj
          · exact mem_insert.mpr (Or.inl wi)
          · exact (no (wj ▸ e)).elim
      have isnt : i ∉ A := fun ia => disjoint_left.mp h.cut.left_cut ia is
      have cn : (insert i A).card ≤ (insert x (G.neighborFinset x)).card := by
        rw [card_insert_of_notMem isnt,card_insert_of_notMem (G.notMem_neighborFinset_self x),
          G.card_neighborFinset_eq_degree]
        omega
      have eq := eq_of_subset_of_card_le sub cn
      have ne : u ≠ x := fun e => no (e ▸ uj)
      have ux : G.Adj x u := by
        have t : u ∈ insert i A := mem_insert_of_mem ua
        rw [← eq] at t
        exact (G.mem_neighborFinset x u).mp ((mem_insert.mp t).resolve_left ne)
      have xj : x ≠ j := fun e => disjoint_left.mp h.cut.left_cut xa (e.symm ▸ js)
      exact mem_evenIn.mpr ⟨xa,xj,by simp [two_dist h.conn xj.symm (fun e => no e.symm) uj.symm ux.symm]⟩
    rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl
    · exact Or.inr (opp q (by simp) h.ne uq (fun xq => noCommon x xa ix.symm xq zx))
    · exact Or.inl (opp p (by simp) h.ne.symm up (fun xp => noCommon x xa xp ix.symm zx))
  have znE : z ∈ evenIn G A p ∨ z ∈ evenIn G A q := by
    obtain ⟨x,zx⟩ := h.conn.preconnected.exists_adj_of_nontrivial z
    have xa := ns ((G.mem_neighborFinset z x).mpr zx)
    have xh := (degree_pair (G := G) x z zx.ne.symm).resolve_right zl.not_ge
    have xp : x ∈ ports G A {p,q} := by
      by_contra no
      exact da ⟨x,xa,xh,fun i is e => no (mem_filter.mpr ⟨xa,i,is,e⟩)⟩
    obtain ⟨_,i,is,ix⟩ := mem_filter.mp xp
    have zi : z ≠ i := fun e => disjoint_left.mp h.cut.left_cut za (e.symm ▸ is)
    have ev : z ∈ evenIn G A i :=
      mem_evenIn.mpr ⟨za,zi,by simp [two_dist h.conn zi.symm (fun e => zn' i is e.symm) ix zx.symm]⟩
    rcases (show i=p ∨ i=q by simpa using is) with rfl | rfl
    · exact Or.inl ev
    · exact Or.inr ev
  have c := card_cover (X := evenIn G A p) (Y := evenIn G A q) (Z := insert z N)
    (fun x hx => (mem_insert.mp hx).elim (· ▸ znE) (ub x))
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self z),G.card_neighborFinset_eq_degree] at c
  have m := G.minDegree_le_degree z
  have md := h.minimum
  exact ⟨ag,by omega⟩


private theorem Mixed.nearMark_le (i j : V) :
    (nearMarks G A i j).card ≤ (evenIn G A i).card :=
  card_le_card inter_subset_right

private theorem Mixed.far_low (h : Mixed G A B p q) (wide : 2*G.secondSmallestDegree-1 < B.card)
    {x : V} (xf : x ∈ farSide G B p q) : G.degree x < G.secondSmallestDegree := by
  obtain ⟨xb,xp,xq⟩ := h.far_info xf
  by_contra! hi
  have := h.small_of_high_far xb hi xp xq
  omega

private theorem Mixed.far_zero (h : Mixed G A B p q) (wide : 2*G.secondSmallestDegree-1 < B.card)
    {x : V} (xl : G.degree x < G.secondSmallestDegree) (xn : x ∈ nearSide G B p ∪ nearSide G B q) :
    (farSide G B p q).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y yf
  have ne : x ≠ y := fun e => (mem_sdiff.mp yf).2 (e ▸ xn)
  exact (degree_pair (G := G) x y ne).elim xl.not_ge (h.far_low wide yf).not_ge

private theorem Mixed.aEven_zero (h : Mixed G A B p q) (sz : A.card = G.secondSmallestDegree-1)
    (hi : ∀ x ∈ A, G.secondSmallestDegree ≤ G.degree x) : (evenIn G A p).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x xe
  obtain ⟨xa,xp,ex⟩ := mem_evenIn.mp xe
  have e : G.Adj x p :=
    h.aUniversal sz xa (hi x xa) (mem_union_right _ (by simp)) xp.symm
  rw [dist_eq_one_iff_adj.mpr e.symm] at ex
  simp at ex

private theorem Mixed.aHigh_of_lowB (h : Mixed G A B p q) {y : V}
    (yb : y ∈ B) (yl : G.degree y < G.secondSmallestDegree) : ∀ x ∈ A, G.secondSmallestDegree ≤ G.degree x := by
  intro x xa
  have ne : x ≠ y := fun e => Finset.disjoint_left.mp h.cut.apart xa (e ▸ yb)
  exact (degree_pair (G := G) x y ne).resolve_right yl.not_ge

private theorem Mixed.noOverlapSavings (h : Mixed G A B p q) (da : ¬∃ x, Deep G A {p,q} x)
    (wide : 2*G.secondSmallestDegree-1 < B.card) (empty : (overlap G B p q).card = 0) :
    4+(farSide G B p q).card ≤ (evenIn G A p).card + (evenIn G A q).card +
      (layer G B p 4).card + (layer G B q 4).card ∧
    (2*G.secondSmallestDegree-3 ≤ A.card → 5+(farSide G B p q).card ≤
      (evenIn G A p).card + (evenIn G A q).card + (layer G B p 4).card + (layer G B q 4).card) := by
  classical
  let a := (ports G A {p,q}).card
  let s := (evenIn G A p).card+(evenIn G A q).card
  let f := (farSide G B p q).card
  let e := (layer G B p 4).card+(layer G B q 4).card
  let l := localCap G A p q
  let r := localCap G A q p
  let t := (nearMarks G A p q).card+(nearMarks G A q p).card
  have group : (evenIn G A p).card+(evenIn G A q).card+
      (layer G B p 4).card+(layer G B q 4).card = s+e := by
    dsimp only [s,e]
    omega
  simp only [group]
  change 4+f ≤ s+e ∧ (2*G.secondSmallestDegree-3 ≤ A.card → 5+f ≤ s+e)
  have ep : (overlap G B q p).card = 0 := by simpa only [inter_comm] using empty
  have ⟨lp,lo⟩ := h.localCapEq empty
  have ⟨rq,ro⟩ := h.swap_ports.localCapEq ep
  rw [ports_comm] at rq
  have pt := Mixed.nearMark_le (G := G) (A := A) p q
  have qt := Mixed.nearMark_le (G := G) (A := A) q p
  have ts : t ≤ s := by dsimp only [t,s]; omega
  have lr : l+r+2*a=2*G.secondSmallestDegree+t := by
    change l+a = _ at lp
    change r+a = _ at rq
    dsimp only [t]
    omega
  change 1 ≤ l at lo
  change 1 ≤ r at ro
  have af := h.aSplit
  have un := nondeep_count da
  change (unmarked G A p q).card ≤ 1 at un
  change (unmarked G A p q).card + a = A.card at af
  have aSz := h.aSize
  have seven := h.seven
  have fs : f ≤ 1 := card_le_one.mpr (fun x hx y hy => by
    by_contra ne
    exact (degree_pair (G := G) x y ne).elim (h.far_low wide hx).not_ge (h.far_low wide hy).not_ge)
  have eb : f=0 ∨ 1 ≤ e := by
    by_cases hz : f=0
    · exact Or.inl hz
    · exact Or.inr (h.farHasBonus da wide (by change 0 < f; omega))
  have af' : f=0 ∨ a=A.card := by
    by_cases hz : f=0
    · exact Or.inl hz
    · obtain ⟨y,yf⟩ := card_pos.mp (show 0 < f by omega)
      exact Or.inr (congrArg Finset.card (h.marked_of_far_low da (h.far_info yf).1 (h.far_low wide yf)))
  have long : 2*G.secondSmallestDegree-3 ≤ A.card → 5+f ≤ s+e := by intro hl; omega
  refine ⟨?_,long⟩
  by_contra! fail
  have sl : s ≤ 3 := by omega
  have allNearSmall : a = G.secondSmallestDegree-1 → t ≤ 1 := by
    intro asz
    by_cases az : A.card = G.secondSmallestDegree-1
    · exact h.nearMark_low az
    · have amax : A.card ≤ G.secondSmallestDegree := by omega
      have uu : 0 < (unmarked G A p q).card := by omega
      have pay := h.low_unmarked_pay wide amax uu da
      change _ ∧ 4 ≤ s at pay
      omega
  have al : G.secondSmallestDegree-1 ≤ a := by
    by_contra! low
    have amax : A.card ≤ G.secondSmallestDegree := by omega
    have uu : 0 < (unmarked G A p q).card := by omega
    have pp := h.low_unmarked_pay wide amax uu da
    omega
  have small : l+r ≤ 3 := by
    by_cases aeq : a=G.secondSmallestDegree-1
    · have := allNearSmall aeq
      omega
    · omega
  have strict (fn : f=1) (hs : s≤1) : l*r = 1 := by
    have ae : a=A.card := af'.resolve_left (by omega)
    have asz : A.card=G.secondSmallestDegree-1 := by omega
    obtain ⟨y,yf⟩ := card_pos.mp (show 0 < f by omega)
    have hi := h.aHigh_of_lowB (h.far_info yf).1 (h.far_low wide yf)
    have sp := h.aEven_zero asz hi
    have sq := h.swap_ports.aEven_zero asz hi
    have ss : s=0 := by dsimp only [s]; omega
    have hl : l=1 := by omega
    have hr : r=1 := by omega
    simp [hl,hr]
  have prod : l*r ≤ 2 := by
    have cases : l = 1 ∨ r = 1 := by omega
    rcases cases with eq | eq
    · rw [eq,one_mul]; omega
    · rw [eq,mul_one]; omega
  have prod1 : (s=0 ∨ f=1 ∧ s≤1) → l*r=1 := by
    intro h0
    rcases h0 with h0 | ⟨f1,s1⟩
    · have hl : l=1 := by omega
      have hr : r=1 := by omega
      simp [hl,hr]
    · exact strict f1 s1
  by_cases hp : ∃ v ∈ contacts G B p, G.secondSmallestDegree ≤ G.degree v
  · obtain ⟨v,vp,vh⟩ := hp
    have hP := h.highBridge empty vp vh
    change G.secondSmallestDegree ≤ _ + l*r + _ at hP
    by_cases hq : ∃ w ∈ contacts G B q, G.secondSmallestDegree ≤ G.degree w
    · obtain ⟨w,wq,wh⟩ := hq
      have hQ := h.swap_ports.highBridge ep wq wh
      change G.secondSmallestDegree ≤ _ + r*l + _ at hQ
      rw [Nat.mul_comm r l] at hQ
      have b := h.bCounts
      have bm := h.bMarkBound
      by_cases special : s=0 ∨ f=1 ∧ s≤1
      · have := prod1 special
        dsimp only [e] at fail
        omega
      · dsimp only [e] at fail
        omega
    · have f0 : f=0 := by
        obtain ⟨w,wq,_⟩ := h.swap_ports.contact
        have wl : G.degree w < G.secondSmallestDegree := by by_contra! hi; exact hq ⟨w,wq,hi⟩
        exact h.far_zero wide wl (mem_union_right _ (h.swap_ports.mark_near wq))
      have f0' : (farSide G B q p).card = 0 := by
        change (B \ (nearSide G B p ∪ nearSide G B q)).card = 0 at f0
        change (B \ (nearSide G B q ∪ nearSide G B p)).card = 0
        rw [union_comm]
        exact f0
      have hQ := h.swap_ports.lowBridge ep f0' hq
      change G.secondSmallestDegree ≤ r + r*l + _ at hQ
      rw [Nat.mul_comm r l] at hQ
      by_cases s0 : s=0
      · have := prod1 (Or.inl s0)
        have : r=1 := by omega
        dsimp only [e] at fail
        omega
      · dsimp only [e] at fail
        omega
  · have f0 : f=0 := by
      obtain ⟨v,vp,_⟩ := h.contact
      have vl : G.degree v < G.secondSmallestDegree := by by_contra! hi; exact hp ⟨v,vp,hi⟩
      exact h.far_zero wide vl (mem_union_left _ (h.mark_near vp))
    have hP := h.lowBridge empty f0 hp
    change G.secondSmallestDegree ≤ l + l*r + _ at hP
    by_cases s0 : s=0
    · have := prod1 (Or.inl s0)
      have : l=1 := by omega
      dsimp only [e] at fail
      omega
    · dsimp only [e] at fail
      omega

private theorem Mixed.shallowBwide (h : Mixed G A B p q)
    (da : ¬∃ x, Deep G A {p,q} x) (wide : 2*G.secondSmallestDegree-1 < B.card) :
    (unmarked G B p q).card ≤ 2*G.secondSmallestDegree-3 ∧ B.card ≤ 3*G.secondSmallestDegree-6 ∧
      (2*G.secondSmallestDegree-3 ≤ A.card → B.card ≤ 3*G.secondSmallestDegree-7) := by
  classical
  let a := (ports G A {p,q}).card
  let b := (ports G B {p,q}).card
  let f := (farSide G B p q).card
  let o := (overlap G B p q).card
  let s := (evenIn G A p).card+(evenIn G A q).card
  let e := (layer G B p 4).card+(layer G B q 4).card
  let c := (contacts G A p ∩ contacts G A q).card
  have aspl := h.aSplit
  have bspl := h.bSplit
  have un := nondeep_count da
  change (unmarked G A p q).card ≤ 1 at un
  have seven := h.seven
  have amin := h.aSize
  have bm : b ≤ G.secondSmallestDegree := h.bMarkBound
  have as' : (unmarked G A p q).card+a=A.card := aspl
  have bs' : (unmarked G B p q).card+b=B.card := bspl
  have fs : f ≤ 1 := card_le_one.mpr (fun x hx y hy => by
    by_contra ne
    exact (degree_pair (G := G) x y ne).elim (h.far_low wide hx).not_ge (h.far_low wide hy).not_ge)
  have savings := h.savings
  have sb : (unmarked G B p q).card+o+s+e ≤ 2*G.secondSmallestDegree-2+f := by
    dsimp only [o,s,e,f]
    omega
  have finish (cost : 4+f ≤ o+s+e) (long : 2*G.secondSmallestDegree-3 ≤ A.card → 5+f ≤ o+s+e) :
      (unmarked G B p q).card ≤ 2*G.secondSmallestDegree-3 ∧ B.card ≤ 3*G.secondSmallestDegree-6 ∧
        (2*G.secondSmallestDegree-3 ≤ A.card → B.card ≤ 3*G.secondSmallestDegree-7) := by
    exact ⟨by omega,by omega,fun big => by have := long big; omega⟩
  by_cases zero : o=0
  · have no := h.noOverlapSavings da wide zero
    have group : (evenIn G A p).card+(evenIn G A q).card+
        (layer G B p 4).card+(layer G B q 4).card = s+e := by
      dsimp only [s,e]
      omega
    rw [group] at no
    change 4+f ≤ s+e ∧ (2*G.secondSmallestDegree-3 ≤ A.card → 5+f ≤ s+e) at no
    exact finish (by have := no.1; omega) (fun big => by have := no.2 big; omega)
  by_cases opp : ∃ v ∈ contacts G B p, ∃ w ∈ contacts G B q, G.Adj v w
  · obtain ⟨v,vp,w,wq,edge⟩ := opp
    have ov : 2 ≤ o := h.adjacent_two vp wq edge
    have one (high : G.secondSmallestDegree ≤ G.degree v) : (contacts G A q).card ≤ o :=
      h.adjacent_overlap vp wq edge high
    have two (high : G.secondSmallestDegree ≤ G.degree w) : (contacts G A p).card ≤ o := by
      have d := h.swap_ports.adjacent_overlap wq vp edge.symm high
      simpa only [inter_comm] using d
    have hp := h.aMarkBound
    have hq := h.swap_ports.aMarkBound
    have ⟨cc,cp⟩ := h.contact_counts
    change a+c = _ at cc
    change 1 ≤ c at cp
    have ci := card_le_card (inter_subset_left : contacts G A p ∩ contacts G A q ⊆ contacts G A p)
    have cj := card_le_card (inter_subset_right : contacts G A p ∩ contacts G A q ⊆ contacts G A q)
    change c ≤ _ at ci
    change c ≤ _ at cj
    have any : c ≤ o ∧ a+c+1 ≤ o+G.secondSmallestDegree := by
      rcases degree_pair (G := G) v w edge.ne with vh | wh
      · have oq := one vh
        omega
      · have op := two wh
        omega
    by_cases rich : G.secondSmallestDegree-1 ≤ b
    · have rd := h.rich_count rich
      have rd' : A.card + (unmarked G A p q).card+2*b ≤ 2*G.secondSmallestDegree+c+s := by
        dsimp only [b,c,s]
        omega
      obtain ⟨cO,_⟩ := any
      exact ⟨by omega,by omega,fun _ => by omega⟩
    · have both : f=0 ∨ a+c ≤ 2*o := by
        by_cases vh : G.secondSmallestDegree ≤ G.degree v
        · by_cases wh : G.secondSmallestDegree ≤ G.degree w
          · have op := two wh
            have oq := one vh
            exact Or.inr (by omega)
          · exact Or.inl (h.far_zero wide (by omega : G.degree w < G.secondSmallestDegree)
              (mem_union_right _ (h.swap_ports.mark_near wq)))
        · exact Or.inl (h.far_zero wide (by omega : G.degree v < G.secondSmallestDegree)
            (mem_union_left _ (h.mark_near vp)))
      have ac : f=0 ∨ a=A.card := by
        by_cases fz : f=0
        · exact Or.inl fz
        · obtain ⟨y,yf⟩ := card_pos.mp (show 0 < f by omega)
          exact Or.inr (congrArg Finset.card (h.marked_of_far_low da (h.far_info yf).1 (h.far_low wide yf)))
      obtain ⟨_,charge⟩ := any
      exact ⟨by omega,by omega,fun _ => by omega⟩
  push Not at opp
  have pt := Mixed.nearMark_le (G := G) (A := A) p q
  have qt := Mixed.nearMark_le (G := G) (A := A) q p
  have portSum : (nearMarks G A p q).card+(nearMarks G A q p).card ≤ s := by
    dsimp only [s]
    omega
  have shared (z : V) (zo : z ∈ overlap G B p q) :
      G.degree z+1+2*a ≤ o+2*G.secondSmallestDegree+(nearMarks G A p q).card+(nearMarks G A q p).card :=
    h.shared_degree opp zo
  by_cases hi : ∃ z ∈ overlap G B p q, G.secondSmallestDegree ≤ G.degree z
  · obtain ⟨z,zo,zh⟩ := hi
    have d := shared z zo
    have ac : f=0 ∨ a=A.card := by
      by_cases fz : f=0
      · exact Or.inl fz
      · obtain ⟨y,yf⟩ := card_pos.mp (show 0 < f by omega)
        exact Or.inr (congrArg Finset.card (h.marked_of_far_low da (h.far_info yf).1 (h.far_low wide yf)))
    apply finish <;> omega
  · obtain ⟨z,zo⟩ : (overlap G B p q).Nonempty := card_pos.mp (by omega)
    have zl : G.degree z < G.secondSmallestDegree := by by_contra! hr; exact hi ⟨z,zo,hr⟩
    have zb := (mem_nearSide.mp (mem_inter.mp zo).1).1
    have fz : f=0 := h.far_zero wide zl (mem_union_left _ (mem_inter.mp zo).1)
    have ae : a=A.card := congrArg Finset.card (h.marked_of_far_low da zb zl)
    have d := shared z zo
    have zm := G.minDegree_le_degree z
    have md := h.minimum
    have amin' : G.secondSmallestDegree ≤ a := by
      by_contra! lo
      have ae' : A.card=G.secondSmallestDegree-1 := by omega
      have hh := h.aHigh_of_lowB zb zl
      have ep := h.aEven_zero ae' hh
      have eq := h.swap_ports.aEven_zero ae' hh
      have small : o ≤ 1 := card_le_one.mpr (fun x hx y hy => by
        by_contra ne
        exact (degree_pair (G := G) x y ne).elim (fun hr => hi ⟨x,hx,hr⟩)
          (fun hr => hi ⟨y,hy,hr⟩))
      omega
    apply finish <;> omega

end Graph189MixedCensus

open SimpleGraph Finset Graph189MixedCensus Graph189DeepCommonPair
open Graph189MixedDeepCounts (ports)

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  unfold OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3
  dsimp only
  intro V _ _ _ G _ hc cap seven _ _ minimum vc A B p q ne cut conA conB privateB nonedge common _
  classical
  obtain ⟨an,bn,ab,as_,bs,cover,nocross⟩ := cut
  have h : Mixed G A B p q :=
    ⟨hc,fun x => by simpa only [Nat.add_comm] using cap x,seven,minimum,vc,
      ⟨an,bn,ab,as_,bs,cover,nocross⟩,conA,conB,ne,nonedge,
      (by obtain ⟨u,ua,e⟩ := common; exact ⟨u,ua,e p (by simp),e q (by simp)⟩),privateB⟩
  let k := G.secondSmallestDegree
  change Fintype.card V ≤ 5*k-5 ∧
    ((B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A {p,q}).card) ∨
      (A.card+1≤2*k ∧ B.card<2*(k-1)+(ports G B {p,q}).card)) ∧
    min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))+(B.card-(2*k-2))+3≤k
  have total := Graph189SmallMixedPair.total h.cut (by simp [ne])
  have aspl := h.aSplit
  have bspl := h.bSplit
  change 7 ≤ k at seven
  have left (a : (unmarked G A p q).card ≤ 2*k-3) (b : B.card ≤ 2*k-1) :
      B.card+1≤2*k ∧ A.card<2*(k-1)+(ports G A {p,q}).card := by omega
  by_cases da : ∃ x, Deep G A {p,q} x
  · obtain ⟨a,b,au,pop⟩ := h.deepA_counts da
    change A.card ≤ 3*k-6 at a
    change B.card ≤ 2*k-1 at b
    change (unmarked G A p q).card ≤ 2*k-3 at au
    change A.card+B.card ≤ 5*k-8 at pop
    refine ⟨by omega,Or.inl (left au b),?_⟩
    have bound := min_le_right (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3)))
    omega
  · have asmall := nondeep_count da
    change (unmarked G A p q).card ≤ 1 at asmall
    have am := h.aUpperMarks
    change (ports G A {p,q}).card ≤ 2*k-3 at am
    have aa : A.card ≤ 2*k-2 := by omega
    have smallLoss : min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3))) ≤ 2 :=
      (min_le_left _ _).trans (by omega)
    by_cases bb : B.card ≤ 2*k-1
    · exact ⟨by omega,Or.inl (left (by omega) bb),by omega⟩
    · obtain ⟨bu,bs,improve⟩ := h.shallowBwide da (by omega)
      change (unmarked G B p q).card ≤ 2*k-3 at bu
      change B.card ≤ 3*k-6 at bs
      change 2*k-3 ≤ A.card → B.card ≤ 3*k-7 at improve
      refine ⟨by omega,Or.inr ⟨by omega,by omega⟩,?_⟩
      by_cases big : 2*k-3 ≤ A.card
      · have := improve big
        omega
      · have s : min (max 1 (A.card-(2*k-4))) (max 2 (A.card-(2*k-3))) ≤ 1 :=
          (min_le_left _ _).trans (by omega)
        omega

