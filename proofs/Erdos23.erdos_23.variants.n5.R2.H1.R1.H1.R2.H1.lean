import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2
import Mathlib

/-! # Independent exceptions at a dominating pentagon

Classify vertices by their pentagon neighbours. The size profile determines a
finite family of cuts and bounds on feasible edge counts. A checked subdivision
handles the profiles with an explicit cut, leaving 6,044 canonical profiles.
For the remaining profiles, integer linear combinations of valid graph bounds
rule out every graph having all cuts above the target. Counts of monochromatic
edges sum over both orientations.
-/

namespace PentagonLargeIndependent
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2 (even_cost)

/- Reproduced from reductions/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.lean,
   revision cfc013403c8f. -/
/- Large-independent-set argument by @synthrosai (n5 desk notes 86740, 86767, 86816). -/
/- Removing a large independent set

Choose thirteen independent vertices and write B for the graph on the other
twelve. If B has at most 25 edges, the partition already suffices. Otherwise
choose a vertex r of B uniformly, cut its neighbourhood from its complement,
and put each of the thirteen vertices opposite most of its neighbours.

For an independent set I of neighbours in B, let K be the sum of their
degrees and t the number of vertices outside I. The edges outside I satisfy
Mantel's bound 4(e − K) ≤ t². Averaging over r bounds the loss on edges
incident to I by min(K, |I|t − K) / 12. Cauchy–Schwarz bounds the sum of
squared degrees on I and on its complement. The finite inequality below
combines these bounds to make the expected total loss strictly below 26. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem num_twelve : ∀ (e : Fin 67) (h : Fin 13) (K : Fin 67),
    26 ≤ e.val → K.val ≤ e.val → K.val ≤ h.val * (12-h.val) →
    4*(e.val-K.val) ≤ (12-h.val)^2 →
    12*e.val+13*min K.val (h.val*(12-h.val)-K.val) <
      312+K.val^2 / max 1 h.val+(2*e.val-K.val)^2/max 1 (12-h.val) := by
  decide +kernel

private theorem turan_small : ∀ t : Fin 13,
    4 * ((t.val^2-(t.val%2)^2)*(2-1)/(2*2)+(t.val%2).choose 2) ≤ t.val^2 := by
  decide +kernel

open scoped Classical in
private theorem indep_degree_internal {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (tf : B.CliqueFree 3) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) (small : Iᶜ.card ≤ 12) :
    let K := ∑ i ∈ I, B.degree i
    K ≤ B.edgeFinset.card ∧ 4*(B.edgeFinset.card-K) ≤ Iᶜ.card^2 := by
  classical
  let H := B.between (I : Set V) (Iᶜ : Finset V)
  have disj : Disjoint (I : Set V) (Iᶜ : Finset V) := by
    rw [Finset.coe_compl]; exact disjoint_compl_right
  have hb : H.IsBipartiteWith I (Iᶜ : Finset V) := between_isBipartiteWith disj
  have hs : H ≤ B := between_le
  have same (x : V) (hx : x ∈ I) : H.degree x = B.degree x := by
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset]
    exact ⟨fun h => hs h,fun h => ⟨h,Or.inl ⟨hx,mem_compl.mpr (fun hy => ind x hx y hy h)⟩⟩⟩
  have kept : (∑ x ∈ I, B.degree x) = H.edgeFinset.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hb]
    exact sum_congr rfl (fun x h => (same x h).symm)
  let T := Iᶜ
  let D := B.induce (T : Set V)
  have omitted : B.edgeFinset \ H.edgeFinset ⊆
      D.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨xy,nh⟩ := mem_sdiff.mp he
      have adj : B.Adj x y := by simpa using xy
      have notBetween : ¬H.Adj x y := by simpa using nh
      have xt : x ∈ T := by
        apply mem_compl.mpr
        intro xi
        exact notBetween ⟨adj,Or.inl ⟨xi, mem_compl.mpr (fun yi => ind x xi y yi adj)⟩⟩
      have yt : y ∈ T := by
        apply mem_compl.mpr
        intro yi
        exact notBetween ⟨adj,Or.inr ⟨mem_compl.mpr (fun xi => ind x xi y yi adj),yi⟩⟩
      refine mem_map.mpr ⟨s(⟨x,xt⟩, ⟨y,yt⟩), ?_, by simp⟩
      exact mem_edgeFinset.mpr (show D.Adj ⟨x,xt⟩ ⟨y,yt⟩ from adj)
  have dc : D.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have dt := dc.card_edgeFinset_le (r:=2)
  have cardT : Fintype.card ↑(↑T : Set V) = T.card := by simp
  dsimp only at dt
  rw [cardT] at dt
  have numer : 4*((T.card^2-(T.card%2)^2)*(2-1)/(2*2)+(T.card%2).choose 2) ≤ T.card^2 :=
    turan_small ⟨T.card,by change Iᶜ.card < 13; omega⟩
  have size := card_le_card omitted
  rw [card_map] at size
  have part : (B.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card = B.edgeFinset.card :=
    card_sdiff_add_card_eq_card (edgeFinset_mono hs)
  dsimp only
  rw [kept]
  refine ⟨(edgeFinset_mono hs |> card_le_card), ?_⟩
  have count : B.edgeFinset.card - H.edgeFinset.card ≤ D.edgeFinset.card := by omega
  exact (Nat.mul_le_mul_left 4 count).trans ((Nat.mul_le_mul_left 4 dt).trans numer)

open scoped Classical in
/-- For each independent neighbour set in a twelve-vertex core, sum the losses
from uniformly chosen neighbourhood cuts. The sum of degree squares counts
the retained core edges over all twelve choices. -/
theorem twelve_independent_bound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (order : Fintype.card V = 12) (tf : B.CliqueFree 3)
    (many : 26 ≤ B.edgeFinset.card) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let k (x : V) := (I.filter (B.Adj x)).card
    12*B.edgeFinset.card + 13*(∑ x, min (k x) (I.card-k x)) <
      312+(∑ x, B.degree x ^ 2) := by
  classical
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  let e := B.edgeFinset.card
  let s₁ := ∑ i ∈ I, B.degree i ^ 2
  let s₂ := ∑ i ∈ I', B.degree i ^ 2
  have partI : I.card + I'.card = 12 := by
    have bound := card_le_univ I
    rw [order] at bound
    simp only [I',card_compl,order]
    omega
  have cardI : I.card ≤ 12 := by omega
  have cardT : I'.card ≤ 12 := by omega
  have Tdef : I'.card = 12-I.card := by omega
  obtain ⟨Ke,em⟩ := indep_degree_internal B tf I ind cardT
  change K ≤ e at Ke
  change 4*(e-K) ≤ I'.card^2 at em
  have total : (∑ x, k x) = K := by
    simp only [k,card_filter,K]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl (fun x _ => by simp only [adj_comm])
  have zeroI (x : V) (hx : x ∈ I) : k x = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (ind x hx)
  have kt : (∑ x ∈ I', k x) = K := by
    have q := sum_add_sum_compl I k
    have z : (∑ x ∈ I, k x) = 0 := sum_eq_zero zeroI
    change _ + (∑ x ∈ I', k x) = _ at q
    omega
  have k_le (x : V) : k x ≤ I.card := card_filter_le _ _
  have capacity : K ≤ I.card*I'.card := by
    have q := sum_le_sum (s:=I') (fun x _ => k_le x)
    simpa [kt,Nat.mul_comm] using q
  have total_min : (∑ x, min (k x) (I.card-k x)) ≤ min K (I.card*I'.card-K) := by
    have L := sum_le_sum (s:=univ) (fun x _ => min_le_left (k x) (I.card-k x))
    rw [total] at L
    apply le_min L
    have z : (∑ x ∈ I, min (k x) (I.card-k x)) = 0 :=
      sum_eq_zero (fun x hx => by simp [zeroI x hx])
    have q := sum_add_sum_compl I (fun x => min (k x) (I.card-k x))
    change _ + (∑ x ∈ I', _) = _ at q
    have R := sum_le_sum (s:=I') (fun x _ => min_le_right (k x) (I.card-k x))
    have ksum : (∑ x ∈ I', ((I.card-k x)+k x)) = I'.card*I.card := by
      calc
        _ = ∑ _x ∈ I', I.card := sum_congr rfl (fun x _ => Nat.sub_add_cancel (k_le x))
        _ = _ := by simp
    rw [sum_add_distrib,kt,Nat.mul_comm] at ksum
    omega
  have ds := sum_add_sum_compl I (fun x => B.degree x)
  rw [B.sum_degrees_eq_twice_card_edges] at ds
  change K+(∑ x ∈ I', B.degree x)=2*e at ds
  have dT : (∑ x ∈ I', B.degree x) = 2*e-K := by omega
  have sqs := sum_add_sum_compl I (fun x => B.degree x ^ 2)
  change s₁+s₂ = _ at sqs
  have c₁ := sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun x => B.degree x)
  have c₂ := sq_sum_le_card_mul_sum_sq (s:=I') (f:=fun x => B.degree x)
  rw [dT] at c₂
  change K^2 ≤ I.card*s₁ at c₁
  change _ ≤ I'.card*s₂ at c₂
  have divide (z h s : ℕ) (p : z ≤ h*s) : z / max 1 h ≤ s := by
    calc
      _ ≤ (max 1 h*s)/(max 1 h) := Nat.div_le_div_right (p.trans (Nat.mul_le_mul_right s (le_max_right 1 h)))
      _ = s := Nat.mul_div_cancel_left s (by positivity)
  have b₁ := divide _ _ _ c₁
  have b₂ := divide _ _ _ c₂
  have emax := B.card_edgeFinset_le_card_choose_two
  rw [order,show (12:ℕ).choose 2 = 66 by decide] at emax
  have ee : e < 67 := by change B.edgeFinset.card < 67; omega
  have num := num_twelve ⟨e,ee⟩ ⟨I.card,by omega⟩ ⟨K,by omega⟩ many Ke
    (Tdef ▸ capacity) (Tdef ▸ em)
  dsimp only at num
  rw [← Tdef] at num
  change 12*e+13*(∑ x, min (k x) (I.card-k x)) < _
  omega

open scoped Classical in
private theorem ordered_edges {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] :
    (∑ x, ∑ y, if B.Adj x y then 1 else 0) = 2*B.edgeFinset.card := by
  classical
  rw [← B.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  simp [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]

open scoped Classical in
private theorem sum_innerLoss {V : Type*} [Fintype V] (B : SimpleGraph V) (tf : B.CliqueFree 3) :
    (∑ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)) + 2*(∑ x, B.degree x^2) = Fintype.card V*(2*B.edgeFinset.card) := by
  classical
  let leg (r x y : V) : ℕ := if B.Adj x y ∧ B.Adj r x then 1 else 0
  have point (r x y : V) :
      (if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then 1 else 0) + leg r x y + leg r y x =
      (if B.Adj x y then 1 else 0) := by
    have no : ¬(B.Adj x y ∧ B.Adj r x ∧ B.Adj r y) := fun ⟨xy,rx,ry⟩ =>
      tf {r,x,y} (is3Clique_triple_iff.mpr ⟨rx,ry,xy⟩)
    by_cases xy : B.Adj x y <;> by_cases rx : B.Adj r x <;> by_cases ry : B.Adj r y <;>
      simp_all [leg, adj_comm]
  have once (r : V) : (∑ x,∑ y, leg r x y) = ∑ x ∈ B.neighborFinset r, B.degree x := by
    rw [neighborFinset_eq_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases rx : B.Adj r x
    · simp [leg,rx,← B.card_neighborFinset_eq_degree,neighborFinset_eq_filter,Finset.sum_boole]
    · simp [leg,rx]
  have byRoot (r : V) : (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0) + 2*(∑ x ∈ B.neighborFinset r, B.degree x) = 2*B.edgeFinset.card := by
    have e := ordered_edges B
    have sums := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ =>
      sum_congr (s₁:=(univ : Finset V)) rfl (fun y _ => point r x y))
    simp only [sum_add_distrib] at sums
    have swap : (∑ x,∑ y,leg r y x) = ∑ x,∑ y,leg r x y := sum_comm
    rw [swap,once] at sums
    change _ + _ + _ = _ at sums
    omega
  have transposed : (∑ r,∑ x ∈ B.neighborFinset r, B.degree x) = ∑ x, B.degree x^2 := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,smul_eq_mul,sq]
    congr 1
    rw [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1
    ext y
    simp [adj_comm]
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun r _ => byRoot r)
  simp only [sum_add_distrib,← mul_sum,transposed,sum_const,card_univ,smul_eq_mul] at total
  rw [total]
  ring

open scoped Classical in
/-- A triangle-free graph on 25 vertices with an independent set of at least 13
vertices admits a bipartite spanning subgraph after at most 25 deletions. -/
theorem cut_of_large_independent (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (S : Finset (Fin 25)) (size : 13 ≤ S.card)
    (ind : ∀ a ∈ S, ∀ a' ∈ S, ¬ G.Adj a a') :
    ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
  classical
  obtain ⟨A,sub,order⟩ := exists_subset_card_eq size
  let U := Aᶜ
  let B : SimpleGraph U := G.induce (U : Set (Fin 25))
  let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 25) (u : Fin 25)
  have aorder : Fintype.card A = 13 := by rwa [Fintype.card_coe]
  have uorder : Fintype.card U = 12 := by simp [U,order]
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI (a : A) (x : U) (hx : x ∈ I a) (y : U) (hy : y ∈ I a) : ¬ B.Adj x y :=
    fun xy => tf {(a:Fin 25),(x:Fin 25),(y:Fin 25)}
      (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,xy⟩)
  have splitSum (w : Fin 25 → ℕ) :
      (∑ x, w x) = (∑ a : A,w a)+(∑ u : U,w u) := by
    rw [Finset.sum_coe_sort,Finset.sum_coe_sort]
    exact (sum_add_sum_compl A w).symm
  have extend (b : U → Bool)
      (bound : (∑ u : U,∑ z : U, if B.Adj u z ∧ b u = b z then 1 else 0) +
        2*(∑ a : A, min (((I a).filter (fun u => b u = true)).card)
          ((I a).card-((I a).filter (fun u => b u = true)).card)) < 52) :
      ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
    let k (a : A) := ((I a).filter (fun u => b u = true)).card
    let choice (a : A) := decide (k a ≤ (I a).card-k a)
    let col (x : Fin 25) := if ha : x ∈ A then choice ⟨x,ha⟩
      else b ⟨x,mem_compl.mpr ha⟩
    let f (x y : Fin 25) : ℕ := if G.Adj x y ∧ col x = col y then 1 else 0
    have ca (a : A) : col a = choice a := by simp [col,a.property]
    have cu (u : U) : col u = b u := by simp [col,mem_compl.mp u.property]
    have sym (x y : Fin 25) : f x y = f y x := by simp [f,adj_comm,eq_comm]
    have uu (u z : U) : f u z = (if B.Adj u z ∧ b u = b z then 1 else 0) := by
      simp [f,cu,B]
    have aa (a a' : A) : f a a' = 0 := by
      simp [f,ind a (sub a.property) a' (sub a'.property)]
    have red (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = true then 1 else 0) = k a := by
      rw [← card_filter]
      apply congrArg Finset.card
      ext u
      simp [I]
    have blue (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
        (I a).card-k a := by
      have q := Finset.card_filter_add_card_filter_not (fun u : U => b u = true) (s:=I a)
      have q' : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
          ((I a).filter (fun u => ¬b u = true)).card := by
        rw [← card_filter]
        apply congrArg Finset.card
        ext u
        simp [I]
      change k a + _ = _ at q
      omega
    have towards (a : A) : (∑ u : U, f a u) = min (k a) ((I a).card-k a) := by
      by_cases pick : k a ≤ (I a).card-k a
      · have colA : choice a = true := by simp [choice,pick]
        simpa [f,ca,cu,colA,eq_comm (a:=true),min_eq_left pick] using red a
      · have colA : choice a = false := by simp [choice,pick]
        simpa [f,ca,cu,colA,eq_comm (a:=false),min_eq_right (by omega : (I a).card-k a ≤ k a)]
          using blue a
    have atA (a : A) : (∑ x, f a x) = ∑ u : U, f a u := by
      rw [splitSum]; simp [aa]
    have atU (u : U) : (∑ x, f u x) = (∑ a : A, f a u) + ∑ z : U, f u z := by
      rw [splitSum]
      exact congrArg (fun t : ℕ => t + ∑ z : U, f u z) (sum_congr rfl (fun a _ => sym u a))
    refine ⟨col,?_⟩
    have ev := even_cost G col
    change 2 ∣ ∑ x,∑ y,f x y at ev
    change (∑ x,∑ y,f x y) ≤ 50
    suffices h : (∑ x,∑ y,f x y) < 52 by omega
    rw [splitSum (fun x => ∑ y, f x y)]
    simp_rw [atA,atU]
    rw [sum_add_distrib,show (∑ u : U,∑ a : A,f a u) = ∑ a : A,∑ u : U,f a u from sum_comm]
    simp_rw [towards,uu]
    change _ + 2*(∑ a : A,min (k a) ((I a).card-k a)) < 52 at bound
    omega
  by_cases many : 26 ≤ B.edgeFinset.card
  · let k (a : A) (r : U) := ((I a).filter (B.Adj r)).card
    let loss (a : A) (r : U) := min (k a r) ((I a).card-k a r)
    have single (a : A) : 12*B.edgeFinset.card+13*(∑ r,loss a r) < 312+(∑ x, B.degree x^2) :=
      twelve_independent_bound (V:=U) B uorder tfB many (I a) (indI a)
    have total := sum_le_sum (s:=(univ : Finset A)) (fun a _ =>
      show (12*B.edgeFinset.card + 13*(∑ r,loss a r))+1 ≤ _ from single a)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,aorder,smul_eq_mul] at total
    have core : (∑ r : U,(∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0))+2*(∑ x : U,B.degree x^2) =
        12*(2*B.edgeFinset.card) := by
      have q := sum_innerLoss (V:=U) B tfB
      rw [uorder] at q
      convert! q using 1
    have someRoot : ∃ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)+2*(∑ a,loss a r) < 52 := by
      by_contra! bad
      have no := sum_le_sum (s:=(univ : Finset U)) (fun r _ => bad r)
      simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,uorder,smul_eq_mul] at no
      rw [show (∑ r,∑ a, loss a r) = ∑ a,∑ r, loss a r from sum_comm] at no
      omega
    obtain ⟨r,hr⟩ := someRoot
    apply extend (fun u => decide (B.Adj r u))
    convert! hr using 1
    simp only [loss,k,decide_eq_decide,decide_eq_true_eq]
  · apply extend (fun _ => true)
    simp only [and_true,filter_true,Nat.sub_self,Nat.min_zero,sum_const_zero,mul_zero,add_zero]
    calc
      _ = 2*B.edgeFinset.card := ordered_edges (V:=U) B
      _ < 52 := by omega
end PentagonLargeIndependent

-- Cells

/- A triangle-free graph dominated by a pentagon has fifteen root, regular, and
exceptional cells. If the vertices with a unique root neighbor are independent, the
edge template below separates forced edges, variable edges, and impossible edges. -/
namespace PentagonIndependent
open SimpleGraph Finset
open scoped Classical

abbrev Vertex := Fin 25
abbrev Cell := Fin 15
abbrev Phase := Fin 5

def rootCell (i : Phase) : Cell := ⟨i.val, by omega⟩
def coreCell (i : Phase) : Cell := ⟨5+i.val, by omega⟩
def excCell (i : Phase) : Cell := ⟨10+i.val, by omega⟩
def anchor (a : Cell) : Phase := ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩

def cycleMask (i : Phase) : Finset Phase := univ.filter fun j => j=i+1 ∨ i=j+1

def cellMask (a : Cell) : Finset Phase :=
  if a.val<10 then cycleMask (anchor a) else {anchor a}

def fixedEdge (a b : Cell) : Bool := decide
  ((a.val<5 ∧ anchor a ∈ cellMask b) ∨ (b.val<5 ∧ anchor b ∈ cellMask a))

def variableEdge (a b : Cell) : Bool := decide
  (5≤a.val ∧ 5≤b.val ∧ (a.val<10 ∨ b.val<10) ∧ Disjoint (cellMask a) (cellMask b))

structure Cellulation (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  root : ∀ i x, g x = rootCell i ↔ x = v i
  neighbors : ∀ x i, G.Adj x (v i) ↔ i ∈ cellMask (g x)

private theorem mask_root : ∀ i, cellMask (rootCell i) = cycleMask i := by decide +kernel
private theorem mask_core : ∀ i, cellMask (coreCell i) = cycleMask i := by decide +kernel
private theorem mask_exc : ∀ i, cellMask (excCell i) = {i} := by decide +kernel
private theorem root_case : ∀ a : Cell, a.val<5 → a=rootCell (anchor a) := by decide +kernel
private theorem core_not_root : ∀ a b, coreCell a ≠ rootCell b := by decide +kernel
private theorem exc_not_root : ∀ a b, excCell a ≠ rootCell b := by decide +kernel
private theorem root_eq : ∀ a b, rootCell a=rootCell b ↔ a=b := by decide +kernel

/-- The five cycle vertices are distinct even though the hypotheses give only a closed walk. -/
theorem classify (G : SimpleGraph Vertex) (htri : G.CliqueFree 3)
    (v : Phase → Vertex) (hcycle : ∀ i, G.Adj (v i) (v (i+1)))
    (hdom : ∀ x, ∃ i, G.Adj x (v i)) : ∃ g, Cellulation G v g := by
  classical
  let T (x : Vertex) := univ.filter fun i : Phase => G.Adj x (v i)
  have mem (x i) : i ∈ T x ↔ G.Adj x (v i) := by simp [T]
  have separate x : ∀ i ∈ T x, i+1 ∉ T x := by
    intro i hi hj
    exact htri _ (is3Clique_triple_iff.mpr ⟨(mem x i).mp hi,(mem x _).mp hj,hcycle i⟩)
  have characterize : ∀ (i : Phase) (s : Finset Phase), (∀ j ∈ s, j+1 ∉ s) →
      i+1 ∈ s → i-1 ∈ s → s = cycleMask i := by decide +kernel
  have tv (i : Phase) : T (v i) = cycleMask i := by
    apply characterize i _ (separate _) ((mem _ _).mpr (hcycle i))
    apply (mem _ _).mpr
    simpa using (hcycle (i-1)).symm
  have uniqueMask : ∀ a b, cycleMask a=cycleMask b → a=b := by decide +kernel
  have vinj : Function.Injective v := by
    intro i j he
    apply uniqueMask i j
    rw [← tv, ← tv, he]
  have casesMask : ∀ s : Finset Phase, s.Nonempty → (∀ j ∈ s, j+1 ∉ s) →
      (∃ i, s={i}) ∨ ∃ i, s=cycleMask i := by decide +kernel
  have pick (x : Vertex) : ∃ a, (∀ i, a = rootCell i ↔ x = v i) ∧ T x=cellMask a := by
    by_cases h : ∃ i, x=v i
    · obtain ⟨i,rfl⟩ := h
      exact ⟨rootCell i,fun j => (root_eq i j).trans vinj.eq_iff.symm,(tv i).trans (mask_root i).symm⟩
    · obtain ⟨j,hj⟩ := hdom x
      rcases casesMask (T x) ⟨j,(mem x j).mpr hj⟩ (separate x) with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨excCell i,fun j => iff_of_false (exc_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_exc i).symm⟩
      · exact ⟨coreCell i,fun j => iff_of_false (core_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_core i).symm⟩
  choose g hg using pick
  exact ⟨g,fun i x => (hg x).1 i,fun x i => (mem x i).symm.trans (by rw [(hg x).2])⟩

theorem fixed_adj {G v g} (h : Cellulation G v g) {x y : Vertex}
    (hf : fixedEdge (g x) (g y) = true) : G.Adj x y := by
  rcases of_decide_eq_true hf with ⟨hx,hi⟩ | ⟨hy,hi⟩
  · have hx' := (h.root (anchor (g x)) x).1 (root_case _ hx)
    exact hx' ▸ ((h.neighbors y _).2 hi).symm
  · have hy' := (h.root (anchor (g y)) y).1 (root_case _ hy)
    exact hy' ▸ (h.neighbors x _).2 hi

theorem unique_exc {G v g} (h : Cellulation G v g) (x : Vertex)
    (hx : 10 ≤ (g x).val) : ∃! i, G.Adj x (v i) := by
  have hm : cellMask (g x) = {anchor (g x)} := if_neg (by omega)
  refine ⟨anchor (g x), (h.neighbors _ _).2 (by simp [hm]), ?_⟩
  intro j hj
  simpa [hm] using (h.neighbors _ _).1 hj

/-- Every graph edge belongs to one of the 20 forced or 20 variable cell pairs. -/
theorem edge_allowed {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    {x y : Vertex} (hxy : G.Adj x y) : fixedEdge (g x) (g y) = true ∨ variableEdge (g x) (g y) = true := by
  by_cases hx : (g x).val < 5
  · left; apply decide_eq_true
    left; refine ⟨hx,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hx) ▸ hxy.symm
  by_cases hy : (g y).val < 5
  · left; apply decide_eq_true
    right; refine ⟨hy,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hy) ▸ hxy
  right
  apply decide_eq_true
  refine ⟨by omega,by omega,?_,Finset.disjoint_left.mpr ?_⟩
  · by_contra! hn
    exact hind x (unique_exc h _ hn.1) y (unique_exc h _ hn.2) hxy
  · intro i hi hj
    exact htri _ (is3Clique_triple_iff.mpr ⟨hxy,(h.neighbors _ _).2 hi,(h.neighbors _ _).2 hj⟩)

def fiber (g : Vertex → Cell) (a : Cell) : Finset Vertex := univ.filter fun x => g x=a

def cellSize (g : Vertex → Cell) (a : Cell) := (fiber g a).card

noncomputable def cellEdges (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) : ℕ :=
  ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, if G.Adj x y then 1 else 0

@[simp] theorem mem_fiber {g : Vertex → Cell} {x : Vertex} {a : Cell} :
    x ∈ fiber g a ↔ g x=a := by simp [fiber]

theorem root_size {G v g} (h : Cellulation G v g) (i : Phase) : cellSize g (rootCell i)=1 := by
  have e : fiber g (rootCell i) = {v i} := by ext x; simp [h.root]
  simp [cellSize,e]

theorem fiber_sum (g : Vertex → Cell) (f : Vertex → ℕ) :
    (∑ a, ∑ x ∈ fiber g a, f x) = ∑ x, f x := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem total_size (g : Vertex → Cell) : ∑ a, cellSize g a = 25 := by
  simpa [cellSize] using fiber_sum g (fun _ => 1)

theorem root_fibers_disjoint {G v g} (h : Cellulation G v g) : Function.Injective v := by
  intro i j he
  apply (root_eq _ _).mp
  have hi := (h.root i (v i)).mpr rfl
  have hj := (h.root j (v i)).mpr he
  exact hi.symm.trans hj

theorem cell_edges_symm (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b = cellEdges G g b a := by
  unfold cellEdges
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  rw [G.adj_comm]

theorem cell_edges_le (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b ≤ cellSize g a * cellSize g b := by
  calc
    _ ≤ ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, 1 := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; split <;> omega
    _ = _ := by simp [cellSize]

theorem fixed_count {G v g} (h : Cellulation G v g) (a b : Cell) (hf : fixedEdge a b = true) :
    cellEdges G g a b = cellSize g a * cellSize g b := by
  calc
    _ = ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, 1 := by
      apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
      exact if_pos (fixed_adj h (by rwa [mem_fiber.mp hx,mem_fiber.mp hy]))
    _ = _ := by simp [cellSize]

theorem impossible_count {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    (a b : Cell) (hf : fixedEdge a b = false) (hv : variableEdge a b = false) :
    cellEdges G g a b = 0 := by
  apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
  apply if_neg; intro he
  have ha := edge_allowed h htri hind he
  simp [mem_fiber.mp hx,mem_fiber.mp hy,hf,hv] at ha

/-- Move any test on two cell labels outside both vertex sums. `P` need not be symmetric. -/
theorem count_where (G : SimpleGraph Vertex) (g : Vertex → Cell) (P : Cell → Cell → Prop) [DecidableRel P] :
    (∑ x, ∑ y, if G.Adj x y ∧ P (g x) (g y) then 1 else 0) =
      ∑ a, ∑ b, if P a b then cellEdges G g a b else 0 := by
  classical
  let F (x y : Vertex) : ℕ := if G.Adj x y ∧ P (g x) (g y) then 1 else 0
  change (∑ x, ∑ y, F x y) = _
  rw [← fiber_sum g (fun x => ∑ y, F x y)]
  apply sum_congr rfl; intro a _
  calc
    _ = ∑ x ∈ fiber g a, ∑ b, ∑ y ∈ fiber g b, F x y := by
      apply sum_congr rfl; intro x _; exact (fiber_sum g (F x)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro b _
      by_cases ok : P a b
      · rw [if_pos ok]
        apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]
      · rw [if_neg ok]
        apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]

/-- Twice the number of monochromatic edges for the cut induced by `paint`. -/
theorem cut_cost (G : SimpleGraph Vertex) (g : Vertex → Cell) (paint : Cell → Bool) :
    (∑ x, ∑ y, if G.Adj x y ∧ paint (g x)=paint (g y) then 1 else 0) =
      ∑ a, ∑ b, if paint a=paint b then cellEdges G g a b else 0 := by
  exact count_where G g (fun a b => paint a=paint b)

/-- The original vertex set behind a chosen set of cells. -/
def chosenVertices (g : Vertex → Cell) (keep : Cell → Bool) : Finset Vertex :=
  univ.filter fun x => keep (g x)

/-- Number of twice-counted graph edges induced by the chosen cells. -/
theorem induced_cost (G : SimpleGraph Vertex) (g : Vertex → Cell) (keep : Cell → Bool) :
    (∑ x ∈ chosenVertices g keep, ∑ y ∈ chosenVertices g keep, if G.Adj x y then 1 else 0) =
    ∑ a, ∑ b, if keep a = true ∧ keep b = true then cellEdges G g a b else 0 := by
  rw [← count_where G g (fun a b => keep a = true ∧ keep b = true)]
  simp only [chosenVertices,sum_filter]
  apply sum_congr rfl; intro x _
  by_cases hx : keep (g x) = true
  · simp only [hx,if_true,true_and]
    apply sum_congr rfl; intro y _
    by_cases hy : keep (g y) = true <;> simp [hy]
  · simp [hx]

/-- A proper coloring on the selected part of the template pulls back to one on `G`. -/
theorem chosen_proper {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    (paint keep : Cell → Bool)
    (hproper : ∀ a b, keep a = true → keep b = true →
      (fixedEdge a b = true ∨ variableEdge a b = true) → paint a ≠ paint b) :
    ∀ x ∈ chosenVertices g keep, ∀ y ∈ chosenVertices g keep, G.Adj x y → paint (g x) ≠ paint (g y) := by
  intro x hx y hy he
  exact hproper _ _ ((Finset.mem_filter.mp hx).2) ((Finset.mem_filter.mp hy).2) (edge_allowed h htri hind he)

/-- Unordered edges of the compressed graph, listed in certificate order: five core-core,
fifteen exceptional-core, five root-root, ten root-core, and five root-exceptional pairs. -/
def edgePair : Fin 40 → Cell × Cell := ![
  (5,6), (6,7), (7,8), (8,9), (9,5),
  (10,5), (10,7), (10,8), (11,6), (11,8),
  (11,9), (12,7), (12,9), (12,5), (13,8),
  (13,5), (13,6), (14,9), (14,6), (14,7),
  (0,1), (1,2), (2,3), (3,4), (4,0),
  (0,6), (0,9), (1,7), (1,5), (2,8),
  (2,6), (3,9), (3,7), (4,5), (4,8),
  (0,10), (1,11), (2,12), (3,13), (4,14)]

private def oriented (q : Fin 40 × Bool) : Cell × Cell :=
  if q.2 then edgePair q.1 else (edgePair q.1).swap

private def allEdges : Finset (Cell × Cell) := univ.image oriented

set_option maxHeartbeats 4000000 in
private theorem contains_edge : ∀ a b, (a,b) ∈ allEdges ↔ (fixedEdge a b=true ∨ variableEdge a b=true) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem orient_inj : Function.Injective oriented := by
  change ∀ a b, oriented a = oriented b → a=b
  decide +kernel

/-- Edges 0–19 are variable, and edges 20–39 are forced. -/
theorem edgePair_types : ∀ i : Fin 40, (fixedEdge (edgePair i).1 (edgePair i).2 = decide (20 ≤ i.val)) ∧
    (variableEdge (edgePair i).1 (edgePair i).2 = decide (i.val < 20)) := by decide +kernel

/-- Any symmetric cell statistic vanishing off the template can be evaluated by summing
its values once over the forty pairs and multiplying by two. -/
theorem sum_edges (F : Cell → Cell → ℕ) (hsym : ∀ a b, F a b = F b a)
    (hoff : ∀ a b, fixedEdge a b=false → variableEdge a b=false → F a b=0) :
    (∑ a, ∑ b, F a b) = 2 * ∑ e : Fin 40, F (edgePair e).1 (edgePair e).2 := by
  classical
  let ff (z : Cell × Cell) := F z.1 z.2
  have hzero : ∀ z ∈ (univ : Finset (Cell × Cell)), z ∉ allEdges → ff z=0 := by
    rintro ⟨a,b⟩ _ h
    have hn := mt (contains_edge a b).mpr h
    apply hoff <;> simp_all
  calc
    _ = ∑ z, ff z := (Fintype.sum_prod_type ff).symm
    _ = ∑ z ∈ allEdges, ff z := (Finset.sum_subset (subset_univ _) hzero).symm
    _ = ∑ z, ff (oriented z) := Finset.sum_image (fun _ _ _ _ he => orient_inj he)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply sum_congr rfl; intro e _
      rw [Fintype.sum_bool]
      change F (edgePair e).1 (edgePair e).2 + F (edgePair e).2 (edgePair e).1 = _
      rw [hsym (edgePair e).2 (edgePair e).1, two_mul]

noncomputable def edgeMass (G : SimpleGraph Vertex) (g : Vertex → Cell) (e : Fin 40) : ℕ :=
  cellEdges G g (edgePair e).1 (edgePair e).2

theorem weighted_edges {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    (P : Cell → Cell → Prop) [DecidableRel P] (hs : ∀ a b, P a b ↔ P b a) :
    (∑ a, ∑ b, if P a b then cellEdges G g a b else 0) =
      2 * ∑ e, if P (edgePair e).1 (edgePair e).2 then edgeMass G g e else 0 := by
  apply sum_edges
  · intro a b
    split_ifs with h1 h2 h2
    · exact cell_edges_symm G g a b
    · exact (h2 ((hs a b).1 h1)).elim
    · exact (h1 ((hs a b).2 h2)).elim
    · rfl
  · intro a b hf hv
    simp [impossible_count h htri hind a b hf hv]

theorem total_edges {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y) :
    (∑ x, ∑ y, if G.Adj x y then 1 else 0) = 2 * ∑ e, edgeMass G g e := by
  have h1 := count_where G g (fun _ _ => True)
  have h2 := weighted_edges h htri hind (fun _ _ => True) (fun _ _ => Iff.rfl)
  simpa using h1.trans h2

theorem forty_cut {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    (paint : Cell → Bool) :
    (∑ x, ∑ y, if G.Adj x y ∧ paint (g x)=paint (g y) then 1 else 0) =
      2 * ∑ e, if paint (edgePair e).1=paint (edgePair e).2 then edgeMass G g e else 0 := by
  rw [cut_cost]
  exact weighted_edges h htri hind (fun a b => paint a=paint b) (fun _ _ => eq_comm)

theorem forty_induced {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬ G.Adj x y)
    (keep : Cell → Bool) :
    (∑ x ∈ chosenVertices g keep, ∑ y ∈ chosenVertices g keep, if G.Adj x y then 1 else 0) =
      2 * ∑ e, if keep (edgePair e).1 = true ∧ keep (edgePair e).2 = true then edgeMass G g e else 0 := by
  rw [induced_cost]
  exact weighted_edges h htri hind (fun a b => keep a = true ∧ keep b = true) (fun _ _ => and_comm)

end PentagonIndependent

-- Box

namespace PentagonCover
structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr, Inhabited

def V.get (v : V) (i : Fin 5) : ℕ :=
  match i.val with | 0 => v.a | 1 => v.b | 2 => v.c | 3 => v.d | _ => v.e
def V.tab (f : Fin 5 → ℕ) : V := ⟨f 0,f 1,f 2,f 3,f 4⟩
@[simp] theorem V.get_tab (f : Fin 5 → ℕ) (i : Fin 5) : (V.tab f).get i=f i := by fin_cases i <;> rfl
@[simp] theorem V.tab_get (v : V) : V.tab v.get=v := by cases v; rfl

def V.total (v : V) := v.a+v.b+v.c+v.d+v.e
def V.dot (v t : V) := v.a*t.a+v.b*t.b+v.c*t.c+v.d*t.d+v.e*t.e
def V.code (v : V) := (((v.a*32+v.b)*32+v.c)*32+v.d)*32+v.e
def V.fill (n : ℕ) : V := ⟨n,n,n,n,n⟩
def V.pack (c t : V) := c.code*33554432 + t.code
def V.relabel (v : V) (k : ℕ) : V :=
  V.tab fun i => v.get ((Fin.ofNat 5 k) + if k<5 then i else -i)
def V.le (v w : V) := v.a≤w.a ∧ v.b≤w.b ∧ v.c≤w.c ∧ v.d≤w.d ∧ v.e≤w.e
instance (v w : V) : Decidable (v.le w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
theorem V.le_get {v w : V} : v.le w ↔ ∀ i, v.get i ≤ w.get i := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩ i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
  · intro h; exact ⟨h 0,h 1,h 2,h 3,h 4⟩

def V.update (v : V) (axis bound : ℕ) : V :=
  match axis with
  | 0 => {v with a:=bound} | 1 => {v with b:=bound} | 2 => {v with c:=bound}
  | 3 => {v with d:=bound} | _ => {v with e:=bound}

lemma split_le {lo hi t : V} (hl : lo.le t) (hh : t.le hi) (axis bound : ℕ) :
    t.le (hi.update axis bound) ∨ (lo.update axis (bound+1)).le t := by
  rcases hl with ⟨a,b,c,d,e⟩; rcases hh with ⟨f,g,h,i,j⟩
  match axis with
  | 0|1|2|3|_+4 => simp only [V.update,V.le]; omega

def lowOne (n total upper original : ℕ) := max original (n-(total-upper))
def highOne (n total lower original : ℕ) := min original (n-(total-lower))
def V.lower (lo hi : V) (n : ℕ) : V := V.tab fun i => lowOne n hi.total (hi.get i) (lo.get i)
def V.upper (lo hi : V) (n : ℕ) : V := V.tab fun i => highOne n lo.total (lo.get i) (hi.get i)

lemma tightens {lo hi t : V} (hl : lo.le t) (hh : t.le hi) :
    (lo.lower hi t.total).le t ∧ t.le (lo.upper hi t.total) := by
  rcases hl with ⟨a,b,c,d,e⟩;rcases hh with ⟨f,g,h,i,j⟩
  change (max lo.a (t.total-(hi.total-hi.a)) ≤ t.a ∧ max lo.b (t.total-(hi.total-hi.b)) ≤ t.b ∧ max lo.c (t.total-(hi.total-hi.c)) ≤ t.c ∧ max lo.d (t.total-(hi.total-hi.d)) ≤ t.d ∧ max lo.e (t.total-(hi.total-hi.e)) ≤ t.e) ∧ (t.a ≤ min hi.a (t.total-(lo.total-lo.a)) ∧ t.b ≤ min hi.b (t.total-(lo.total-lo.b)) ∧ t.c ≤ min hi.c (t.total-(lo.total-lo.c)) ∧ t.d ≤ min hi.d (t.total-(lo.total-lo.d)) ∧ t.e ≤ min hi.e (t.total-(lo.total-lo.e)))
  simp only [V.total,max_le_iff,le_min_iff]
  omega

lemma V.le_antisymm {v w : V} (h : v.le w) (h' : w.le v) : v=w := by
  cases v; cases w
  simp_all [V.le]; omega

def eqBit (m x y : ℕ) : ℕ := if m.testBit x = m.testBit y then 1 else 0

/-- The monochromatic capacity from regular and root cells. -/
def baseCost (c : V) (m : ℕ) : ℕ :=
  (V.tab fun (i : Fin 5) =>
    eqBit m i (i+1 : Fin 5) +
    eqBit m i (5+(i+1 : Fin 5).val) * c.get (i+1) +
    eqBit m i (5+(i+4 : Fin 5).val) * c.get (i+4) +
    eqBit m (5+i.val) (5+(i+1 : Fin 5).val) * c.get i * c.get (i+1)).total

/-- Each exceptional cell enters linearly, because all exceptional vertices are independent. -/
def slopes (c : V) (m : ℕ) : V :=
  V.tab fun (i : Fin 5) =>
    eqBit m i (10+i.val) +
    eqBit m (10+i.val) (5+i.val) * c.get i +
    eqBit m (10+i.val) (5+(i+2 : Fin 5).val) * c.get (i+2) +
    eqBit m (10+i.val) (5+(i+3 : Fin 5).val) * c.get (i+3)

def price (c t : V) (m : ℕ) := baseCost c m + (slopes c m).dot t
def certificateCap (m : ℕ) := if m=0 then 99 else 25

def posDiff (v : V) (s : ℕ) := V.tab fun i => v.get i-s
def negDiff (v : V) (s : ℕ) := V.tab fun i => s-v.get i

lemma dual_one (w s lo t hi : ℕ) (h : lo≤t) (g : t≤hi) :
    w*t+(s-w)*lo ≤ s*t+(w-s)*hi := by
  have eq : w*t+(s-w)*t = s*t+(w-s)*t := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans
    (eq.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _))

lemma dual_dot {lo t hi : V} (h : lo.le t) (g : t.le hi) (v : V) (s : ℕ) :
    v.dot t+(negDiff v s).dot lo ≤ s*t.total+(posDiff v s).dot hi := by
  rcases h with ⟨a,b,c,d,e⟩;rcases g with ⟨f,g,h,i,j⟩
  have a₁ := dual_one v.a s _ _ _ a f
  have b₁ := dual_one v.b s _ _ _ b g
  have c₁ := dual_one v.c s _ _ _ c h
  have d₁ := dual_one v.d s _ _ _ d i
  have e₁ := dual_one v.e s _ _ _ e j
  change v.dot t+((s-v.a)*lo.a+(s-v.b)*lo.b+(s-v.c)*lo.c+(s-v.d)*lo.d+(s-v.e)*lo.e)
    ≤ s*t.total+((v.a-s)*hi.a+(v.b-s)*hi.b+(v.c-s)*hi.c+(v.d-s)*hi.d+(v.e-s)*hi.e)
  dsimp [V.dot,V.total]
  simp only [Nat.mul_add]
  omega

def checksCut (c lo hi : V) (n mask s : ℕ) : Bool :=
  let v := slopes c mask
  decide (baseCost c mask + s*n + (posDiff v s).dot hi ≤
          certificateCap mask + (negDiff v s).dot lo)

lemma checksCut_sound {c lo hi t : V} (hl : lo.le t) (hh : t.le hi) {m s : ℕ}
    (h : checksCut c lo hi t.total m s=true) : price c t m ≤ certificateCap m := by
  have H := (of_decide_eq_true h)
  have g := dual_dot hl hh (slopes c m) s
  dsimp [price]; omega

end PentagonCover

-- Rectangle

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

noncomputable def neighborsIn (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : ℕ := ∑ u ∈ fiber g a, if G.Adj x u then 1 else 0

theorem neighborsIn_le (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : neighborsIn G g x a ≤ cellSize g a := by
  change _ ≤ (fiber g a).card
  calc _ ≤ ∑ u ∈ fiber g a, 1 := by
         apply sum_le_sum; intro u _; split <;> omega
       _ = _ := by simp

/-- The neighbors of a vertex in two cells form a rectangle of forced missing edges. -/
theorem missing_rectangle (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (x : Vertex) (a b : Cell) :
    cellEdges G g a b + neighborsIn G g x a * neighborsIn G g x b ≤
      cellSize g a * cellSize g b := by
  classical
  let wa (u v : Vertex) : ℕ := if G.Adj u v then 1 else 0
  have each (u v : Vertex) : wa u v + wa x u * wa x v ≤ 1 := by
    by_cases hu : G.Adj x u <;> by_cases hv : G.Adj x v
    · have huv : ¬G.Adj u v := fun h => tri _ (is3Clique_triple_iff.mpr ⟨hu,hv,h⟩)
      simp [wa,hu,hv,huv]
    all_goals by_cases huv : G.Adj u v <;> simp [wa,hu,hv,huv]
  have bounds := sum_le_sum (s:=fiber g a) (fun u _ =>
    sum_le_sum (s:=fiber g b) (fun v _ => each u v))
  simp only [sum_add_distrib,← Finset.mul_sum] at bounds
  rw [← Finset.sum_mul] at bounds
  simpa [wa,cellEdges,neighborsIn,cellSize] using bounds

end PentagonIndependent

-- Hall

/- A degree threshold forces all neighbors across an edge to satisfy a complementary
threshold in a third cell. The resulting edge count is an integral graph inequality. -/
namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

/-- Adjacent vertices have disjoint neighborhoods in any chosen cell. -/
theorem adjacent_neighbors_bound (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) {x y : Vertex} (he : G.Adj x y) (C : Cell) :
    neighborsIn G g x C + neighborsIn G g y C ≤ cellSize g C := by
  unfold neighborsIn
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ z ∈ fiber g C, 1 := by
      apply sum_le_sum; intro z _
      by_cases hx : G.Adj x z
      · have hy : ¬G.Adj y z := fun h => tri _ (is3Clique_triple_iff.mpr ⟨he,hx,h⟩)
        simp [hx,hy]
      · simp [hx]; split <;> omega
    _ = _ := by simp [cellSize]

/-- All edges from high-`C`-degree vertices in `A` to `B` end at low-`C`-degree
vertices in `B`. The bound holds for any threshold and any three cells. -/
theorem hall_threshold (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (A B C : Cell) (T : ℕ) :
    (∑ x ∈ (fiber g A).filter (fun x => T ≤ neighborsIn G g x C), neighborsIn G g x B) ≤
    ∑ y ∈ (fiber g B).filter (fun y => neighborsIn G g y C ≤ cellSize g C - T), neighborsIn G g y A := by
  classical
  let high := (fiber g A).filter (fun x => T ≤ neighborsIn G g x C)
  let low := (fiber g B).filter (fun y => neighborsIn G g y C ≤ cellSize g C - T)
  let w (x y : Vertex) : ℕ := if G.Adj x y then 1 else 0
  have restrict (x : Vertex) (hx : x ∈ high) : neighborsIn G g x B = ∑ y ∈ low, w y x := by
    have hx' := (mem_filter.mp hx).2
    unfold neighborsIn
    simp only [low, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases he : G.Adj x y
    · have sumBound := adjacent_neighbors_bound G tri g he C
      have hy : neighborsIn G g y C ≤ cellSize g C - T := by omega
      simp [w,he,he.symm,hy]
    · have hback : ¬G.Adj y x := fun h => he h.symm
      simp [w,he,hback]
  change (∑ x ∈ high, _) ≤ ∑ y ∈ low, _
  calc
    _ = ∑ x ∈ high, ∑ y ∈ low, w y x := sum_congr rfl (fun x hx => restrict x hx)
    _ = ∑ y ∈ low, ∑ x ∈ high, w y x := sum_comm
    _ ≤ _ := by
      apply sum_le_sum; intro y _
      exact sum_le_sum_of_subset (filter_subset _ _)

/-- Summing rooted degree inequalities over a cell only needs the incident
neighbor counts and the given vertex weights `d`. -/
theorem rooted_cell_sum (G : SimpleGraph Vertex) (g : Vertex → Cell) (A : Cell) (d : Vertex → ℕ) :
    (∑ x ∈ fiber g A, ∑ y, (if G.Adj x y then 1 else 0)*d y) =
    ∑ y, d y * neighborsIn G g y A := by
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp only [neighborsIn, Finset.mul_sum]
  apply sum_congr rfl; intro x _
  rw [G.adj_comm, Nat.mul_comm]

/-- Cellwise form of the parent bound `2*rootWeight + 51 ≤ S`. -/
theorem rooted_cell_bound (G : SimpleGraph Vertex) (g : Vertex → Cell) (A : Cell) (d : Vertex → ℕ)
    (S : ℕ) (bound : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*d y)+51 ≤ S) :
    2*(∑ y, d y * neighborsIn G g y A)+51*cellSize g A ≤ S*cellSize g A := by
  have agg := sum_le_sum (s := fiber g A) (fun x _ => bound x)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const,smul_eq_mul] at agg
  rw [rooted_cell_sum] at agg
  simpa [cellSize,mul_comm 51,mul_comm S] using agg

end PentagonIndependent

-- Flexible

/- Optimizing a cut one vertex at a time over an independent set. All edge
counts in the statement are directed, hence twice the usual cut cost. -/
namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

noncomputable def monoAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x = b y then 1 else 0

noncomputable def crossAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x ≠ b y then 1 else 0

noncomputable def monoDegree (G : SimpleGraph Vertex) (b : Vertex → Bool) (x : Vertex) : ℕ :=
  ∑ y, monoAt G b x y

noncomputable def vertexDegree (G : SimpleGraph Vertex) (x : Vertex) : ℕ :=
  ∑ y, if G.Adj x y then 1 else 0

private theorem sum_incident (S : Finset Vertex) (f : Vertex → Vertex → ℕ) :
    (∑ x, ∑ y, if x∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  calc
    _ = ∑ x, (if x∈S then ∑ y, f x y else 0) := by
      apply sum_congr rfl; intro x _
      by_cases h : x∈S <;> simp [h]
    _ = _ := by classical simp

private theorem sum_incident_rev (S : Finset Vertex) (f : Vertex → Vertex → ℕ)
    (hs : ∀ x y, f x y=f y x) :
    (∑ x, ∑ y, if y∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  rw [sum_comm]
  conv_lhs => enter [2,y,2,x]; rw [hs x y]
  exact sum_incident S f

/-- Flipping precisely the profitable vertices of an independent set improves
the cut by the sum of their individual improvements. -/
theorem flexible_cut (G : SimpleGraph Vertex) (b : Vertex → Bool) (I : Finset Vertex)
    (indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    ∃ b' : Vertex → Bool,
      (∑ x, ∑ y, monoAt G b' x y) +
        2*(∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
      ∑ x, ∑ y, monoAt G b x y := by
  classical
  let S := I.filter fun x => vertexDegree G x < 2*monoDegree G b x
  let b' (x : Vertex) : Bool := if x ∈ S then !(b x) else b x
  refine ⟨b',?_⟩
  have localId (x y : Vertex) :
      monoAt G b' x y + (if x ∈ S then monoAt G b x y else 0) +
          (if y ∈ S then monoAt G b x y else 0) =
        monoAt G b x y + (if x ∈ S then crossAt G b x y else 0) +
          (if y ∈ S then crossAt G b x y else 0) := by
    by_cases ex : x∈S <;> by_cases ey : y∈S
    · have h := indep x (mem_filter.mp ex).1 y (mem_filter.mp ey).1
      simp [monoAt,crossAt,h]
    all_goals
      by_cases h : G.Adj x y <;> cases hx : b x <;> cases hy : b y <;>
        simp [monoAt,crossAt,b',ex,ey,h,hx,hy]
  have symMono (x y : Vertex) : monoAt G b x y=monoAt G b y x := by
    simp [monoAt,G.adj_comm y x,@eq_comm _ (b y) (b x)]
  have symCross (x y : Vertex) : crossAt G b x y=crossAt G b y x := by
    simp [crossAt,G.adj_comm y x,@ne_comm _ (b y) (b x)]
  have agg := congrArg (fun f : Vertex → Vertex → ℕ => ∑ x, ∑ y, f x y)
    (funext fun x => funext fun y => localId x y)
  simp only [sum_add_distrib, sum_incident, sum_incident_rev _ _ symMono,
    sum_incident_rev _ _ symCross] at agg
  have deg (x : Vertex) : monoDegree G b x + (∑ y, crossAt G b x y) = vertexDegree G x := by
    unfold monoDegree vertexDegree
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _
    by_cases e : G.Adj x y <;> by_cases c : b x=b y <;> simp [monoAt,crossAt,e,c]
  have gain : (∑ x ∈ S, monoDegree G b x) =
        (∑ x ∈ S, ∑ y, crossAt G b x y) + ∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x) := by
    have restr : (∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
        ∑ x ∈ S, (2*monoDegree G b x - vertexDegree G x) := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hxs
      have hn : ¬vertexDegree G x < 2*monoDegree G b x := fun h => hxs (mem_filter.mpr ⟨hx,h⟩)
      omega
    rw [restr, ← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    have pos := (mem_filter.mp hx).2
    have hd := deg x
    omega
  change (∑ x, ∑ y, monoAt G b' x y) + (∑ x ∈ S, monoDegree G b x) +
      (∑ x ∈ S, monoDegree G b x) = _ at agg
  omega

/-- The cellwise degree vector recovers the monochromatic degree of a vertex
for any cut which is constant on cells. -/
theorem monoDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (b : Cell → Bool) (x : Vertex) :
    monoDegree G (fun y => b (g y)) x =
      ∑ a, if b (g x) = b a then neighborsIn G g x a else 0 := by
  rw [monoDegree, ← fiber_sum g]
  apply sum_congr rfl; intro a _
  by_cases he : b (g x)=b a
  · rw [if_pos he]
    apply sum_congr rfl; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]
  · rw [if_neg he]
    apply sum_eq_zero; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]

theorem vertexDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell) (x : Vertex) :
    vertexDegree G x = ∑ a, neighborsIn G g x a := (fiber_sum g _).symm

/-- Any independent set of template cells lifts to an independent set of vertices. -/
theorem chosen_independent {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y)
    (keep : Cell → Bool) (hkeep : ∀ a b, keep a=true → keep b=true →
      fixedEdge a b=false ∧ variableEdge a b=false) :
    ∀ x ∈ chosenVertices g keep, ∀ y ∈ chosenVertices g keep, ¬G.Adj x y := by
  intro x hx y hy he
  obtain ⟨hf,hv⟩ := hkeep _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rcases edge_allowed h htri hind he with hf'|hv' <;> simp_all

/-- The numerical flexible-cut row, with unordered edge masses in certificate order.
It holds whenever the target graph has no cut meeting its bound. -/
theorem forty_flexible_lower {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y)
    (nocut : ∀ c : Vertex → Bool, 50 < ∑ x, ∑ y, monoAt G c x y)
    (b keep : Cell → Bool) (hkeep : ∀ a z, keep a=true → keep z=true →
      fixedEdge a z=false ∧ variableEdge a z=false) :
    26 + (∑ x ∈ chosenVertices g keep,
      (2*(∑ a, if b (g x)=b a then neighborsIn G g x a else 0) - ∑ a, neighborsIn G g x a)) ≤
      ∑ e, if b (edgePair e).1=b (edgePair e).2 then edgeMass G g e else 0 := by
  obtain ⟨b',he⟩ := flexible_cut G (fun x => b (g x)) _
    (chosen_independent h htri hind keep hkeep)
  have hn := nocut b'
  have ho := forty_cut h htri hind b
  change (∑ x, ∑ y, monoAt G (fun x => b (g x)) x y) = _ at ho
  simp_rw [monoDegree_cells G g b, vertexDegree_cells G g] at he
  omega

end PentagonIndependent

-- Types

/- Degree coordinates of a vertex and evaluation of classwise lower bounds,
without allocating histograms. -/
namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

theorem neighborsIn_fixed {G v g} (h : Cellulation G v g) (x : Vertex) (a : Cell)
    (hf : fixedEdge (g x) a=true) : neighborsIn G g x a = cellSize g a := by
  unfold neighborsIn
  calc
    _ = ∑ y ∈ fiber g a, 1 := by
      apply sum_congr rfl; intro y hy
      exact if_pos (fixed_adj h (by rwa [mem_fiber.mp hy]))
    _ = _ := by simp [cellSize]

theorem neighborsIn_impossible {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y)
    (x : Vertex) (a : Cell) (hf : fixedEdge (g x) a=false) (hv : variableEdge (g x) a=false) :
    neighborsIn G g x a = 0 := by
  apply sum_eq_zero; intro y hy
  apply if_neg; intro he
  have allowed := edge_allowed h htri hind he
  rw [mem_fiber.mp hy, hf, hv] at allowed
  exact allowed.elim Bool.false_ne_true Bool.false_ne_true

/-- The endpoint coordinate of a template edge adds up to the same
unordered edge mass from either endpoint. -/
theorem sum_neighbors_edge (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (e : Fin 40) (a b : Cell)
    (ends : (a,b) = edgePair e ∨ (b,a) = edgePair e) :
    (∑ x ∈ fiber g a, neighborsIn G g x b) = edgeMass G g e := by
  change cellEdges G g a b = cellEdges G g (edgePair e).1 (edgePair e).2
  rcases ends with he|he
  · rw [←he]
  · rw [←he]
    exact cell_edges_symm G g _ _

/-- A lower bound on every realized type in a cell can be aggregated with
integer coefficients and arbitrary signs. -/
theorem sum_type_lower (G : SimpleGraph Vertex) (g : Vertex → Cell) (lo : Cell → ℤ)
    (r : Cell → (Cell → ℕ) → ℤ)
    (bound : ∀ x, lo (g x) ≤ r (g x) (neighborsIn G g x)) :
    (∑ a, (cellSize g a : ℤ)*lo a) ≤ ∑ x, r (g x) (neighborsIn G g x) := by
  have rearr : (∑ a, ∑ x ∈ fiber g a, r (g x) (neighborsIn G g x)) =
      ∑ x, r (g x) (neighborsIn G g x) := by
    simp only [fiber, sum_filter]
    rw [sum_comm]
    simp
  rw [←rearr]
  apply sum_le_sum; intro a _
  calc
    _ = ∑ _x ∈ fiber g a, lo a := by simp [cellSize]
    _ ≤ _ := by
      apply sum_le_sum; intro x hx
      simpa only [mem_fiber.mp hx] using bound x

/-- The odd per-vertex cutoff rounds to 26 before summing over the cell. -/
theorem rooted_cell_bound_rounded (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (a : Cell) (d : Vertex → ℕ) (m : ℕ)
    (bound : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*d y)+51 ≤ 2*m) :
    (∑ y, d y * neighborsIn G g y a) + 26*cellSize g a ≤ m*cellSize g a := by
  have each x : (∑ y, (if G.Adj x y then 1 else 0)*d y)+26 ≤ m := by
    have hx := bound x
    omega
  have agg := sum_le_sum (s := fiber g a) (fun x _ => each x)
  simp only [sum_add_distrib, sum_const,smul_eq_mul] at agg
  rw [rooted_cell_sum] at agg
  simpa [cellSize,mul_comm 26,mul_comm m] using agg

end PentagonIndependent

-- Rows

namespace PentagonIndependent
open Finset

abbrev EIx := Fin 40
abbrev Neighborhood := Cell → ℕ

def maskColor (bits : ℕ) (j : Cell) : Bool := bits.testBit j.val

def edgeCap (s : Cell → ℕ) (e : EIx) := s (edgePair e).1 * s (edgePair e).2

def tri0 (i : Phase) : EIx := ⟨(i+2).val,by omega⟩
def tri1 (i : Phase) : EIx := ⟨5+3*i.val+1,by omega⟩
def tri2 (i : Phase) : EIx := ⟨5+3*i.val+2,by omega⟩

def sourceCell (rev : Bool) (e : EIx) : Cell := if rev then (edgePair e).2 else (edgePair e).1
def targetCell (rev : Bool) (e : EIx) : Cell := if rev then (edgePair e).1 else (edgePair e).2

def sided (neg : Bool) (x : ℤ) := if neg then -x else x

inductive ProofRow
  | low
  | high
  | cut (color : ℕ)
  | bip (keep color : ℕ)
  | tri (i : Phase)
  | rooted (a : Cell)
  | flex (color keep : ℕ)
  | hall (a b c : Cell) (t : ℕ)
  | link (e : EIx) (rev neg : Bool)
  deriving Repr, DecidableEq

def ProofRow.OK : ProofRow → Prop
  | .bip keep color => ∀ e : EIx, maskColor keep (edgePair e).1 = true →
      maskColor keep (edgePair e).2 = true → maskColor color (edgePair e).1 ≠ maskColor color (edgePair e).2
  | .flex _ keep => ∀ e : EIx, ¬(maskColor keep (edgePair e).1 = true ∧ maskColor keep (edgePair e).2 = true)
  | _ => True

instance (r : ProofRow) : Decidable r.OK := by cases r <;> unfold ProofRow.OK <;> infer_instance

def ProofRow.ec (r : ProofRow) (s : Cell → ℕ) (e : EIx) : ℤ := match r with
  | .low => -1
  | .high => 1
  | .cut p | .flex p _ => if maskColor p (edgePair e).1 = maskColor p (edgePair e).2 then -1 else 0
  | .bip k _ => if maskColor k (edgePair e).1 ∧ maskColor k (edgePair e).2 then 0 else -1
  | .tri i => (if e=tri0 i then (s (excCell i) : ℤ) else 0) +
      (if e=tri1 i then (s (coreCell (i+3)) : ℤ) else 0) +
      (if e=tri2 i then (s (coreCell (i+2)) : ℤ) else 0)
  | .rooted a => -(s a : ℤ)
  | .hall _ _ _ _ => 0
  | .link j _ neg => if e=j then sided neg (-1) else 0

def ProofRow.vc (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : ℤ := match r with
  | .rooted a => ((∑ d, n d)*n a : ℕ)
  | .flex p k => if maskColor k c then
      ((2*(∑ d, if maskColor p c = maskColor p d then n d else 0) - ∑ d, n d : ℕ) : ℤ) else 0
  | .hall a b d t => (if c=a ∧ t ≤ n d then (n b : ℤ) else 0) -
      (if c=b ∧ n d ≤ s d - t then (n a : ℤ) else 0)
  | .link e rev neg => if c=sourceCell rev e then sided neg (n (targetCell rev e) : ℤ) else 0
  | _ => 0

def ProofRow.rhs (r : ProofRow) (s : Cell → ℕ) : ℤ := match r with
  | .low => -100
  | .high => 121
  | .cut _ | .flex _ _ => -26
  | .bip _ _ => -51
  | .tri i => (2*s (excCell i)*s (coreCell (i+2))*s (coreCell (i+3)) : ℕ)
  | .rooted a => -26*(s a : ℤ)
  | .hall _ _ _ _ | .link _ _ _ => 0

end PentagonIndependent

-- RowGraph

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

noncomputable def rowValid (G : SimpleGraph Vertex) (g : Vertex → Cell) (r : ProofRow) : Prop :=
  (∑ e, r.ec (cellSize g) e * (edgeMass G g e : ℤ)) +
    (∑ x, r.vc (cellSize g) (g x) (neighborsIn G g x)) ≤ r.rhs (cellSize g)

structure RowAssumptions (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  cells : Cellulation G v g
  tri : G.CliqueFree 3
  hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y
  low : 200 ≤ ∑ x, vertexDegree G x
  high : (∑ x, vertexDegree G x) ≤ 242
  rooted : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*vertexDegree G y)+51 ≤ ∑ y, vertexDegree G y
  bip : ∀ W : Finset Vertex, ∀ b : Vertex → Bool,
    (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
    (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0)+102 ≤ ∑ y, vertexDegree G y
  nocut : ∀ b : Vertex → Bool, 50 < ∑ x, ∑ y, monoAt G b x y

end PentagonIndependent

-- Triangle

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

/-- Summing the independent-neighbor rectangle over one cell gives a linear
constraint on the three actual edge counts of a possible cell triangle. -/
theorem triangle_capacity (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (A B C : Cell) :
    cellSize g A * cellEdges G g B C + cellSize g C * cellEdges G g A B +
      cellSize g B * cellEdges G g A C ≤ 2 * cellSize g A * cellSize g B * cellSize g C := by
  have point (x : Vertex) : cellEdges G g B C + cellSize g C * neighborsIn G g x B +
      cellSize g B * neighborsIn G g x C ≤ 2 * cellSize g B * cellSize g C := by
    have hb := neighborsIn_le G g x B
    have hc := neighborsIn_le G g x C
    have rect := missing_rectangle G tri g x B C
    zify at hb hc rect ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have allBounds := sum_le_sum (s:=fiber g A) (fun x _ => point x)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at allBounds
  change _ + _ * cellEdges G g A B + _ * cellEdges G g A C ≤ _ at allBounds
  simpa only [cellSize, mul_assoc, mul_left_comm, mul_comm] using allBounds

end PentagonIndependent

-- RowMain

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

private theorem template_pair : ∀ a b : Cell, (fixedEdge a b=true ∨ variableEdge a b=true) →
    ∃ e, (a,b)=edgePair e ∨ (b,a)=edgePair e := by decide +kernel

private theorem extend_pairs (P : Cell → Cell → Prop) (sym : ∀ a b, P a b → P b a)
    (tests : ∀ e, P (edgePair e).1 (edgePair e).2) (a b : Cell)
    (allowed : fixedEdge a b=true ∨ variableEdge a b=true) : P a b := by
  obtain ⟨e,he|he⟩ := template_pair a b allowed
  · simpa only [←he] using tests e
  · apply sym
    simpa only [←he] using tests e

private theorem degree_total {G v g} (H : RowAssumptions G v g) :
    (∑ x, vertexDegree G x) = 2*∑ e, edgeMass G g e := total_edges H.cells H.tri H.hind

private theorem neg_mask_sum (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (p : EIx → Prop) [DecidablePred p] :
    (∑ e, (if p e then (-1 : ℤ) else 0) * edgeMass G g e) =
      -((∑ e, if p e then edgeMass G g e else 0 : ℕ) : ℤ) := by
  push_cast
  rw [←sum_neg_distrib]
  apply sum_congr rfl; intro e _
  by_cases h : p e <;> simp [h]

theorem row_low {G v g} (H : RowAssumptions G v g) : rowValid G g .low := by
  have eq := degree_total H
  have lb := H.low
  have hb : 100 ≤ ∑ e, edgeMass G g e := by omega
  change (∑ e, (-1 : ℤ)*edgeMass G g e) + (∑ _ : Vertex, (0:ℤ)) ≤ -100
  simp only [neg_one_mul,sum_neg_distrib,sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast hb

theorem row_high {G v g} (H : RowAssumptions G v g) : rowValid G g .high := by
  have eq := degree_total H
  have ub := H.high
  have hb : (∑ e, edgeMass G g e) ≤ 121 := by omega
  change (∑ e, (1 : ℤ)*edgeMass G g e) + (∑ _ : Vertex, (0:ℤ)) ≤ 121
  simp only [one_mul,sum_const_zero,add_zero]
  exact_mod_cast hb

theorem row_cut {G v g} (H : RowAssumptions G v g) (t : ℕ) : rowValid G g (.cut t) := by
  let c := maskColor t
  have hc := forty_cut H.cells H.tri H.hind c
  have hd := H.nocut (fun x => c (g x))
  change 50 < ∑ x, ∑ y, if G.Adj x y ∧ c (g x)=c (g y) then 1 else 0 at hd
  have lb : 26 ≤ ∑ e, if c (edgePair e).1 = c (edgePair e).2 then edgeMass G g e else 0 := by omega
  change (∑ e, (if c (edgePair e).1 = c (edgePair e).2 then (-1:ℤ) else 0)*_) +
      (∑ _ : Vertex, (0:ℤ)) ≤ -26
  rw [neg_mask_sum]
  simp only [sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast lb

theorem row_flex {G v g} (H : RowAssumptions G v g) (p k : ℕ)
    (ok : (ProofRow.flex p k).OK) : rowValid G g (.flex p k) := by
  let c := maskColor p
  let keep := maskColor k
  let gain (x : Vertex) := 2*(∑ a, if c (g x)=c a then neighborsIn G g x a else 0) -
      ∑ a, neighborsIn G g x a
  have tests : ∀ a b, (fixedEdge a b=true ∨ variableEdge a b=true) →
      ¬(keep a=true ∧ keep b=true) :=
    extend_pairs _ (fun a b ht h => ht h.symm) ok
  have indep (a b : Cell) (ha : keep a=true) (hb : keep b=true) :
      fixedEdge a b=false ∧ variableEdge a b=false := by
    have hh : ¬(fixedEdge a b=true ∨ variableEdge a b=true) := fun he => tests a b he ⟨ha,hb⟩
    simp_all
  have hf := forty_flexible_lower H.cells H.tri H.hind H.nocut c keep indep
  change 26 + (∑ x ∈ chosenVertices g keep, gain x) ≤ _ at hf
  have castGain : (∑ x, if keep (g x)=true then (gain x : ℤ) else 0) =
      ((∑ x ∈ chosenVertices g keep, gain x : ℕ) : ℤ) := by
    simp only [chosenVertices, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  change (∑ e, (if c (edgePair e).1=c (edgePair e).2 then (-1:ℤ) else 0)*_) +
    (∑ x, if keep (g x)=true then (gain x : ℤ) else 0) ≤ -26
  rw [neg_mask_sum,castGain]
  let M := ∑ e, if c (edgePair e).1=c (edgePair e).2 then edgeMass G g e else 0
  let A := ∑ x ∈ chosenVertices g keep, gain x
  change 26+A ≤ M at hf
  change -(M:ℤ)+(A:ℤ) ≤ -26
  have castH : 26 + (A:ℤ) ≤ M := by exact_mod_cast hf
  linarith

theorem row_bip {G v g} (H : RowAssumptions G v g) (k p : ℕ)
    (ok : (ProofRow.bip k p).OK) : rowValid G g (.bip k p) := by
  let c := maskColor p
  let K := maskColor k
  let P (e : EIx) := K (edgePair e).1=true ∧ K (edgePair e).2=true
  have proper (a b : Cell) (ha : K a=true) (hb : K b=true)
      (allow : fixedEdge a b=true ∨ variableEdge a b=true) : c a ≠ c b :=
    extend_pairs (fun a b => K a=true → K b=true → c a ≠ c b)
      (fun _ _ hi u v => (hi v u).symm) ok a b allow ha hb
  have raw := H.bip (chosenVertices g K) (fun x => c (g x))
    (chosen_proper H.cells H.tri H.hind c K proper)
  rw [forty_induced H.cells H.tri H.hind K,degree_total H] at raw
  change 2*(∑ e, if P e then edgeMass G g e else 0) + 102 ≤ _ at raw
  have total : (∑ e, if P e then edgeMass G g e else 0) +
      (∑ e, if ¬P e then edgeMass G g e else 0) = ∑ e, edgeMass G g e := by
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro e _
    by_cases he : P e <;> simp [he]
  have lb : 51 ≤ ∑ e, if ¬P e then edgeMass G g e else 0 := by omega
  change (∑ e, (if P e then (0:ℤ) else -1)*_) + (∑ _ : Vertex, (0:ℤ)) ≤ -51
  have flip (e : EIx) : (if P e then (0:ℤ) else -1) = (if ¬P e then -1 else 0) := by
    by_cases he : P e <;> simp [he]
  simp_rw [flip]
  rw [neg_mask_sum]
  simp only [sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast lb

theorem row_rooted {G v g} (H : RowAssumptions G v g) (a : Cell) : rowValid G g (.rooted a) := by
  let m := ∑ e, edgeMass G g e
  have bound := rooted_cell_bound_rounded G g a (vertexDegree G) m (fun x => by
    have h := H.rooted x
    rwa [degree_total H] at h)
  simp_rw [vertexDegree_cells G g] at bound
  change (∑ e, -(cellSize g a : ℤ)*(edgeMass G g e : ℤ)) +
    (∑ x, (((∑ d, neighborsIn G g x d)*neighborsIn G g x a : ℕ) : ℤ)) ≤ -26*(cellSize g a : ℤ)
  rw [←Finset.mul_sum,←Nat.cast_sum,←Nat.cast_sum]
  have hc : ((∑ x, (∑ d, neighborsIn G g x d)*neighborsIn G g x a : ℕ) : ℤ) +
      26*(cellSize g a : ℤ) ≤ (m : ℤ)*(cellSize g a : ℤ) := by exact_mod_cast bound
  change -(cellSize g a : ℤ)*(m : ℤ) + _ ≤ _
  linarith

end PentagonIndependent

-- RowExtra

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

private theorem filtered_fiber (g : Vertex → Cell) (a : Cell) (P : Vertex → Prop) [DecidablePred P]
    (f : Vertex → ℕ) :
    (∑ x ∈ (fiber g a).filter P, f x) = ∑ x, if g x=a ∧ P x then f x else 0 := by
  simp only [fiber,filter_filter,sum_filter]

theorem row_hall {G v g} (H : RowAssumptions G v g) (a b c : Cell) (t : ℕ) :
    rowValid G g (.hall a b c t) := by
  have h := hall_threshold G H.tri g a b c t
  simp only [filtered_fiber] at h
  have hi : (∑ x, if g x=a ∧ t ≤ neighborsIn G g x c then (neighborsIn G g x b : ℤ) else 0) ≤
    ∑ x, if g x=b ∧ neighborsIn G g x c ≤ cellSize g c - t then (neighborsIn G g x a : ℤ) else 0 := by
    exact_mod_cast h
  simpa only [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,zero_mul,sum_const_zero,zero_add,
    sum_sub_distrib] using sub_nonpos.mpr hi

theorem row_link {G v g} (_H : RowAssumptions G v g) (e : EIx) (rev neg : Bool) :
    rowValid G g (.link e rev neg) := by
  have h := sum_neighbors_edge G g e (sourceCell rev e) (targetCell rev e)
    (by cases rev <;> simp [sourceCell,targetCell])
  simp only [fiber,sum_filter] at h
  have hi : (∑ x, if g x = sourceCell rev e then (neighborsIn G g x (targetCell rev e) : ℤ) else 0) =
      (edgeMass G g e : ℤ) := by exact_mod_cast h
  have negsum : (∑ x, if g x = sourceCell rev e then -(neighborsIn G g x (targetCell rev e) : ℤ) else 0)
      = -(edgeMass G g e : ℤ) := by
    rw [← hi,←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp
  cases neg <;> simp [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,sided,ite_mul,hi,negsum]

private theorem triPairs : ∀ i : Phase,
    edgePair (tri0 i) = (coreCell (i+2), coreCell (i+3)) ∧
    edgePair (tri1 i) = (excCell i, coreCell (i+2)) ∧
    edgePair (tri2 i) = (excCell i, coreCell (i+3)) := by decide +kernel

theorem row_tri {G v g} (H : RowAssumptions G v g) (i : Phase) :
    rowValid G g (.tri i) := by
  have h := triangle_capacity G H.tri g (excCell i) (coreCell (i+2)) (coreCell (i+3))
  obtain ⟨h0,h1,h2⟩ := triPairs i
  simp [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,add_mul,ite_mul,sum_add_distrib,
    edgeMass,h0,h1,h2]
  exact_mod_cast h

end PentagonIndependent

-- Linear

namespace PentagonIndependent
open Finset

abbrev Certificate := List (ℕ × ProofRow)

def wsum (L : Certificate) (f : ProofRow → ℤ) : ℤ := match L with
  | [] => 0
  | (w,r)::rs => (w:ℤ)*f r + wsum rs f

def eWeight (L : Certificate) (s : Cell → ℕ) (e : EIx) := wsum L (fun r => r.ec s e)
def vWeight (L : Certificate) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) := wsum L (fun r => r.vc s c n)
def budget (L : Certificate) (s : Cell → ℕ) := wsum L (fun r => r.rhs s)

def admissible (L : Certificate) : Bool := L.all fun wr => decide wr.2.OK

theorem combine (L : Certificate) (s : Cell → ℕ) (edges : EIx → ℕ) (g : Vertex → Cell)
    (n : Vertex → Neighborhood) (goods : admissible L = true)
    (valid : ∀ r : ProofRow, r.OK → (∑ e, r.ec s e*(edges e : ℤ)) +
      (∑ x : Vertex, r.vc s (g x) (n x)) ≤ r.rhs s) :
    (∑ e, eWeight L s e*(edges e : ℤ)) + (∑ x, vWeight L s (g x) (n x)) ≤ budget L s := by
  induction L with
  | nil => simp [eWeight,vWeight,budget,wsum]
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp [admissible] at goods
    have h₁ := mul_le_mul_of_nonneg_left (valid r goods.1) (Int.natCast_nonneg w)
    have h₂ := ih (by simpa [admissible] using goods.2)
    change (∑ e, ((w:ℤ)*r.ec s e + eWeight L s e)*(edges e : ℤ)) +
      (∑ x, ((w:ℤ)*r.vc s (g x) (n x) + vWeight L s (g x) (n x))) ≤
      (w:ℤ)*r.rhs s + budget L s
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    linarith

def edgeLower (s : Cell → ℕ) (L : Certificate) (e : EIx) : ℤ :=
  let z := eWeight L s e
  if 20 ≤ e.val ∨ z < 0 then z*(edgeCap s e : ℤ) else 0

theorem edgeLower_sound (s : Cell → ℕ) (L : Certificate) (edges : EIx → ℕ)
    (cap : ∀ e, edges e ≤ edgeCap s e) (fixed : ∀ e : EIx, 20 ≤ e.val → edges e=edgeCap s e) :
    ∑ e, edgeLower s L e ≤ ∑ e, eWeight L s e*(edges e : ℤ) := by
  apply sum_le_sum
  intro e _
  unfold edgeLower
  by_cases h : 20 ≤ e.val
  · simp [h,fixed e h]
  · simp only [h,false_or]
    split
    next neg => exact mul_le_mul_of_nonpos_left (by exact_mod_cast cap e) (le_of_lt neg)
    next nonneg => exact mul_nonneg (by omega) (Int.natCast_nonneg _)

def variableAxes (s : Cell → ℕ) (c : Cell) : List Cell :=
  (List.finRange 15).filter fun d => variableEdge c d && decide (0 < s d)

def initialN (s : Cell → ℕ) (c d : Cell) : ℕ := if fixedEdge c d then s d else 0

def possibilities (s : Cell → ℕ) : List Cell → Neighborhood → List Neighborhood
  | [], base => [base]
  | i::is, base => (List.range (s i + 1)).flatMap fun z =>
      possibilities s is (fun j => if j=i then z else base j)

def allowedN (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : Prop :=
  (∀ d, n d ≤ s d) ∧ (∀ d, fixedEdge c d = true → n d=s d) ∧
  (∀ d, fixedEdge c d = false → variableEdge c d = false → n d=0)

private theorem possibilities_mem (s : Cell → ℕ) (axes : List Cell) (base n : Neighborhood)
    (cap : ∀ d, n d ≤ s d) (outside : ∀ d, d ∉ axes → base d=n d) : n ∈ possibilities s axes base := by
  induction axes generalizing base with
  | nil =>
    have be : base=n := funext fun d => outside d (by simp)
    simp [possibilities,be]
  | cons i is ih =>
    simp only [possibilities,List.mem_flatMap,List.mem_range]
    refine ⟨n i,by have := cap i; omega,ih _ ?_⟩
    intro d hd
    by_cases hh : d=i
    · simp [hh]
    · simp only [if_neg hh]; exact outside d (by simp [hh,hd])

theorem allowed_mem {s c n} (ha : allowedN s c n) :
    n ∈ possibilities s (variableAxes s c) (initialN s c) := by
  apply possibilities_mem _ _ _ _ ha.1
  intro d hd
  unfold initialN
  by_cases hf : fixedEdge c d = true
  · simp [hf,ha.2.1 d hf]
  · have ff : fixedEdge c d=false := Bool.eq_false_iff.mpr hf
    simp only [ff,Bool.false_eq_true,if_false]
    by_cases hv : variableEdge c d = true
    · have z : s d=0 := by
        by_contra! nz
        exact hd (by simp [variableAxes,hv,show 0<s d by omega])
      have := ha.1 d; omega
    · exact (ha.2.2 d ff (Bool.eq_false_iff.mpr hv)).symm

def coarseRow : ProofRow → Bool
  | .rooted _ | .flex _ _ | .hall _ _ _ _ | .link _ _ _ => false
  | _ => true

theorem coarse_zero (L : Certificate) (h : L.all (fun wr => coarseRow wr.2) = true)
    (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : vWeight L s c n=0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp only [List.all_cons,Bool.and_eq_true] at h
    have zr : r.vc s c n=0 := by cases r <;> simp_all [coarseRow,ProofRow.vc]
    change (w:ℤ)*r.vc s c n + vWeight L s c n=0
    simp [zr,ih h.2]

def checkLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c = 0) ||
    (possibilities s (variableAxes s c) (initialN s c)).all fun n => decide (lo c ≤ vWeight L s c n)

theorem checkLocal_sound {s : Cell → ℕ} {L lo} (h : checkLocal s L lo = true)
    {c n} (hc : s c ≠ 0) (hn : allowedN s c n) : lo c ≤ vWeight L s c n := by
  have good := List.all_eq_true.mp h c (by simp)
  simp only [hc,decide_false,Bool.false_or] at good
  exact of_decide_eq_true ((List.all_eq_true.mp good) n (allowed_mem hn))

/-- The finite data used by the weight checker. -/
structure MassData (s : Cell → ℕ) where
  edges : EIx → ℕ
  g : Vertex → Cell
  n : Vertex → Neighborhood
  cap : ∀ e, edges e ≤ edgeCap s e
  fixed : ∀ e : EIx, 20 ≤ e.val → edges e=edgeCap s e
  active : ∀ x, s (g x)≠0
  possible : ∀ x, allowedN s (g x) (n x)
  sumCell : ∀ f : Cell → ℤ, (∑ x, f (g x)) = ∑ c, (s c : ℤ)*f c
  rows : ∀ r : ProofRow, r.OK → (∑ e, r.ec s e*(edges e : ℤ)) +
    (∑ x, r.vc s (g x) (n x)) ≤ r.rhs s

theorem reject_local {s : Cell → ℕ} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (valid : admissible L = true) (point : ∀ x, lo (M.g x) ≤ vWeight L s (M.g x) (M.n x))
    (gap : budget L s < (∑ e, edgeLower s L e) + ∑ c, (s c : ℤ)*lo c) : False := by
  have a := combine L s M.edges M.g M.n valid M.rows
  have b := edgeLower_sound s L M.edges M.cap M.fixed
  have c := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [M.sumCell] at c
  linarith

end PentagonIndependent

-- Mass

namespace PentagonIndependent
open Finset SimpleGraph
open scoped Classical

theorem row_sound {G v g} (H : RowAssumptions G v g) (r : ProofRow)
    (ok : r.OK) : rowValid G g r := by
  cases r with
  | low => exact row_low H
  | high => exact row_high H
  | cut p => exact row_cut H p
  | bip k p => exact row_bip H k p ok
  | tri i => exact row_tri H i
  | rooted a => exact row_rooted H a
  | flex p k => exact row_flex H p k ok
  | hall a b c t => exact row_hall H a b c t
  | link e rev neg => exact row_link H e rev neg

theorem sum_cell_function (g : Vertex → Cell) (f : Cell → ℤ) :
    (∑ x, f (g x)) = ∑ a, (cellSize g a : ℤ)*f a := by
  calc
    _ = ∑ a, ∑ x ∈ fiber g a, f (g x) := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by
      apply sum_congr rfl; intro a _
      calc
        _ = ∑ _x ∈ fiber g a, f a := by
          apply sum_congr rfl; intro x hx
          rw [mem_fiber.mp hx]
        _ = _ := by simp [cellSize]

noncomputable def graphMassData {G v g} (H : RowAssumptions G v g) :
    MassData (cellSize g) where
  edges := edgeMass G g
  g := g
  n := neighborsIn G g
  cap _ := cell_edges_le G g _ _
  fixed e he := fixed_count H.cells _ _ ((edgePair_types e).1.trans (decide_eq_true he))
  active x := Finset.card_ne_zero.mpr ⟨x,mem_fiber.mpr rfl⟩
  possible x := ⟨neighborsIn_le G g x, neighborsIn_fixed H.cells x,
    neighborsIn_impossible H.cells H.tri H.hind x⟩
  sumCell := sum_cell_function g
  rows := row_sound H

end PentagonIndependent

-- Price

/- The arithmetic profile price expands the complete capacities of exactly
the forty unordered template edges, grouped by their pentagon anchors. -/
namespace PentagonIndependent
open Finset SimpleGraph PentagonCover
open scoped Classical

private def phaseEdge (z : Phase × Fin 8) : Fin 40 :=
  let i := z.1.val
  match z.2.val with
  | 0 => ⟨20+i,by dsimp [i]; omega⟩
  | 1 => ⟨25+2*i,by dsimp [i]; omega⟩
  | 2 => ⟨25+2*i+1,by dsimp [i]; omega⟩
  | 3 => ⟨i,by dsimp [i]; omega⟩
  | 4 => ⟨35+i,by dsimp [i]; omega⟩
  | 5 => ⟨5+3*i,by dsimp [i]; omega⟩
  | 6 => ⟨5+3*i+1,by dsimp [i]; omega⟩
  | _ => ⟨5+3*i+2,by dsimp [i]; omega⟩

private theorem phaseBij : Function.Bijective phaseEdge := by
  constructor
  · change ∀ a b, phaseEdge a=phaseEdge b → a=b
    decide +kernel
  · change ∀ b, ∃ a, phaseEdge a=b
    decide +kernel

private theorem edgeIdent : ∀ i : Phase,
    edgePair (phaseEdge (i,0)) = (rootCell i,rootCell (i+1)) ∧
    edgePair (phaseEdge (i,1)) = (rootCell i,coreCell (i+1)) ∧
    edgePair (phaseEdge (i,2)) = (rootCell i,coreCell (i+4)) ∧
    edgePair (phaseEdge (i,3)) = (coreCell i,coreCell (i+1)) ∧
    edgePair (phaseEdge (i,4)) = (rootCell i,excCell i) ∧
    edgePair (phaseEdge (i,5)) = (excCell i,coreCell i) ∧
    edgePair (phaseEdge (i,6)) = (excCell i,coreCell (i+2)) ∧
    edgePair (phaseEdge (i,7)) = (excCell i,coreCell (i+3)) := by decide +kernel

private lemma V.total_as_sum (f : Phase → ℕ) : (V.tab f).total = ∑ i, f i := by
  simp [V.tab,V.total,Fin.sum_univ_succ,add_assoc]

private lemma V.dot_as_sum (f h : Phase → ℕ) : (V.tab f).dot (V.tab h) = ∑ i, f i*h i := by
  simp [V.tab,V.dot,Fin.sum_univ_succ,add_assoc]

theorem price_capacity (s : Cell → ℕ) (root : ∀ i, s (rootCell i)=1) (m : ℕ) :
    price (V.tab fun i => s (coreCell i)) (V.tab fun i => s (excCell i)) m =
      ∑ e : Fin 40, eqBit m (edgePair e).1.val (edgePair e).2.val *
        (s (edgePair e).1*s (edgePair e).2) := by
  let w (e : Fin 40) := eqBit m (edgePair e).1.val (edgePair e).2.val * (s (edgePair e).1*s (edgePair e).2)
  change _ = ∑ e, w e
  rw [← (Equiv.ofBijective phaseEdge phaseBij).sum_comp w, Fintype.sum_prod_type]
  simp only [Equiv.ofBijective_apply, price, baseCost, slopes, V.total_as_sum,
    V.dot_as_sum, ← sum_add_distrib, V.get_tab]
  apply sum_congr rfl; intro i _
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := edgeIdent i
  change _ = ∑ j : Fin 8, w (phaseEdge (i,j))
  rw [show (∑ j : Fin 8, w (phaseEdge (i,j))) =
    w (phaseEdge (i,0))+(w (phaseEdge (i,1))+(w (phaseEdge (i,2))+
    (w (phaseEdge (i,3))+(w (phaseEdge (i,4))+(w (phaseEdge (i,5))+
    (w (phaseEdge (i,6))+w (phaseEdge (i,7)))))))) by simp [Fin.sum_univ_succ]]
  simp only [w,e0,e1,e2,e3,e4,e5,e6,e7,root,one_mul,mul_one]
  change _ =
    eqBit m i.val (i+1 : Phase).val +
    (eqBit m i.val (5+(i+1 : Phase).val) * s (coreCell (i+1)) +
    (eqBit m i.val (5+(i+4 : Phase).val) * s (coreCell (i+4)) +
    (eqBit m (5+i.val) (5+(i+1 : Phase).val) * (s (coreCell i)*s (coreCell (i+1))) +
    (eqBit m i.val (10+i.val) * s (excCell i) +
    (eqBit m (10+i.val) (5+i.val) * (s (excCell i)*s (coreCell i)) +
    (eqBit m (10+i.val) (5+(i+2 : Phase).val) * (s (excCell i)*s (coreCell (i+2))) +
     eqBit m (10+i.val) (5+(i+3 : Phase).val) * (s (excCell i)*s (coreCell (i+3)))))))))
  ring

/-- A graph satisfying the lower edge count and violating every cut requires more
than the certificate's capacity for every bit mask, including the all-zero mask. -/
theorem every_price_exceeds_cap {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (hind : ∀ x, (∃! i, G.Adj x (v i)) → ∀ y, (∃! i, G.Adj y (v i)) → ¬G.Adj x y)
    (low : 200 ≤ ∑ x, ∑ y, if G.Adj x y then 1 else 0)
    (bad : ∀ b : Vertex → Bool, 50 < ∑ x, ∑ y, if G.Adj x y ∧ b x = b y then 1 else 0)
    (m : ℕ) : certificateCap m <
      price (V.tab fun i => cellSize g (coreCell i)) (V.tab fun i => cellSize g (excCell i)) m := by
  rw [price_capacity _ (root_size h)]
  let c (a : Cell) := m.testBit a.val
  have le : (∑ e, if c (edgePair e).1 = c (edgePair e).2 then edgeMass G g e else 0) ≤
      ∑ e, eqBit m (edgePair e).1.val (edgePair e).2.val *
        (cellSize g (edgePair e).1 * cellSize g (edgePair e).2) := by
    apply sum_le_sum; intro e _
    by_cases he : c (edgePair e).1 = c (edgePair e).2
    · change (if c (edgePair e).1 = c (edgePair e).2 then edgeMass G g e else 0) ≤
        (if c (edgePair e).1 = c (edgePair e).2 then 1 else 0)*_
      simp only [if_pos he, one_mul]
      exact cell_edges_le G g _ _
    · change (if c (edgePair e).1 = c (edgePair e).2 then edgeMass G g e else 0) ≤ _
      simp [he]
  by_cases hz : m=0
  · subst m
    have bound := total_edges h htri hind
    simp [c] at le
    change 99 < _
    omega
  · have bound := forty_cut h htri hind c
    have greater := bad (fun x => c (g x))
    rw [certificateCap, if_neg hz]
    omega


end PentagonIndependent

-- Normal

namespace PentagonIndependent

open SimpleGraph Finset
open scoped Classical

/-- Index the five rotations first, then the five reflections. This map sends
a new phase index to its old index. -/
def dihedralIndex (d : Fin 10) (i : Phase) : Phase :=
  (⟨d.val % 5, by omega⟩ : Phase) + (if d.val < 5 then i else -i)

private def indexBack (d : Fin 10) (i : Phase) : Phase :=
  if d.val < 5 then i - (⟨d.val % 5, by omega⟩ : Phase) else (⟨d.val % 5, by omega⟩ : Phase) - i

private theorem index_cancel : ∀ (d : Fin 10) (i : Phase),
    dihedralIndex d (indexBack d i) = i ∧ indexBack d (dihedralIndex d i) = i := by
  decide +kernel

private theorem index_comp : ∀ (d e : Fin 10), ∃ u : Fin 10,
    ∀ i : Phase, dihedralIndex d (dihedralIndex e i) = dihedralIndex u i := by
  decide +kernel

private theorem consecutive : ∀ (d : Fin 10) (i : Phase),
    dihedralIndex d (i+1) = dihedralIndex d i + 1 ∨
    dihedralIndex d i = dihedralIndex d (i+1) + 1 := by decide +kernel

private def relabel (d : Fin 10) (a : Cell) : Cell :=
  let i := indexBack d (anchor a)
  if a.val < 5 then rootCell i else if a.val < 10 then coreCell i else excCell i

private theorem relabel_facts : ∀ (d : Fin 10) (a : Cell) (i : Phase),
    (relabel d a = rootCell i ↔ a = rootCell (dihedralIndex d i)) ∧
    (relabel d a = coreCell i ↔ a = coreCell (dihedralIndex d i)) ∧
    (relabel d a = excCell i ↔ a = excCell (dihedralIndex d i)) ∧
    (i ∈ cellMask (relabel d a) ↔ dihedralIndex d i ∈ cellMask a) := by
  decide +kernel

private theorem recell {G v g} (h : Cellulation G v g) (d : Fin 10) :
    Cellulation G (v ∘ dihedralIndex d) (relabel d ∘ g) := by
  constructor
  · intro i x
    exact (relabel_facts d (g x) i).1.trans (h.root _ _)
  · intro x i
    exact (h.neighbors x _).trans (relabel_facts d (g x) i).2.2.2.symm

private theorem reindex_unique (d : Fin 10) (P : Phase → Prop) :
    (∃! i, P (dihedralIndex d i)) ↔ ∃! i, P i := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨dihedralIndex d i, hi, fun j hj => ?_⟩
    have h : indexBack d j = i := hu _ (by change P (dihedralIndex d (indexBack d j)); rwa [(index_cancel d j).1])
    rw [← h,(index_cancel d j).1]
  · rintro ⟨i, hi, hu⟩
    refine ⟨indexBack d i, by change P (dihedralIndex d (indexBack d i)); rwa [(index_cancel d i).1], fun j hj => ?_⟩
    rw [← hu (dihedralIndex d j) hj,(index_cancel d j).2]

private theorem recell_size (g : Vertex → Cell) (d : Fin 10) (i : Phase) :
    cellSize (relabel d ∘ g) (coreCell i) = cellSize g (coreCell (dihedralIndex d i)) ∧
    cellSize (relabel d ∘ g) (excCell i) = cellSize g (excCell (dihedralIndex d i)) := by
  constructor
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.1
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.2.1

/-- Choose a rotation or reflection of the given dominating pentagon minimizing
any numerical score on the regular and exceptional cell sizes. The vertices with
a unique pentagon neighbor are preserved as an actual finset. -/
theorem canonical_cellulation {G : SimpleGraph Vertex} {v : Phase → Vertex} {g : Vertex → Cell}
    (h : Cellulation G v g) (hc : ∀ i, G.Adj (v i) (v (i+1)))
    (hd : ∀ x, ∃ i, G.Adj x (v i)) (score : (Phase → ℕ) → (Phase → ℕ) → ℕ) :
    ∃ (v' : Phase → Vertex) (g' : Vertex → Cell),
      Cellulation G v' g' ∧ (∀ i, G.Adj (v' i) (v' (i+1))) ∧
      (∀ x, ∃ i, G.Adj x (v' i)) ∧
      (univ.filter (fun x => ∃! i, G.Adj x (v' i))) =
        univ.filter (fun x => ∃! i, G.Adj x (v i)) ∧
      ∀ e : Fin 10,
        score (fun i => cellSize g' (coreCell i)) (fun i => cellSize g' (excCell i)) ≤
        score (fun i => cellSize g' (coreCell (dihedralIndex e i)))
              (fun i => cellSize g' (excCell (dihedralIndex e i))) := by
  let cost (d : Fin 10) := score (fun i => cellSize g (coreCell (dihedralIndex d i)))
                                (fun i => cellSize g (excCell (dihedralIndex d i)))
  obtain ⟨d, _, hmin⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨v ∘ dihedralIndex d, relabel d ∘ g, recell h d, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    rcases consecutive d i with h | h
    · rw [h]; exact hc _
    · rw [h]; exact (hc _).symm
  · intro x
    obtain ⟨i, hi⟩ := hd x
    exact ⟨indexBack d i, by simpa only [Function.comp_apply,(index_cancel d i).1] using hi⟩
  · ext x
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact reindex_unique d (fun i => G.Adj x (v i))
  · intro e
    obtain ⟨u, hu⟩ := index_comp d e
    simp_rw [(recell_size g d _).1,(recell_size g d _).2,hu]
    exact hmin u (mem_univ _)


end PentagonIndependent

-- Packed

namespace PentagonIndependent

open PentagonCover SimpleGraph Finset
open scoped Classical

private theorem tab_dihedral (f : Phase → ℕ) (e : Fin 10) :
    V.tab (fun i => f (dihedralIndex e i)) = (V.tab f).relabel e.val := by
  simp only [V.relabel,V.get_tab]
  rfl

/-- A cellulation whose two five-coordinate size vectors have the least packed
code among all ten choices of orientation and initial vertex. -/
theorem packed_cellulation {G : SimpleGraph Vertex} {v : Phase → Vertex} {g : Vertex → Cell}
    (h : Cellulation G v g) (hc : ∀ i, G.Adj (v i) (v (i+1)))
    (hd : ∀ x, ∃ i, G.Adj x (v i)) :
    ∃ (v' : Phase → Vertex) (g' : Vertex → Cell),
      Cellulation G v' g' ∧ (∀ i, G.Adj (v' i) (v' (i+1))) ∧
      (∀ x, ∃ i, G.Adj x (v' i)) ∧
      (univ.filter (fun x => ∃! i, G.Adj x (v' i))) =
        univ.filter (fun x => ∃! i, G.Adj x (v i)) ∧
      let c := V.tab (fun i => cellSize g' (coreCell i))
      let t := V.tab (fun i => cellSize g' (excCell i))
      ∀ k : ℕ, k < 10 → c.pack t ≤ (c.relabel k).pack (t.relabel k) := by
  obtain ⟨v',g',hg,hc',hd',he,hmin⟩ := canonical_cellulation h hc hd
    (fun c t => (V.tab c).pack (V.tab t))
  refine ⟨v',g',hg,hc',hd',he,?_⟩
  dsimp only
  intro k hk
  simpa only [← tab_dihedral _ (⟨k,hk⟩ : Fin 10)] using hmin ⟨k,hk⟩


end PentagonIndependent

-- Counts

namespace PentagonIndependent

open SimpleGraph Finset PentagonCover
open scoped Classical

private theorem finiteMaskUnique : ∀ a : Cell, (∃! i, i ∈ cellMask a) ↔ 10 ≤ a.val := by
  unfold ExistsUnique
  decide +kernel

lemma unique_iff_exc {G v g} (h : Cellulation G v g) (x : Vertex) :
    (∃! i, G.Adj x (v i)) ↔ 10 ≤ (g x).val := by
  simpa only [h.neighbors] using finiteMaskUnique (g x)

private theorem size_split (f : Cell → ℕ) :
    (∑ i, f i) = (V.tab (fun i => f (rootCell i))).total +
      (V.tab (fun i => f (coreCell i))).total +
      (V.tab (fun i => f (excCell i))).total := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,V.tab,V.total]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14)))))))))))))) =
    (f 0 + f 1 + f 2 + f 3 + f 4) + (f 5 + f 6 + f 7 + f 8 + f 9) + (f 10 + f 11 + f 12 + f 13 + f 14)
  ac_rfl

theorem core_exc_total {G v g} (h : Cellulation G v g) :
    (V.tab (fun i => cellSize g (coreCell i))).total +
    (V.tab (fun i => cellSize g (excCell i))).total = 20 := by
  have H := total_size g
  rw [size_split] at H
  simp only [root_size h,V.tab,V.total] at H ⊢
  omega

theorem exc_total {G v g} (h : Cellulation G v g) :
    (V.tab (fun i => cellSize g (excCell i))).total =
      (univ.filter (fun x => ∃! i, G.Adj x (v i))).card := by
  let f (x : Vertex) : ℕ := if 10 ≤ (g x).val then 1 else 0
  have hf (a : Cell) : (∑ x ∈ fiber g a, f x) = if 10 ≤ a.val then cellSize g a else 0 := by
    by_cases ha : 10 ≤ a.val
    · rw [if_pos ha]
      calc
        _ = ∑ _x ∈ fiber g a, 1 := by
          apply sum_congr rfl
          intro x hx
          simp [f,mem_fiber.mp hx,ha]
        _ = _ := by simp [cellSize]
    · rw [if_neg ha]
      exact sum_eq_zero fun x hx => by simp [f,mem_fiber.mp hx,ha]
  have H := fiber_sum g f
  simp_rw [hf] at H
  rw [size_split] at H
  have r (i : Phase) : ¬ 10 ≤ (rootCell i).val := by change ¬10 ≤ i.val; omega
  have c (i : Phase) : ¬ 10 ≤ (coreCell i).val := by change ¬10 ≤ 5+i.val; omega
  have e (i : Phase) : 10 ≤ (excCell i).val := by change 10 ≤ 10+i.val; omega
  simpa only [r,c,e,if_true,if_false,V.tab,V.total,add_zero,zero_add,unique_iff_exc h,
    card_eq_sum_ones,sum_filter,f] using H


end PentagonIndependent

-- Decode

namespace PentagonIndependent

open Finset SimpleGraph PentagonCover

lemma cellSize_lt_32 (g : Vertex → Cell) (a : Cell) : cellSize g a < 32 := by
  have h := Finset.card_le_univ (fiber g a)
  have h' : cellSize g a ≤ 25 := by simpa only [cellSize,Fintype.card_fin] using h
  omega

private def decode (p : ℕ) (a : Cell) : ℕ :=
  if a.val < 5 then 1 else (p / 32^(14-a.val)) % 32

private def digit (p k : ℕ) : ℕ := p / 32^k % 32

private theorem digit_succ (p x k : ℕ) (hx : x < 32) :
    digit (p*32+x) (k+1) = digit p k := by
  change ((p*32+x)/32^(k+1))%32 = (p/32^k)%32
  rw [pow_succ',←Nat.div_div_eq_div_mul,show (p*32+x)/32=p by omega]

private theorem digit_zero (p x : ℕ) (hx : x < 32) : digit (p*32+x) 0 = x := by
  change ((p*32+x)/32^0)%32=x
  rw [pow_zero,Nat.div_one,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod_of_dvd _ (dvd_refl _),Nat.mod_eq_of_lt hx]

private theorem digit_single (p : ℕ) (hp : p < 32) : digit p 0 = p := by
  simp [digit,Nat.mod_eq_of_lt hp]

private theorem packed (c t : V) : c.pack t = ((((c.code*32+t.a)*32+t.b)*32+t.c)*32+t.d)*32+t.e := by
    change c.code*33554432 + ((((t.a*32+t.b)*32+t.c)*32+t.d)*32+t.e) = _
    generalize c.code = x
    ring

private theorem decode_core (p : ℕ) (i : Phase) : decode p (coreCell i)=digit p (9-i.val) := by
  have hr : ¬ (coreCell i).val < 5 := by change ¬5+i.val < 5; omega
  have hi : 14-(coreCell i).val = 9-i.val := by change 14-(5+i.val)=9-i.val; omega
  simp only [decode,if_neg hr,hi,digit]

private theorem decode_exc (p : ℕ) (i : Phase) : decode p (excCell i)=digit p (4-i.val) := by
  have hr : ¬ (excCell i).val < 5 := by change ¬10+i.val < 5; omega
  have hi : 14-(excCell i).val = 4-i.val := by change 14-(10+i.val)=4-i.val; omega
  simp only [decode,if_neg hr,hi,digit]

private theorem decode_coordinates (c t : V) (hc : ∀ i, c.get i < 32) (ht : ∀ i, t.get i < 32) :
    (∀ i, decode (c.pack t) (coreCell i) = c.get i) ∧
    (∀ i, decode (c.pack t) (excCell i) = t.get i) := by
  have a0 : c.a < 32 := hc 0
  have a1 : c.b < 32 := hc 1
  have a2 : c.c < 32 := hc 2
  have a3 : c.d < 32 := hc 3
  have a4 : c.e < 32 := hc 4
  have b0 : t.a < 32 := ht 0
  have b1 : t.b < 32 := ht 1
  have b2 : t.c < 32 := ht 2
  have b3 : t.d < 32 := ht 3
  have b4 : t.e < 32 := ht 4
  constructor
  · intro i
    rw [decode_core]
    fin_cases i
    · change digit (c.pack t) 9 = c.a
      rw [packed, V.code, digit_succ _ _ 8 b4, digit_succ _ _ 7 b3, digit_succ _ _ 6 b2, digit_succ _ _ 5 b1, digit_succ _ _ 4 b0, digit_succ _ _ 3 a4, digit_succ _ _ 2 a3, digit_succ _ _ 1 a2, digit_succ _ _ 0 a1, digit_single _ a0]
    · change digit (c.pack t) 8 = c.b
      rw [packed, V.code, digit_succ _ _ 7 b4, digit_succ _ _ 6 b3, digit_succ _ _ 5 b2, digit_succ _ _ 4 b1, digit_succ _ _ 3 b0, digit_succ _ _ 2 a4, digit_succ _ _ 1 a3, digit_succ _ _ 0 a2, digit_zero _ _ a1]
    · change digit (c.pack t) 7 = c.c
      rw [packed, V.code, digit_succ _ _ 6 b4, digit_succ _ _ 5 b3, digit_succ _ _ 4 b2, digit_succ _ _ 3 b1, digit_succ _ _ 2 b0, digit_succ _ _ 1 a4, digit_succ _ _ 0 a3, digit_zero _ _ a2]
    · change digit (c.pack t) 6 = c.d
      rw [packed, V.code, digit_succ _ _ 5 b4, digit_succ _ _ 4 b3, digit_succ _ _ 3 b2, digit_succ _ _ 2 b1, digit_succ _ _ 1 b0, digit_succ _ _ 0 a4, digit_zero _ _ a3]
    · change digit (c.pack t) 5 = c.e
      rw [packed, V.code, digit_succ _ _ 4 b4, digit_succ _ _ 3 b3, digit_succ _ _ 2 b2, digit_succ _ _ 1 b1, digit_succ _ _ 0 b0, digit_zero _ _ a4]
  · intro i
    rw [decode_exc]
    fin_cases i
    · change digit (c.pack t) 4 = t.a
      rw [packed, V.code, digit_succ _ _ 3 b4, digit_succ _ _ 2 b3, digit_succ _ _ 1 b2, digit_succ _ _ 0 b1, digit_zero _ _ b0]
    · change digit (c.pack t) 3 = t.b
      rw [packed, V.code, digit_succ _ _ 2 b4, digit_succ _ _ 1 b3, digit_succ _ _ 0 b2, digit_zero _ _ b1]
    · change digit (c.pack t) 2 = t.c
      rw [packed, V.code, digit_succ _ _ 1 b4, digit_succ _ _ 0 b3, digit_zero _ _ b2]
    · change digit (c.pack t) 1 = t.d
      rw [packed, V.code, digit_succ _ _ 0 b4, digit_zero _ _ b3]
    · change digit (c.pack t) 0 = t.e
      rw [packed, V.code, digit_zero _ _ b4]

/-- Reading the ten base-32 digits of the packed code recovers the original
cell sizes, with implicit size one for each of the five root cells. -/
theorem cellSize_eq_decoded {G v g} (h : Cellulation G v g) :
    let c := V.tab (fun i => cellSize g (coreCell i))
    let t := V.tab (fun i => cellSize g (excCell i))
    cellSize g = fun a => if a.val < 5 then 1 else (c.pack t / 32^(14-a.val)) % 32 := by
  let c := V.tab (fun i => cellSize g (coreCell i))
  let t := V.tab (fun i => cellSize g (excCell i))
  obtain ⟨hC,hT⟩ := decode_coordinates c t
    (fun i => by simpa only [c,V.get_tab] using cellSize_lt_32 g (coreCell i))
    (fun i => by simpa only [t,V.get_tab] using cellSize_lt_32 g (excCell i))
  change cellSize g = decode (c.pack t)
  funext a
  have cases : ∀ a : Cell, ∃ i : Phase, a = rootCell i ∨ a = coreCell i ∨ a = excCell i := by
    decide +kernel
  obtain ⟨i,hA⟩ := cases a
  rcases hA with rfl | rfl | rfl
  · have hr : (rootCell i).val < 5 := i.isLt
    rw [root_size h,decode,if_pos hr]
  · simpa only [c,V.get_tab] using (hC i).symm
  · simpa only [t,V.get_tab] using (hT i).symm

end PentagonIndependent

-- Verify

namespace PentagonCover
def Outcome (db : ℕ → ℕ) (c t : V) : Prop :=
  (∃ m, price c t m ≤ certificateCap m) ∨
  (∃ i < 6044, db i = c.pack t) ∨
  (∃ k < 10, (c.relabel k).pack (t.relabel k) < c.pack t)

def checksHard (db : ℕ → ℕ) (c t : V) (i : ℕ) := decide (i<6044 ∧ db i = c.pack t)
def checksSym (c t : V) (k : ℕ) := decide (k<10 ∧ (c.relabel k).pack (t.relabel k) < c.pack t)

def tree (db : ℕ → ℕ) (c : V) (n : ℕ) : ℕ → V → V → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel+1, lo, hi, code =>
    let word := code
    match word%4 with
    | 0 =>
      let axis := (word/4)%8
      let mid := (word/32)%16
      match tree db c n fuel lo (hi.update axis mid) (code/512) with
      | none => none
      | some tail => tree db c n fuel (lo.update axis (mid+1)) hi tail
    | 1 =>
      if checksCut c lo hi n ((word/4)%32768) ((word/131072)%32) then some (code/4194304) else none
    | 2 =>
      let point := lo.lower hi n
      if point = lo.upper hi n ∧ checksHard db c point ((word/4)%8192) = true then some (code/32768) else none
    | _ =>
      let point := lo.lower hi n
      if point = lo.upper hi n ∧ checksSym c point ((word/4)%16) = true then some (code/64) else none

lemma fixed_point {lo t hi : V} (hl : lo.le t) (hh : t.le hi)
    (h : lo.lower hi t.total = lo.upper hi t.total) : lo.lower hi t.total=t := by
  obtain ⟨a,b⟩ := tightens hl hh
  rw [←h] at b
  exact V.le_antisymm a b

lemma tree_sound (db : ℕ → ℕ) (c t : V) (fuel : ℕ) {lo hi : V} {code tail : ℕ}
    (hl : lo.le t) (hh : t.le hi) (h : tree db c t.total fuel lo hi code = some tail) :
    Outcome db c t := by
  induction fuel generalizing lo hi code tail with
  | zero => simp [tree] at h
  | succ f ih =>
    simp only [tree] at h
    split at h
    · split at h
      · contradiction
      · rename_i mem
        rcases split_le hl hh ((code/4)%8) ((code/32)%16) with a|b
        · exact ih hl a mem
        · exact ih b hh h
    · split at h
      · rename_i good
        exact Or.inl ⟨_,checksCut_sound hl hh good⟩
      · contradiction
    · split at h
      · rename_i g
        have e := fixed_point hl hh g.1
        obtain ⟨a,b⟩ := of_decide_eq_true g.2
        exact Or.inr (Or.inl ⟨_,a,e ▸ b⟩)
      · contradiction
    · split at h
      · rename_i g
        have e := fixed_point hl hh g.1
        obtain ⟨a,b⟩ := of_decide_eq_true g.2
        exact Or.inr (Or.inr ⟨_,a,e ▸ b⟩)
      · contradiction

/-- The generator supplies a tree for each normalized core profile. -/
def rowChecks (db : ℕ → ℕ) (c : V) (n code : ℕ) : Bool :=
  (tree db c n 28 (V.fill 0) (V.fill n) code).isSome

lemma row_sound (db : ℕ → ℕ) (c t : V) (code : ℕ)
    (h : rowChecks db c t.total code = true) : Outcome db c t := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  apply tree_sound db c t _ _ _ hu
  · simp [V.fill,V.le]
  · simp only [V.fill,V.le,V.total]; omega
end PentagonCover

-- HardDB

namespace PentagonCover
private def hardBlock : ℕ → ℕ
  | 0 => 0x4300e300000010c03882000004300e200400010c03844000004300e108400010c03840200004300e018000010c03804100004300e008800010c03800300004290e000000010a3400000000428ce100000010a3380200000428ce000400010a240400000042890008000010a24000100004288e200000010a23842000004288e100400010a23804000004288e008400010a238002000042850200000010a140420000042850100400010a140040000042850008400010a14000200004284e300000010a13882000004284e200400010a13844000004284e108400010a13840200004284e018000010a13804100004284e008800010a138003000042810300000010a040820000042810200400010a040440000042810108400010a040402000042810018000010a040041000042810008800010a03900000004280e308000010a038c0100004280e210000010a03882100004280e200800010a03846000004280e110400010a03842200004280e100c00010a03808000004280e018400010a03804200004280e008c0000d0048000
  | 1 => 0x5280a500000014a02902000005280a400400014a028c4000005280a308400014a028c0200005280a218000014a02884100005280a208800014a02880300005280a120000014a02846100005280a110800014a02842300005280a101000014a02804300005280a009000014a02800500004480e0000000110138000000044010000000011003840000004400e008000011003800100004388e000000010e14000000004384e100000010e13802000004384e000400010e048000000043810100000010e040020000043810000400010e03880000004380e108000010e03840100004380e010000010e03802100004380e000800010c338000000043090000000010c23840000004308e008000010c238001000043052000000010c140400000043050008000010c14000100004304e200000010c13842000004304e100400010c13804000004304e008400010c138002000043014000000010c048400000043012008000010c048001000043010200000010c040420000043010100400010c040040000043010008400010c040002
  | 2 => 0x5300c000c00014c02900000005300a308000014c028c0100005300a210000014c02882100005300a200800014c02846000005300a110400014c02842200005300a100c00014c02808000005300a018400014c02804200005300a008c00014c02800400005288c200000014a228c0000005288a200400014a14040000005284e200000014a13840100005284c300000014a13082000005284c200400014a13042100005284c100800014a12900000005284a308000014a128c0100005284a210000014a12882100005284a200800014a12842200005284a100c00014a050000000052812100000014a048001000052810200000014a040420000052810100400014a040021000052810000800014a038c0000005280e208000014a03880100005280e110000014a03842100005280e100800014a03802200005280e000c00014a03100000005280c308000014a030c0100005280c210000014a03082100005280c200800014a03046000005280c110400014a03042200005280c100c00014a03004200005280c008c00014a030004
  | 3 => 0x5380a300000014e02882000005380a200400014e02844000005380a108400014e02840200005380a018000014e02804100005380a008800014e02800300005310a000000014c3300000000530ca100000014c3280200000530ca000400014c23800000005308c100000014c23002000005308c000400014c22880000005308a108000014c22840100005308a010000014c22802100005308a000800014c14000000005304e100000014c13802000005304e000400014c13080000005304c108000014c13040100005304c010000014c13002100005304c000800014c128c0000005304a208000014c12880100005304a110000014c12842100005304a100800014c12806000005304a010400014c12802200005304a000c00014c048000000053010100000014c040020000053010000400014c03880000005300e108000014c03840100005300e010000014c03802100005300e000800014c030c0000005300c208000014c03080100005300c110000014c03042100005300c100800014c03006000005300c010400014c030022
  | 4 => 0x6304a200000018c128401000063010000000018c03840000006300e000400018c03080000006300c108000018c03040100006300c008400018c03000200006300a300000018c02882000006300a200400018c02844000006300a108400018c02840200006300a008800018c02800300005500a000000015212800000005480c000000015202840000005480a008000015202800100005408a000000015013000000005404a100000015012802000005404a000400015003800000005400c100000015003002000005400c000400015002880000005400a108000015002840100005400a010000015002802100005400a000800014e32800000005388c000000014e22840000005388a008000014e22800100005384e000000014e13040000005384c008000014e13000100005384a200000014e12842000005384a100400014e12804000005384a008400014e128002000053810000000014e03840000005380e008000014e03800100005380c200000014e03042000005380c100400014e03004000005380c008400014e030002
  | 5 => 0x242010200400090804040200024200e4000000908038c2000024200e300400090803882100024200e200800090803842200024200e100c00090803802300024200e00100008d004000000023385000000008ce04040000023381000800008ce0400010002330ce00000008cc24000000023305010000008cc14000100023301020000008cc04040100023290e00000008ca3384000002328ce00800008ca33800100008400800000001d202000000007404800000001d002800000007400810000001d002002000007400800040001ce12040000007380c00000001ce02840000007380a00040001ce02080000007380810800001ce02040100007380800840001ce02000200006480a000000019012800000006400c000000019002840000006400a008000019002800100006388a000000018e13000000006384a100000018e12802000006384a000400018e03800000006380c100000018e03002000006380c000400018e02880000006380a108000018e02840100006380a010000018e02802100006380a000800018c130400
  | 6 => 0x24280c100c00090a03008000024280c018400090a03004200024280c008c00090a03000400024218a000000090853000000024214a100000090852802000024214a000400090843800000024210c100000090843002000024210c00040009083400000002420ce10000009083380200002420ce00040009083308000002420cc10800009083304010002420cc01000009083300210002420cc0008000908240400000242090000400090823880000024208e108000090823840100024208e008400090823800200024208c300000090823082000024208c200400090823044000024208c108400090823040200024208c010400090823002200024208c000c000908140800000242050100400090814000200024204e300000090813882000024204e200400090813842100024204e100800090813802200024204e000c00090813100000024204c3080000908130c0100024204c210000090813082100024204c200800090813044100024204c108800090813040300024204c010800090813002300024204c0010000908040c00
  | 7 => 0x24290a100000090a42802000024290a000400090a3380000002428cc100000090a3300200002428cc000400090a24000000024288e100000090a23802000024288e000400090a23080000024288c108000090a23040100024288c010000090a23002100024288c000800090a148000000242850100000090a140020000242850000400090a13880000024284e108000090a13840100024284e010000090a13802100024284e000800090a130c0000024284c208000090a13080100024284c110000090a13042100024284c100800090a13006000024284c010400090a13002200024284c000c00090a048400000242812000400090a040800000242810108000090a040401000242810010000090a040021000242810000800090a038c0000024280e208000090a03880100024280e110000090a03842100024280e100800090a03806000024280e010400090a03802200024280e000c00090a03100000024280c308000090a030c0100024280c210000090a03082100024280c200800090a03046000024280c110400090a030422
  | 8 => 0x25200e100800094803804100025200e008800094803800300025190e000000091203000000024404c000000091003800000024400c100000091003002000024400c000400090e23000000024384e000000090e13040000024384c008000090e130001000243810000000090e03840000024380e008000090e03800100024380c200000090e03042000024380c100400090e03004000024380c008400090e03000200024310a000000090c33000000024308e000000090c23040000024308c008000090c230001000243050000000090c13840000024304e008000090c13800100024304c200000090c13042000024304c100400090c13004000024304c008400090c130002000243012000000090c040400000243010008000090c04000100024300e200000090c03842000024300e100400090c03804000024300e008400090c03800200024300c300000090c03082000024300c200400090c03044000024300c108400090c03040200024300c018000090c03004100024300c008800090c03000300024294a000000090a430000
  | 9 => 0x25280c000c00094a02900000025280a308000094a028c0100025280a210000094a02882100025280a200800094a02846000025280a110400094a02842200025280a100c00094a02808000025280a018400094a02804200025280a008c00094a02800400025214a00000009484300000002520ce00000009483304000002520cc0080000948330001000252090000000094823840000025208e008000094823800100025208c200000094823042000025208c100400094823004000025208c00840009482300020002520520000000948140400000252050008000094814000100025204e200000094813842000025204e100400094813804000025204e008400094813800200025204c300000094813082000025204c200400094813044000025204c108400094813040200025204c018000094813004100025204c00880009481300030002520121000000948048001000252010200000094804042000025201010040009480400210002520100008000948038c0000025200e208000094803880100025200e1100000948038421
  | 10 => 0x25300a208000094c02880100025300a110000094c02842100025300a100800094c02806000025300a010400094c02802200025300a000c00094a52000000025290a000000094a3300000002528ca100000094a3280200002528ca000400094a23800000025288c100000094a23002000025288c000400094a22880000025288a108000094a22840100025288a010000094a22802100025288a000800094a14000000025284e100000094a13802000025284e000400094a13080000025284c108000094a13040100025284c010000094a13002100025284c000800094a128c0000025284a208000094a12880100025284a110000094a12842100025284a100800094a12806000025284a010400094a12802200025284a000c00094a048000000252810100000094a040020000252810000400094a03880000025280e108000094a03840100025280e010000094a03802100025280e000800094a030c0000025280c208000094a03080100025280c110000094a03042100025280c100800094a03006000025280c010400094a030022
  | 11 => 0x26204c010000098813002100026204c00080009880480000002620101000000988040020000262010000400098803880000026200e108000098803840100026200e010000098803802100026200e0008000986240000000261850100000098614000100025480a000000095012800000025400c000000095002840000025400a008000095002800100025388a000000094e13000000025384a100000094e12802000025384a000400094e03800000025380c100000094e03002000025380c000400094e02880000025380a108000094e02840100025380a010000094e02802100025380a000800094c4200000002530ca000000094c23000000025308a100000094c22802000025308a000400094c13800000025304c100000094c13002000025304c000400094c12880000025304a108000094c12840100025304a010000094c12802100025304a000800094c04000000025300e100000094c03802000025300e000400094c03080000025300c108000094c03040100025300c010000094c03002100025300c000800094c028c00
  | 12 => 0x26304a000400098c120800000263048108000098c120401000263048010000098c120021000263048000800098c03800000026300c100000098c03002000026300c000400098c02880000026300a108000098c02840100026300a010000098c02802100026300a000800098a32800000026288c000000098a22840000026288a008000098a22800100026284e000000098a13040000026284c008000098a13000100026284a200000098a12842000026284a100400098a12804000026284a008400098a128002000262810000000098a03840000026280e008000098a03800100026280c200000098a03042000026280c100400098a03004000026280c008400098a03000200026280a300000098a02882000026280a200400098a02844000026280a108400098a02840200026280a018000098a02804100026280a008800098a0280030002620cc000000098823800000026208c100000098823002000026208c000400098814000000026204e100000098813802000026204e000400098813080000026204c1080000988130401
  | 13 => 0x27380800040009cc22000000027304a00000009cc12040000027304800800009cc12000100027300c00000009cc02840000027300a00800009cc02800100027288a00000009ca13000000027284a10000009ca12802000027284a00040009ca03800000027280c10000009ca03002000027280c00040009ca02880000027280a10800009ca02840100027280a01000009ca02802100027280a00080009c823000000027204e00000009c813040000027204c00800009c813000100027201000000009c803840000027200e00800009c8038001000271850000000099202000000026404800000009900280000002640081000000990020020000264008000400098e22000000026384a000000098e120400000263848008000098e12000100026380c000000098e02840000026380a008000098e028001000263808200000098e020420000263808100400098e020040000263808008400098e0200020002630c8000000098c228000000263088100000098c220020000263088000400098c13000000026304a100000098c128020
  | 14 => 0x43285010000010ca14000100043284e20000010ca13842000043284e10040010ca13802100043284e00080010ca04080000043281010040010c853000000043214a10000010c852800100043210e00000010c843040000043210c00800010c843000100043210a20000010c842842000043210a10040010c842802100043210a00080010c83400000004320ce10000010c83380200004320ce00040010c83308000004320cc10800010c83304010004320cc01000010c83300210004320cc00080010c824040000043209000040010c823880000043208e10800010c823840100043208e00840010c823800200043205020000010c814040100043204e30000010c813882000043204e20040010c813842100043204e10080010c813802200043201030000010c804080100029280a0000000a0e0200000002830480000000a0c02800000028284a0000000a0a03000000028280a1000000a0a02802000028280a0004000a0813000000028200e00000009d002000000027384800000009ce02800000027380810000009ce020020
  | 15 => 0x44208c010000110823002100044208c0008001108140400000442050000400110813880000044204e108000110813840100044204e008400110813800200044204c300000110813082000044204c200400110813044000044204c108400110813040200044204c010400110813002200044204c000c001108040800000442010100400110804000200044200e300000110803882000044200e200400110803842100044200e100800110803802200044200e000c00110662800000044194c000000110652840000044194a008000110652800100044190e000000110643040000044190c00800011064300010004418ce100000110633800100044188e200000110623840100044188e00080010ce13800000043381000000010cc33000000043308e00000010cc14000000043304e10000010cc13802000043304e00040010cc04040000043301000040010ca43000000043290a10000010ca4280010004328ce00000010ca3304000004328cc00800010ca33000100043289000000010ca23840000043288e00800010ca238001
  | 16 => 0x44288c100000110a23002000044288c000400110a22880000044288a108000110a22840100044288a010000110a22802100044288a000800110a14000000044284e100000110a13802000044284e000400110a13080000044284c108000110a13040100044284c010000110a13002100044284c000800110a040400000442810008000110a04000100044280e200000110a03842000044280e100400110a03804000044280e008400110a03800200044280c300000110a03082000044280c200400110a03044000044280c108400110a03040200044280c018000110a03004100044280c008800110a03000300044218800000011085280000004421481000001108520020000442148000400110843000000044210a100000110842802000044210a00040011083380000004420cc10000011083300200004420cc00040011083288000004420ca10800011083284010004420ca01000011083280210004420ca000800110824000000044208e100000110823802000044208e000400110823080000044208c1080001108230401
  | 17 => 0x4520ca000400114823800000045208c100000114823002000045208c000400114814000000045204e100000114813802000045204e000400114813080000045204c108000114813040100045204c010000114813002100045204c0008001148040400000452010000400114803880000045200e108000114803840100045200e008400114803800200045194a00000011464300000004518ce000000114623840000045188e000400111003000000044388a000000110e13000000044380e000000110e03040000044380c008000110e030001000443108000000110c32800000044308c000000110c22840000044308a008000110c22800100044304e000000110c13040000044304c008000110c130001000443010000000110c03840000044300e008000110c03800100044300c200000110c03042000044300c100400110c03004000044300c008400110c030002000442948000000110a428000000442908100000110a420020000442908000400110a3300000004428ca100000110a3280200004428ca000400110a238000
  | 18 => 0x4530c8000000114c228000000453088100000114c220020000453088000400114c13000000045304a100000114c12802000045304a000400114c03800000045300c100000114c03002000045300c000400114c02880000045300a108000114c02840100045300a010000114c02802100045300a000800114a518000000452908000000114a3280000004528c8100000114a3200200004528c8000400114a23000000045288a100000114a22802000045288a000400114a13800000045284c100000114a13002000045284c000400114a12880000045284a108000114a12840100045284a010000114a12802100045284a000800114a04000000045280e100000114a03802000045280e000400114a03080000045280c108000114a03040100045280c010000114a03002100045280c000800114a028c0000045280a208000114a02880100045280a110000114a02842100045280a100800114a02806000045280a010400114a02802200045280a000c00114852000000045210a00000011483300000004520ca1000001148328020
  | 19 => 0x6318cc10040018c633000200062210a200000120a02800000047380800000011cc12000000047300a00000011ca12800000047280c00000011ca02840000047280a00800011ca02800100047204c00000011c8038000000464008000000118e12000000046380a000000118e020400000463808008000118e020001000463088000000118c128000000463048100000118c120020000463048000400118c03000000046300a100000118c02802000046300a000400118a32000000046288a000000118a13000000046284a100000118a12802000046284a000400118a03800000046280c100000118a03002000046280c000400118a02880000046280a108000118a02840100046280a010000118a02802100046280a000800118832800000046208c000000118813800000046204c100000118813002000046204c000400118804000000046200e100000118803802000046200e000400118623800000045400a000000114e22000000045384a000000114e03000000045380a100000114e02802000045380a000400114c418000
  | 20 => 0x64188e10000019062380010006330ca00000018cc23000000063304e00000018ca42800000063290810000018ca4200010006328cc00000018ca3284000006328ca00800018ca32800100063288e00000018ca23040000063288c00800018ca23000100063284e10000018ca13800100063214a00000018c852040000063214800040018c851880000063214610040018c851800200063210c00000018c842840000063210a00800018c842800100063210820000018c842042000063210810040018c842002100063210800080018c83380000006320cc10000018c83300200006320cc00040018c83288000006320ca10800018c83284010006320ca01000018c83280210006320ca00080018c823840000063208e00040018c823080000063208c10800018c823040100063208c00840018c823000200063204e20000018c813840100063204e00080018c653000000063194a00800018c652800100063190c10000018c643000100063190a20000018c642842000063190a10040018c642802100063190a00080018c6330800
  | 21 => 0x64284a100400190a12804000064284a008400190a128002000642810000000190a03840000064280e008000190a03800100064280c200000190a03042000064280c100400190a03004000064280c008400190a0300020006421860000001908610400000642184000400190852000000064214610000019085180200006421460004001908428000000642108100000190842002000064210800040019083300000006420ca10000019083280200006420ca00040019083208000006420c810800019083204010006420c801000019083200210006420c8000800190823800000064208c100000190823002000064208c000400190822880000064208a108000190822840100064208a010000190822802100064208a000800190813840000064204e000400190813080000064204c108000190813040100064204c008400190813000200064200e200000190803840100064200e000800190652800000064190c000000190642840000064190a00800019064280010006418ce00000019063304000006418cc0080001906330001
  | 22 => 0x652184000000194851800000065210800000019483280000006520c810000019483200200006520c8000400194823000000065208a100000194822802000065208a000400194813800000065204c100000194813002000065204c000400194803840000065200e00040019464280000006518cc0000001946238000000643888000000190e12800000064380c000000190c4180000006430c8000000190c228000000643088100000190c220020000643088000400190c13000000064304a100000190c12802000064304a000400190c03800000064300c100000190c03002000064300c000400190a518000000642944100000190a510001000642908000000190a418400000642906008000190a4180010006428ca000000190a3204000006428c8008000190a32000100064288c000000190a22840000064288a008000190a228001000642888200000190a220420000642888100400190a220040000642888008400190a22000200064284e000000190a13040000064284c008000190a13000100064284a200000190a128420
  | 23 => 0x8320ca00040020c83208000008320c810800020c83204010008320c801000020c83200210008320c800080020c823040000083208c00040020c822880000083208a10800020c822840100083208a00840020c822800200083204c20000020c813040100083204c00080019ca028000000663808000000198c12000000066300a000000198a22000000066284a000000198a03000000066280a100000198a02802000066280a000400198832000000066208a000000198813000000066200e000000194e12000000065380a000000194c318000000653088000000194c128000000653048100000194c120020000653048000400194c03000000065300a100000194c02802000065300a000400194a510000000652906000000194a32000000065288a000000194a220400000652888008000194a22000100065284c000000194a12840000065284a008000194a12800100065280e000000194a03040000065280c008000194a03000100065280a200000194a02842000065280a100400194a02804000065280a008400194a028002
  | 24 => 0x84300c000000210a510000000842942100000210a508001000842906000000210a410400000842904008000210a4100010008428c8000000210a3184000008428c6008000210a31800100084288a000000210a220400000842888008000210a22000100084284c000000210a12840000084284a008000210a12800100084280e000000210a03040000084280c008000210a03000100084210800000021083280000008420c810000021083200200008420c8000400210823000000084208a100000210822802000084208a000400210813040000084204c00040020cc4180000008330c800000020cc22800000083304c00000020ca51800000083294410000020ca51000100083290800000020ca41840000083290600800020ca4180010008328ca00000020ca3204000008328c800800020ca32000100083288c00000020ca22840000083288a00800020ca22800100083284c10000020ca13000100083280e10000020ca03800100083210a00000020c842002000083210800040020c83300000008320ca10000020c8328020
  | 25 => 0x404280e010401010a03802200404280c400001010a030c2000404280c300401010a03084000404280c208401010a03080200404280c118001010a03044100404280c108801010a03040300404280c020001010a03006100404280c010801010a03002300404280a120001010a0280a000404280a02040100d0040000000a52886000000294a120000000a5280a000000290c500000000a43102000000290c310000000a43086000000290c120000000a4300a000000290a318000000a42888000000290a218400000a42886008000290a218001000a4284a000000290a120400000a42848008000290a120001000a4280c000000290a028400000a4280a008000290a028001000a328c800000028ca22800000086280a000000214c218000000853048000000214c028000000852942000000214a4100000008528c6000000214a22000000085284a000000214a03000000085280a100000214a02802000085280a000400214832000000085208a0000002148130000000843104000000210c318000000843088000000210c128000
  | 26 => 0x404304c108001010c13040100404304c010001010c13002100404304c000801010c048000004043010100001010c040020004043010000401010c03880000404300e108001010c03840100404300e010001010c03802100404300e000801010c030c0000404300c208001010c03080100404300c110001010c03042100404300c100801010c03006000404300c010401010c03002200404300c000c01010c02808000404290c000001010a3380000040428cc100001010a3300200040428cc000401010a23840000404288e008001010a23800100404288c200001010a23042000404288c100401010a23004000404288c008401010a23000200404284e200001010a13842000404284e100401010a13804000404284e008401010a13800200404284c300001010a13082000404284c200401010a13044000404284c108401010a13040200404284c018001010a13004100404284c008801010a13000300404284a020001010a038c0000404280e208001010a03880100404280e110001010a03842100404280e100801010a038060
  | 27 => 0x405284a208001014a12880100405284a108401014a128402004052812000001014a040400004052810000401014a03880000405280e108001014a03840100405280e008401014a03800200405280c300001014a03082000405280c200401014a03044000405280c108401014a03040200405280c008801014a03000300405280a400001014a028c2000405280a300401014a02884000405280a208401014a02880200405280a118001014a02844100405280a108801014a02840300405280a010801014a02802300405280a001001011203000000404404c000001011003800000404400c100001011003002000404400c000401010e23000000404384e000001010e13040000404384c008001010e130001004043810000001010e03840000404380e008001010e03800100404380c200001010e03042000404380c100401010e03004000404380c008401010e0300020040430cc000001010c23800000404308c100001010c23002000404308c000401010c14000000404304e100001010c13802000404304e000401010c130800
  | 28 => 0x4063008008801018c02000300405480a000001015012800000405400c000001015002840000405400a008001015002800100405388a000001014e13000000405384a100001014e12802000405384a000401014e03800000405380c100001014e03002000405380c000401014e02880000405380a108001014e02840100405380a010001014e02802100405380a000801014c32800000405308c000001014c22840000405308a008001014c22800100405304e000001014c13040000405304c008001014c13000100405304a200001014c12842000405304a100401014c12804000405304a008401014c128002004053010000001014c03840000405300e008001014c03800100405300c200001014c03042000405300c100401014c03004000405300c008401014c03000200405300a300001014c02882000405300a200401014c02844000405300a108401014c02840200405300a018001014c02804100405300a008801014c028003004053008020001014a22880000405284e100001014a13080000405284c100401014a128c00
  | 29 => 0x424204c100801090813002200424204c000c01090812802300424200e300001090803880100424200e100801090803100000424200c3080010908030c0100424200c208401090803080200424200c108801090803040300424200c008c01090803000400423384e00000108ce03802000423308e00000108cc13840000423304e000401021001800000407400800000101ce02800000407380810000101ce020001004064808000001019012000000406400a00000101900204000040640080080010190020001004063888000001018e128000004063848100001018e120020004063848000401018e03000000406380a100001018e02802000406380a000401018e020800004063808108001018e020401004063808010001018e020021004063808000801018c128400004063048200001018c12040100406300e000001018c03040000406300c000401018c02880000406300a108001018c02840100406300a008401018c028002004063008300001018c020820004063008200401018c020440004063008108401018c020402
  | 30 => 0x424284c108001090a13040100424284c010001090a13002100424284c000801090a12882000424284a110001090a12842100424284a018001090a12804100424284a008801090a040400004242810000401090a03880000424280e108001090a03840100424280e010001090a03802100424280e000801090a030c0000424280c208001090a03080100424280c110001090a03042100424280c100801090a03006000424280c010401090a03002200424280c000c01090a02884000424280a118001090a02844100424280a020001090a02806100424280a010801090852800000424210c000001090842840000424210a00800109084280010042420ce00000109083304000042420cc00800109083300010042420ca10040109083280210042420ca000801090823840000424208e000401090823080000424208c108001090823040100424208c008401090823000200424208a100801090822802200424208a000c01090813880000424204e100401090813800200424204c300001090813082000424204c2004010908130421
  | 31 => 0x425200c300001094803082000425200c200401094803044000425200c108401094803040200425200c010401094803002200425200c000c01094802800400424400c000001090e22800000424384c000001090e12802000424380e000001090e03040000424380c008001090e03000100424380a010001090c32800000424308c000001090c22840000424308a008001090c22800100424304e000001090c13040000424304c008001090c13000100424304a108001090c12804000424304a008401090c04000000424300e100001090c03802000424300e000401090c03080000424300c108001090c03040100424300c010001090c03002100424300c000801090c02844000424300a018001090c02804100424290a000001090a3300000042428ca100001090a3280200042428ca000401090a23800000424288c100001090a23002000424288c000401090a22880000424288a108001090a22840100424288a010001090a22802100424288a000801090a14000000424284e100001090a13802000424284e000401090a130800
  | 32 => 0x4252908000001094a3280000042528c8000401094a23000000425288a100001094a22802000425288a000401094a22000200425284e000001094a13040000425284c008001094a13000100425284a200001094a12842000425284a100401094a12804000425284a008401094a128002004252810000001094a03840000425280e008001094a03800100425280c200001094a03042000425280c100401094a03004000425280c008401094a03000200425280a300001094a02882000425280a200401094a02844000425280a108401094a02840200425280a018001094a02804100425280a008801094a02800300425210a00000109483300000042520ca000401094823800000425208c100001094823002000425208c0004010948228002004252050000001094813840000425204e008001094813800100425204c200001094813042000425204c100401094813004000425204c008401094813000200425204a000c010948040400004252010000401094803880000425200e108001094803840100425200e0084010948038002
  | 33 => 0x426288a000001098a13000000426284a100001098a12802000426284a000401098a03800000426280c100001098a03002000426280c000401098a02880000426280a108001098a02840100426280a010001098a02802100426280a000801098823000000426204e000001098813040000426204c0080010988130001004262010000001098803840000426200e008001098803800100426200c200001098803042000426200c100401098803004000426200c008401098803000200425400a000001094e22000000425384a000001094e12002000425380c000001094e02840000425380a008001094e028001004253808010001094c32000000425308a000001094c220400004253088008001094c22000100425304c000001094c12840000425304a008001094c128001004253048108001094c120040004253048008401094c03800000425300c100001094c03002000425300c000401094c02880000425300a108001094c02840100425300a010001094c02802100425300a000801094c020440004253008018001094c020041
  | 34 => 0x443204c30000110c813082000443204c20040110c813042100443204c10080110c813002200443204c000c0110c8038c0000443200e20040110c653000000443194a10000110c652802000443194a00040110c652000200443190c10000110c643000100443190a10040110c642802100443190a00080110c63308000044318cc10040110c63300020044318ca000c0110c62304020042830080000010a0a02800000428200c00000109ce02000000427304800000109cc02800000427300810000109cc02002000427300800040109ca12800000427280c00000109ca02840000427280a00800109ca02800100427204c00000109c803800000427200c10000109c803002000427200c0004010990020000004263848000001098e028000004263808100001098e020020004263808000401098c22000000426304a000001098c120400004263048008001098c12000100426300c000001098c02840000426300a008001098c028001004263008200001098c020420004263008100401098c020040004263008008401098c020002
  | 35 => 0x44418cc100001110633000100444188c00080110ce13000000443380e00000110cc23000000443308a00800110cc13800000443304c10000110cc13002000443304c00040110cc03840000443300e00040110ca3300000044328ca10000110ca3280200044328ca00040110ca23800000443288c10000110ca23002000443288c00040110ca22842000443288a01000110ca22802100443284e10000110ca13800100443284c20000110ca13042000443284c10040110ca13002100443284c00080110ca03880000443280e10040110c843000000443210a10000110c842802000443210a00040110c842080000443210810040110c84200020044320ce00000110c83304000044320cc00800110c83300010044320ca20000110c83284200044320ca10040110c83280400044320ca00840110c832800200443208e10000110c823800100443208c20000110c823042000443208c10040110c823002100443208c00080110c822882000443208a11000110c822842100443208a01040110c822802200443204e20000110c8138401
  | 36 => 0x444280e100001110a03802000444280e000401110a03080000444280c108001110a03040100444280c010001110a03002100444280c000801110a028c0000444280a208001110a02880100444280a110001110a02842100444280a100801110a02806000444280a010401110a02802200444280a000c01110852000000444210a000001110842040000444210800800111084200010044420cc00000111083284000044420ca00800111083280010044420c8000801110823800000444208c100001110823002000444208c000401110822880000444208a108001110822840100444208a010001110822802100444208a000801110813840000444204e000401110813080000444204c108001110813040100444204c008401110813000200444204a100801110812802200444204a000c01110803880000444200e100401110803800200444200c300001110803082000444200c200401110803042100444200c100801110803002200444200c000c011108028004004441988000001110652800000444190c0000011106428001
  | 37 => 0x445204c008001114813000100445204a000801114803840000445200e000401114803080000445200c108001114803040100445200c00840111480300020044518cc0000011110028000004443888000001110e12800000444380c000001110e02840000444380a008001110e0280010044430c8000001110c228000004443088100001110c220020004443088000401110c13000000444304a100001110c12802000444304a000401110c12004000444300e000001110c03040000444300c008001110c03000100444300a200001110c02842000444300a100401110c02804000444300a008401110c028002004442908000001110a4180010044428ca000001110a3204000044428c8008001110a32000100444288c000001110a22840000444288a008001110a228001004442888200001110a220420004442888100401110a220040004442888008401110a22000200444284e000001110a13040000444284c008001110a13000100444284a200001110a12842000444284a100401110a12804000444284a008401110a128002
  | 38 => 0x4463008008001118c020001004462888000001118a12800000446280c000001118a02840000446280a008001118a02800100446208a000001118813000000446200e000001118803040000446200c0080011188030001004454008000001114e12000000445380a000001114e020400004453808008001114e0200010044530c6000001114c22000000445304a000001114c120400004453048008001114c12000100445300c000001114c02840000445300a008001114c028001004453008200001114c020420004453008100401114c020040004453008008401114c0200020044528c8000001114a228000004452888100001114a220020004452888000401114a13000000445284a100001114a12802000445284a000401114a12000200445280e000001114a03040000445280c008001114a03000100445280a200001114a02842000445280a100401114a02804000445280a008401114a028002004452108000001114832800000445208c000001114822840000445208a008001114822800100445204e0000011148130400
  | 39 => 0x463190810040118c642002100463190800080118c64180030046318cc00040118c63288000046318ca10040118c63280210046318ca00080118c632000300463188c10040118c623000200463188a000c0118c61300030046311c800000118c47184000046311c600040118c47104010046311c400080118c47084020046311c2000c0118c47004030046311c000100118c462800000463118810000118c462002000463118800040118c461880000463118610800118c461840100463118600840118c461800200463118410080118c4610022004631184000c0118c460800400463114a10000118c452800100463114810040118c452002100463114800080118c451800300463110a00080118c26180030046221062004011888418402004622106000c0118883288000046220ca10040118883280020046220c820800118883204210046220c8008801188651800300462190810080118864200220046218ca20040111cc02000000447280a00000111c8030000004463808000001118c12000000446300a000001118c020400
  | 40 => 0x463214400080118c842800000463210810000118c842002000463210800040118c841880000463210610800118c841840100463210600840118c84180020046320cc00000118c83284000046320ca00800118c83280010046320c820000118c83204200046320c810040118c83200400046320c800840118c83200020046320c6000c0118c823040000463208c00040118c822880000463208a10800118c822840100463208a00840118c822800200463208810080118c8220022004632088000c0118c813080000463204c10040118c813000200463204a20040118c812842100463204a10080118c812802200463204a000c0118c8030c0000463200c20040118c803040200463200c000c0118c662000000463198610000118c661800100463198420000118c661040100463198400080118c660800300463194a00000118c652040000463194800800118c652000100463194620000118c651842000463194610040118c651802100463194600080118c651000300463190a10000118c642800100463190820000118c6420420
  | 41 => 0x46409c610000119027180200046409c600040119027104010046409c400840119027100020046409c210080119027080220046409c2000c0119027004030046409c0008c01190270000400463388800000118ce12800000463380c00000118cc3200000046330c610000118cc31800100463308a00000118cc22040000463308800800118cc22000100463304c00000118cc12840000463304a00800118cc12800100463300c10000118cc03000100463290800000118ca41840000463290600040118ca3280000046328c810000118ca3200200046328c800040118ca3188000046328c610800118ca3184010046328c600840118ca31800200463288c00000118ca22840000463288a00800118ca22800100463288820000118ca22042000463288810040118ca22004000463288800840118ca22000200463284c10000118ca13000100463284a20000118ca12842000463284a10040118ca12802100463284a00080118ca03080000463280c10040118ca03000200463214800000118c851840000463214600040118c8510401
  | 42 => 0x464280a010001190a02802100464280a00080119085180000046421440004011908420000004642106100001190841802000464210600040119083280000046420c810000119083200200046420c8000401190823000000464208a100001190822802000464208a000401190822000200464204c100001190813000100464204a100401190812802100464204a000801190803080000464200c1004011908030002004641986000001190661040000464198400800119066100010046419480000011906518400004641946008001190651800100464190a000001190642040000464190800800119064200010046418cc00000119063284000046418ca008001190632800100464188c10000119062300010046411c600000119047104000046411c400800119047100010046411c210040119047080020046411c0000c0119046200000046411861000011904618020004641186000401190461000200464114a000001190452000100464110c0000011902818000004640a040004011902808002004640a00000c011902720000
  | 43 => 0x465280a100001194a02802000465280a00040119484180000046520c8000001194822800000465204c000001194812800100465200c10000119480300010046519840000011946518000004651908000001194632800000465188c00000119447100000046511c20004011944618000004650a040000011942808001004650a0000080119427180000046509c400040119427080020046509c0000c01190e218000004643848000001190e0280000046430c6000001190c220000004643086100001190c218020004643086000401190c128000004643048100001190c120020004643048000401190c03000000464300a100001190c02802000464300a000401190a4180000046428c8000001190a3184000046428c6008001190a31800100464288a000001190a220400004642888008001190a22000100464284c000001190a12840000464284a008001190a128001004642848100401190a120021004642848000801190a03800000464280c100001190a03002000464280c000401190a02880000464280a108001190a028401
  | 44 => 0x483194400080120c642040000483190800040120c641840100483190600840120c64180020048318ca00040120c63204010048318c800840120c632000200483188a10040120c622800200483120000080120c47180000048311c410000120c47100010048311c210040120c47080210048311c200080120c47004020048311c000880120c470000300483118800000120c461840000483118600800120c461800100483118410040120c461002100483118400080120c460800300483114810000120c4520001004831146000801208a3204000048228c8000401208842000100482210610040120884180020048220c820000120883204010048220c8000801208822840100482208a000801208642000200482188a000c0119c2800000004663008000001198a02800000466200c0000011982808000004660a00000401194e118000004653808000001194c218000004653048000001194c028000004653008100001194c020020004653008000401194a318000004652888000001194a128000004652848000401194a030000
  | 45 => 0x483288810000120ca22002000483288800040120ca21840100483288600840120ca21800200483284a10000120ca12800100483284820000120ca12042000483284810040120ca12002100483284800080120ca03040000483280c00040120ca02842000483280a00840120c851800000483214410000120c851000100483214200080120c842000000483210610000120c841802000483210600040120c841040100483210400840120c84100020048320ca00000120c83204000048320c800800120c83200010048320c620000120c83184200048320c610040120c83180400048320c600840120c831800200483208a10000120c822800100483208820000120c822042000483208810040120c822002100483208800080120c812880000483204a10040120c812800200483200c10040120c80300020048319c010040120c670000200483198600000120c661040000483198400040120c660840100483198200840120c660800200483194800000120c651840000483194600800120c651800100483194410040120c6510021
  | 46 => 0x4841142000c01210450000400484110a000001210442040000484110800800121044200010048411060008012102808001004840a001004012102800021004840a0000080121027080210048409c200080121027008010048409c011000121027004210048409c010080121027000410048409c000880121027000030048409840008012102608421004840982100801210260804100484098200880121026080030048409803004012102600840004840980208401210260080200484098011800121026004410048409801088012102600403004840980020001210260006100484098001080121026000230048409800010012102510022004840944000c012102508403004840942008c012102508004004840940101001210250002400484094000140120ce1200000048330c600000120cc22000000483308600040120cc12800000483304810000120cc12002000483304800040120ca41800000483290410000120ca4100010048328c800000120ca3184000048328c600800120ca3180010048328c400080120ca228000
  | 47 => 0x48419802000012106600420004841980100401210660002100484198000080121065180000048419441000012106510020004841944000401210650840100484194200840121065080020048419080000012106418400004841906008001210641800100484190400080121063280000048418c810000121063200200048418c8000401210622800100484120200000121048000010048411c400000121047084000048411c200800121047080010048411c020000121047004200048411c010040121047000210048411c0000801210461800000484118410000121046100200048411840004012104608800004841182108001210460840100484118201000121046080210048411820008012104600c000048411802080012104600801004841180110001210460042100484118010080121046000410048411800088012104600003004841148000001210451840000484114600800121045180010048411442000012104510420004841144100401210451004000484114400840121045100020048411421008012104508022
  | 48 => 0x48509802080012142600801004850980110001214260042100485098010080121426000600048509800104012142600022004850980000c0121425200000048509460004012142510002004850942000c012142500004004843808000001210c310000004843086000001210c12000000484300a000001210c020400004843008008001210c020001004842942000001210a4100000048428c6000001210a220000004842886000401210a128000004842848100001210a120020004842848000401210a03000000484280a100001210a02802000484280a0004012108608000004842180100001210860000100484214400000121085084000048421420080012108508001004842106000001210841040000484210400800121084100010048420c800000121083184000048420c6008001210831800100484208a0000012108220400004842088008001210822000100484204a100001210812800100484200c00040121067080000048419c0100001210670000100484198400000121066084000048419820080012106608001
  | 49 => 0x4853008000001214a12000000485280a000001214860000000485214200000121484100000048520c6000001214822000000485204a0000012146700000004851982000001214660040000485198000800121466000010048519440000012146508001004851906000001214632000000485120000000121447080000048511c010000121447000200048511c0000401214461000000485118210000121446080200048511820004012144600800004851180108001214460040100485118001000121446000210048511800008012144518000004851144100001214451002000485114400040121445080020048511080000012142808000004850a001000012142800020004850a0000040121427100000048509c210000121427080200048509c200040121427008000048509c010800121427004010048509c001000121427000210048509c0000801214261800000485098410000121426100200048509840004012142608800004850982108001214260840100485098201000121426080210048509820008012142600c00
  | 50 => 0x4a411080000012904418001004a3304800000128ca410000004a328c600000128ca220000004a3288600040128ca120400004a3284800040128ca028400004a3280a00040128c8510000004a3210600000128c8410001004a320c800000128c8318400004a320c600800128c8318001004a3208810000128c8220001004a319c000040128c6610000004a3198200040128c6518000004a3194400040128c6418001004a318c800040128c4710000004a311c210000128c4708020004a311c200040128c4700002004a3118600000128c4610001004a22106000401220260000000487118000000121c270000000487098200000121c260040000487098000800121c260000100486198000000121847000000048611820000012184600400004861180008001218460000100486114400000121828000000048609c200000121827004000048609c0008001218270000100486098400000121826084000048609820080012182608001004860980200001218260042000486098010040121826000400048609800084012182600002
  | 51 => 0x4a509401100012942500421004a509401008012942500060004a509400104012942500022004a50940000c012942410002004a50902000c012942400004004a43008000001290a500000004a42902000001290a310000004a42886000001290a120000004a4280a0000012908600000004a421420000012908500001004a421040000012908408001004a420c60000012908310001004a420880000012906700000004a419820000012906600400004a419800080012906600001004a419440000012906508400004a419420080012906508001004a419400008012906418000004a419041000012906410020004a419040004012906320000004a418c60004012904800000004a411c20000012904700400004a411c00080012904700001004a411840000012904608400004a411820080012904608001004a411802000012904600420004a411801004012904600040004a411800084012904600002004a411460000012904510400004a411440080012904510001004a411421004012904508021004a411420008012904500003
  | 52 => 0x4a619400000012984600000004a611420000012984500400004a611400080012984500001004a611040000012982700000004a609820000012982600400004a609800080012982600001004a609440000012982508400004a609420080012982508001004a609402000012982500420004a609401004012982500040004a609400084012982500002004a521400000012948408000004a519800000012946508000004a519401000012946500020004a519400004012946410000004a519020004012946318000004a511c00000012944608000004a511801000012944600020004a511800004012944510000004a511421000012944508020004a511420004012944500800004a511401080012944500401004a511400100012944500021004a511400008012944418000004a511041000012944410020004a511040004012944408002004a50a000000012942700020004a509c00004012942608001004a509801080012942600401004a509800100012942600021004a509800008012942508021004a509420008012942500801
  | 53 => 0x804280c100802010a03006000804280c010402010a03002200804280a210002010a02846000804280a110402010a02808000804280a018402010a028042004e709000000013984400000004e511400000013904600000004c8090000000131c4400000004c7094000000131c2408000004c7090010000131c2400020004c709000004013186400000004c611400000013184408000004c611001000013184400020004c611000004013182600000004c609400080013182500001004c609020004013182400420004c609001004013182400040004c609000084013182400002004c519400000013146408000004c511800000013144508000004c511401000013144500020004c511400004013144410000004c511020004013106600000004c419420000013106410000004c411c00000013104608000004c411801000013104600020004c411800004013104510000004c4114200040130c8318000004c311c20000012a02500000004a7114000000129c2600000004a7094200000129c2500400004a7094000800129c2500001
  | 54 => 0x805284a100402014a04000000805280e100002014a03800100805280c200002014a03042000805280c100402014a03002100805280c000802014a028c0000805280a208002014a02880100805280a110002014a02842100805280a100802014a02802200805280a000c02014a02004200804400c000002010e13000000804380e000002010e03040000804380c008002010e03000100804380a010002010c23000000804304e000002010c13040000804304c008002010c13000100804304a010002010c04000000804300e100002010c03802000804300e000402010c03080000804300c108002010c03040100804300c010002010c03002100804300c000802010c02844000804300a018002010c028041008043008020002010a33000000804288c100002010a23002000804288c000402010a22804000804284c200002010a13042000804284c100402010a13004000804284c008402010a13000200804284a110002010a12806000804284a010402010a030c0000804280c208002010a03080100804280c110002010a030421
  | 55 => 0x824208a008402090822800200824204c200002090813040100824204c000802090812880100824204a108402090812840200824204a008802090812800300824200c300002090803080100824200c100802090802880200824200a108802090802840300824200a008c02090802800400823380c00800208cc1280400080738080000020190020000008063848000002018e028000008063808100002018e020020008063808000402018c12040000806300c000002018c02840000806300a000402018c020800008063008108002018c020401008063008008402018c02000200805400a000002014e12800000805380c000002014e02840000805380a008002014e028001008053808010002014c22800000805304c000002014c12840000805304a008002014c128001008053048010002014c03800000805300c100002014c03002000805300c000402014c02880000805300a108002014c02840100805300a010002014c02802100805300a000802014c020440008053008018002014c02004100805284c100002014a128800
  | 56 => 0x8243088008002090c13000000824304a100002090c12802000824304a000402090c12004000824300e000002090c03040000824300c008002090c03000100824300a200002090c02842000824300a100402090c02804000824300a008402090c028002008243008110002090c020060008243008010402090a3280000082428c8008002090a23000000824288a100002090a22802000824288a000402090a22002100824284e000002090a13040000824284c008002090a13000100824284a200002090a12842000824284a100402090a12804000824284a008402090a128002008242848010402090a03840000824280e000402090a03080000824280c108002090a03040100824280c010002090a03002100824280c000802090a028c0000824280a208002090a02880100824280a110002090a02842100824280a100802090a02806000824280a010402090a02802200824280a000c02090a02004200824210a00000209083300000082420ca10000209083280200082420ca000402090823040000824208c0004020908228401
  | 57 => 0x825300c000002094c02840000825300a008002094c028001008253008200002094c020420008253008100402094c020040008253008008402094c0200020082528c8000002094a228000008252888000402094a13000000825284a100002094a12802000825284a000402094a120401008252848008402094a12000200825280e000002094a03040000825280c008002094a03000100825280a200002094a02842000825280a100402094a02804000825280a008402094a028002008252808100802094a020022008252808000c02094832800000825208c000002094822800100825204e000002094813040000825204c008002094813000100825204a100402094812802100825204a000802094812000300825200e100002094803800100825200c200002094803042000825200c100402094803002100825200c000802094802840200825200a0088020948028003008252008001002094602800400824400a000002090e12800000824380c000002090e02840000824380a008002090e028001008243808010002090c228000
  | 58 => 0x843208c10000210c823000100843208a20000210c822842000843208a10040210c822802100843208a00080210c822002200843204c20000210c813040100843204a20040210c812842100843204a10080210c812802200843204a000c0210c8030c0000843200c20040210c802842200843194a00000210c642840000843190a00040210c6420002008431906000c0210c63284010084318ca00080210c632000300843188a10080210c622800300843184a100c0210c612800400827300800000209ca02800000827200c000002098e020000008263048000002098c028000008263008100002098c020020008263008000402098a128000008262848000402098a03000000826280a100002098a02802000826280a000402098a02000200826204c000002098812800100826200e000002098803040000826200c008002098803000100826200a0008020950020000008253848000002094e028000008253808100002094e020020008253808000402094c22000000825304a000002094c120400008253048008002094c120001
  | 59 => 0x844208c000002110822840000844208a0080021108228001008442088000802110813040000844204c000402110812840100844204a0084021108128002008442048000c02110803080000844200c100402110803000200844200a100802110802802200844200a000c0211064280000084418ca000402110622800200844184a000c02110602800400843384a00000210ce03000000843380a00800210cc22800000843304c00000210cc12840000843304a00800210cc12800100843304801000210cc03040000843300c00040210cc02842000843300a00840210ca32800000843288c00000210ca22840000843288a00800210ca22800100843288810800210ca22004000843288800840210ca13040000843284c00040210ca12880000843284a10800210ca12840100843284a00840210ca12800200843284801040210ca03080000843280c10040210ca02882000843280a10840210ca02802200843210a00000210c83300000084320ca10000210c83280200084320ca00040210c83204010084320c800840210c8320002
  | 60 => 0x846280a0000021188030000008453846000002114e020000008453048000002114c028000008453008100002114c020020008453008000402114a22000000845284a000002114a12000100845280c000002114a02840000845280a008002114a028001008452808000802114822800000845204c000002114812800100845200c100002114803000100845200a000802110e12000000844380a000002110e020020008443088000002110c128000008443048100002110c120020008443048000402110c03000000844300a100002110c02802000844300a000402110c020420008443008010002110c0200210084428c8000002110a31800100844288a000002110a220400008442888008002110a22000100844284c000002110a12840000844284a008002110a128001008442848100402110a120021008442848000802110a03040000844280c008002110a03000100844280a200002110a02842000844280a100402110a02804000844280a008402110a02800200844280800880211084200000084420ca0000021108320001
  | 61 => 0x863194410040218c651002100863194400080218c650800300863190810000218c642000100863190610040218c641802100863190600080218c64100030086318ca00040218c63204010086318c800840218c63200020086318c6000c0218c631000400863188a10040218c6228002008631888000c0218c621800400863184a000c0218c612000400863180a00100218c461000200863118210080218c4608022008631182000c0218c4600403008631180008c0218c460000400863114400880218c4510003008631142100c0218c450802300863114200100218c4500024008631106000c0218c44100040086310c600100218c4310005008622888200002188a220401008622888000802188a21842100862288600880218883208000086220c810040218883200020086220c610080218883180220086220c6000c0218882208010086220881008021888220003008622086008c021886420002008621906000c0218864100040086218c810080218863200030086218c60010021886220403008621888001002118c020000
  | 62 => 0x863308600040218cc12800000863304810000218cc12002000863304800040218cc11802100863300a10000218cc02800100863300810800218cc0200210086328c800000218ca3184000086328c600800218ca3180010086328c400080218ca22800000863288810000218ca22002000863288800040218ca21840100863288600840218ca21800200863284a10000218ca12800100863284820000218ca12042000863284810040218ca12002100863284800080218ca02880000863280a10040218ca02800200863280800880218c842000000863210610000218c841802000863210600040218c84100020086320ca00000218c83204000086320c800800218c83200010086320c610040218c83180210086320c600080218c831000300863208a10000218c822800100863208810040218c822002100863208800080218c821800300863204a20000218c812840100863204a00080218c812040200863204800880218c812000300863200a10080218c802800300863194800000218c651840000863194600800218c6518001
  | 63 => 0x8822048000c022086320002008821888000c022086128003008821848001002194c020000008652848000002194a02800000865204a0000021944708000008643846000002190e020000008643086000002190c120000008643046000402190c028000008643008100002190c020020008643008000402190a318000008642888000002190a21800100864284a000002190a120400008642848008002190a12000100864280c000002190a02840000864280a008002190a028001008642808000802190851000000864210600000219083200000086420c60004021908228000008642088000402190812840000864204a000402190812000200864200a0008021906610000008641946000002190651000100864190800000219064180010086418ca000002190632000100864188a0004021904710000008641186000002190461000100864118200080219046000030086411480000021904518001008641144000802190450800300863384800000218ce02800000863380800800218cc22000000863308610000218cc218020
  | 64 => 0x8841180008402210460000200884114200840221045080020088411401008022104500022008841140000c022104410002008841102000c02210440000400883380800000220cc21800000883304800000220cc11800100883300810000220cc0200010088328c600000220ca31000100883288800000220ca21840000883288600800220ca21800100883284810000220ca12000100883284600080220ca02840000883280a00040220ca02000200883214200040220c841800000883210400040220c83200000088320c610000220c83180200088320c600040220c831000200883208810000220c822000100883208600080220c812000200883200a00080220c660800100883198000080220c651800000883194400040220c650800200883190600040220c64100020088318c800040220c631800200883188800080220c6128002008823048100002208a310002008822886100402208a218002008822848200002208a12040100882284800080220883180020088220881004022088220002008822086000c022088120402
  | 65 => 0xc042848010403010a02882000c04280a110003010a02842100c04280a018003010a02804100c04280a008803010a02044100c042808018403010a020042008c611000000022984500000008a519400000022946408000008a511800000022944500020008a511400004022944408001008a511000008022906600000008a419420000022906500001008a4190400000228ca218000008a320c6000002288a218001008a22048000802218460000000885198000000221465080000088511c00000022144608000008851180100002214460002000885118000040221445100000088511420004022144500002008843008000002210a218000008842848000002210a02800000884214200000221084100000088420c600000221082200000088419820000022106600400008841980000402210651000000884194210000221065080200088419420004022106500002008841906000002210641000100884190200080221063200000088418c6000402210470000100884118200040221046004200088411801004022104600040
  | 66 => 0xc242808008803090832800000c2420c8000403090822840000c24208a000403090822000200c24204a100403090812800200c242048008803090802880100c24200a100803090802042200c242008008c0308ce02802000c23380801000308cc12004000c23300811000308cc02004100c063808000003018c02800000c063008100003018c02000100c05380a000003014e02002000c05304a000003014c12002000c05300c000003014c02840000c05300a008003014c02800100c053008108003014c02004000c053008008403014a12840000c05280e000003014a03040000c05280c000403014a02880000c05280a108003014a02840100c05280a008403014a02800200c052808108403014a02002200c04380c000003010e02802000c043808010003010c13000000c04304a008003010c12004000c04300e000003010c03040000c04300c008003010c03000100c04300a108003010c02804000c04300a008403010c02044000c043008018003010c02004100c04288a008003010a12842000c04284a010003010a128021
  | 67 => 0xc262808000403098803000000c26200a000403098802000200c253808000003094c12000000c25300a000003094c02040000c253008008003094c02000100c252888000003094a12800000c252848000403094a03000000c25280a100003094a02802000c25280a000403094a02040100c252808008403094a02000200c25208a000003094813000000c25204a000403094812000200c25200c100003094803000100c25200a100403094802802100c25200a000803094802040200c252008008803094802000300c251848000c03094602000400c24380a000003090e02002000c24304a000003090c12002000c24300c000003090c02840000c24300a008003090c02800100c243008108003090c02004000c243008008403090a22800000c242888100003090a22002000c242888000403090a13000000c24284a100003090a12802000c24284a000403090a12002100c24280c100003090a03000100c24280a200003090a02842000c24280a100403090a02804000c24280a008403090a02800200c242808108403090a020041
  | 68 => 0xc442008008803110802000300c441888000803110621800300c441848000c03110611800400c44180800100310ce02800000c43380800800310cc12800000c43304810000310cc12002000c43304800040310cc11802100c43300a10000310cc02800100c43300810800310cc02002100c43288a00000310ca22040000c43288800800310ca22000100c43288600840310ca12840000c43284a00040310ca12080000c43284810800310ca12040100c43284800840310ca12000200c43284600880310ca02880000c43280a10040310ca02042100c43280800880310c832800000c4320c810000310c832002000c4320c800040310c822840000c43208a00040310c822040100c43208800840310c822000200c43208600880310c812880000c43204a10040310c812040200c43204800880310c812000300c432046008c0310c802880100c43200810880310c642000100c4318c800080310c631800300c43188810080310c622000300c431886008c0310c612040300c43184800100310c611802400c263008000003098a028000
  | 69 => 0xc63208810000318c822000100c63208600080318c821000300c63204810040318c812000200c632046000c0318c802040200c632008000c0318c641000200c631902000c0318c631000300c6318c200100318c621800300c63188400100318c611800400c631808001003188a12080000c622086100803188821800300c622084008c03188812080100c622048100803188811802300c453008000003114a12000000c45280a000003114a02000100c45204a000003114802800100c452008000803110e11800000c443808000003110c21800000c443048000003110c11800100c44300a000003110c02040000c443008008003110c02000100c442888000003110a21800100c44284a000003110a12040000c442848008003110a12000100c442846000803110a02840000c44280a008003110a02800100c442808100403110a02002100c442808000803110832000000c44208a000003110822000100c442086000803110812840000c44204a000403110812000200c442046000c03110802840100c44200a0008031108020402
  | 70 => 0x10242808000804090a018022010242088000404090812040101024204800080409081180220102420081008040908018023010233006010404018c02000001005300a000004014c02002001005280c000004014a02840001005280a000404014a02002101004300c000004010c028020010043008010004010a02004100ca12046000c03210650000100c841902000403210640000200c83304600000320ca21800000c83284600040320ca02000100c8320c600000320c821800100c83204600080320c802000200c822884000803208a11800200c822808100403208821800200c822084000c03208811800300c822008100803208802000300c643008000003190a12000000c64280a000003190a02000100c642088000003190812000100c64200800080318ce02000000c63304800000318cc11800100c63300810000318cc02000100c63288800000318ca21800100c63288400080318ca12040000c63284800040318ca11800200c63280810040318ca02000200c6320c800000318c831800100c6320c400080318c8308003
  | 71 => 0x10a12802001004280a010403010822844000804208a01000301063300600040418ca11800101063284400080418ca01800201063208400080418c8208003010632044000c0418c8018003010622844100804110e018000010443008000004110c018001010442848000004110a118001010442808000404110a0180020104420480004041108118002010442008000804110801800301043300810000410cc02000101043300600840410ca12040001043284800040410ca11840101043284600840410ca02040101043280600880410c822000101043204810040410c811840201043204600880410c8110023010253008000004094a12000001025280a000004094a02000101025204a00000409481200010102520460008040948028001010252008000804090e020000010243806008004090c12000001024300a000004090c020400010243008008004090c020001010243006008404090a22000001024284a000004090a120400010242848008004090a12000101024280a100004090a028001010242808100404090a020021
  | 72 => 0x8424200c300021090803082008424200c200421090803044008424200c108421090803040208424200c008821090802900008424200a3080210908028c0108424200a210021090802882108424200a200821090802844108424200a108821090802804208423304e00002108cc03840008423288e00002108ca13840008423280e20002108c83380000842320cc10002108c823840008423208c20002108c823042008423208c01002108c813880008423204c30002108c813082008423204c11002108c8038c0008423200c40002108c8030c2008423200c21002108c623880008423188c30002108c623080108423184e30002108c613100008423184c30802108c6130c0108423184c20842108c603900008423180c308405280c000004014632804000805110a01800101443280610040510ca010022014252808000005094a018001014243008000005090a120000014242808100005090a020001014242806008405014c02000001405280a000005014a020400014052808000405014a018021010c02802001004284a010003
  | 73 => 0x8425280c000421094a02880008425280a108021094a02840108425280a008421094a028002084252808300021094a020820084252808200421094a02042108424380c000021090c22800008424304c000021090c12840008424304a008021090c03800008424300c100021090c03002008424300c000421090c02880008424300a108021090c0280400842428ca000021090a23000008424288a100021090a22802008424288a000421090a13800008424284c100021090a13002008424284c000421090a12880008424284a108021090a12840108424284a010021090a12802108424280e100021090a03802008424280e000421090a03080008424280c108021090a03040108424280c010021090a03002108424280c000821090a028c0008424280a208021090a02880108424280a110021090a02842108424280a018021090a02804108424208a200021090813840008424204c200021090813040108424204a300021090812882008424204a200421090812842108424204a100821090803880008424200e1080210908038401
  | 74 => 0x844320ca00802110c83280010844320c820002110c832042008443208c10002110c823000108443208a20002110c822842008443208a10042110c822804008443208a00842110c813080008443204c10802110c813040108443204a30002110c812882008443204a11002110c803880008443200c30002110c803082008443200c20042110c803042108443190c00002110c642840008443190a00802110c642800108443190820002110c642040108443190800082110c63304000844318cc00042110c63288000844318ca10802110c63284010844318ca00842110c632800208443188c20002110c623040108443188a30002110c622880108443188a10082110c6130c0008443184c200421098e02000008426300a000021098c020400084263008000421094e028000084253088000021094c128000084253048100021094c12002008425300c000021094c02840008425300a008021094c028001084253008200021094c020420084253008010021094a128400084252848200021094a12040108425280e000021094a030400
  | 75 => 0x8444280c000421110a02880008444280a108021110a02840108444280a010021110a02802108444280a00082111084200000844420ca00002111083204000844420c8008021110832000108444208c000021110822840008444208a00802111082280010844420882000211108220401084442088000821110813800008444204c100021110813002008444204c000421110812880008444204a108021110812840108444204a010021110812802108444204a000821110803840008444200c200021110803042008444200c100421110803002108444200c0008211108028c0008444200a208021110802880108444200a108421110802840208444200a008821110802800308444194800002111064280000844418cc00002111063284000844418ca000421110623040008444188c008021110623000108444184c200021110613040108444184c00082110cc13000008443288c00002110ca22840008443288a00802110ca13040008443284c00802110ca13000108443280c20002110ca0304200844320cc00002110c8328400
  | 76 => 0x8462208a20002118864204010846218c830002118863208010846218c8100821118c020000084462848000021118a02800008446204a0000211188030000084453808000021114c12000008445300a000021114c020400084453008008021114c020001084452888000021114a128000084452848100021114a120020084452848000421114a03000008445280a100021114a02802008445280a000421114a020800084452808100421114a0200020844520c8000021114822800008445204c000021114812840008445204a008021114812800108445200e000021114803040008445200c008021114803000108445200a200021114802840108445200a000821114623000008444380a000021110c22000008444304a000021110c03000008444300a100021110c02802008444300a000421110a32000008444288a000021110a220400084442888008021110a22000108444284c000021110a12840008444284a008021110a128001084442848200021110a120420084442848010021110a03800008444280c100021110a030020
  | 77 => 0x8463304a00002118ca3200000846328c610002118ca31800108463288a00002118ca22040008463288800802118ca22000108463284a10002118ca12802008463284a00042118ca03040008463210800002118c841840008463210600042118c841080008463210410042118c84100020846320ca00002118c83204000846320c800802118c83200010846320c620002118c83184200846320c610042118c83180210846320c600082118c822840008463208a00042118c822080008463208810802118c822040108463208801002118c822002108463208800082118c812880008463204a10802118c812840108463204a00842118c812800208463204830002118c803080008463200c10042118c8028c0008463200a20802118c642800008463190800802118c64200010846318ca10002118c63280010846318c820002118c63204200846318c810042118c63200210846318c800082118c622880008463188a10042118c622800208462210430002118884108010846220c820002118883204010846220c63000211888318820
  | 78 => 0x8483208600082120c812800108483204820002120c812040108483204800082120c802880008483200a100421208a310401084822888100021208a2188000848220c61004212088318002084822088200021208822040108482208800082120882188200848220862004212088218421084653008000021194a12000008465280a000021194822000008465204a0000211948030000084643086000021190c12000008464300a000021190a318000084642888000021190a218400084642886000421190a128000084642848100021190a120020084642848000421190a03000008464280a100021190a02802008464280a000421190a02080008464210600002119083200000846420c6100021190831800108464208a0000211908220400084642088008021190822000108464204c000021190812840008464204a008021190812800108464200c100021190803000108464200a200021190802840108464200a00082119064200000846418ca00002119063204000846418c8000421190622840008464188a00042118cc220000
  | 79 => 0x8824204a1004220908120c00088242048108422090803080008824200c108022090803040108824200a300022090802882008824200a200422090802844008824200a108422090802840208824200a008822090802082108824200801082208ca13040008823284a01002208ca03080008823280a11002208ca02008008823208c10002208c822842008823208a01002208c813080008823204a20802208c812844008823200c30002208c8028c2008823200a21002208c623080008823188a30002208c6130c0008823184a20842128ca218000084843046000021210c0200000848428c4000021210a218000084842848000021210a0280000848420c6000021210822000008484204a00002120cc21800008483304800002120ca4084000848328c600002120ca3104000848328c400042120ca22000008483288610002120ca21802008483288600042120ca12040008483284800802120ca12000108483280a10002120c83200000848320c600802120c831800108483208810002120c822000108483208620002120c8218401
  | 80 => 0x8843190810002210c63284000884318ca00042210c63208000884318c810042210c63200210884318c800082210c622880008843188a10042210c622080108843188810082210c622002208843184a20042210c4420002088431106000c2210c43200030884218c8300022098c020000088253808000022094c12000008825300a000022094c020400088253008008022094c020001088252848100022094a03000008825280a100022094a028001088252808200022094a020420088252808100422094a020021088252808000822090e02800008824304a000022090c03000008824300a100022090c02802008824300a000422090c02004008824288a000022090a22002008824284c000022090a12840008824284a008022090a128001088242848108022090a12004008824280c100022090a03002008824280c000422090a02880008824280a108022090a02840108824280a010022090a02802108824280a000822090a020820088242808110022090a020060088242808010422090822080008824204c1000220908128800
  | 81 => 0x88442088008022110822000108844204c000022110812840008844204a00802211081280010884420482000221108120401088442048008422110812000208844200c100022110802880008844200a108022110802840108844200a0084221108028002088442008200422110802040208844200800882211064200000884418ca000022110632000108844188a1000221106228001088441888000822110612840108844184a000822110612000308844180a10082210cc12800008843300a00802210ca22800008843288810002210ca12840008843284a00802210ca12800108843284810802210ca12004008843280a20002210ca02842008843280811002210c83280000884320c810002210c831880008843208a10002210c822800108843208820002210c822042008843208810042210c822004008843208800842210c812880008843204a10802210c812840108843204830002210c812082008843204810842210c812004108843200c20002210c8028c0008843200a20802210c802880108843200a10842210c6428000
  | 82 => 0x88631104000c2218c4408403088631102008c2218c44080040886310c6000c2218c4310004088631086001022188a2188000886220c620002218883108010886220c41008221888220800088622086300022188821882008862208620042218882184210886220860088221888120c000886218c610082218863180030886218c4100c22188631002308862188610882218862180230884628080000221188028000088453046000022114c020000088452848000022114a028000088452808100022114a020020088452808000422114822000008845204a000022114812000108845200c000022114802840008845200a0080221148028001088452008000822110c12000008844300a000022110c020400088443008008022110a220000088442886100022110a128000088442848100022110a120020088442848000422110a03000008844280a100022110a02802008844280a000422110a020800088442808108022110a020401088442808010022110a0200210884420c8000022110831800108844208a0000221108220400
  | 83 => 0x8863284810002218ca12002008863284800042218ca11880008863284600842218ca02840008863280820002218ca02042008863280800842218c83200000886320c610002218c83180200886320c600042218c83104010886320c400082218c822040008863208800042218c821880008863208610042218c821802108863208600082218c812080008863204810802218c812040108863204800842218c812000208863200a20002218c802840108863200820042218c802002208863190800002218c641840008863190600802218c641800108863190420002218c641040108863190400842218c641000208863190210082218c64080030886318c810002218c63200010886318c620002218c63184010886318c600842218c63180020886318c410082218c631000308863188820002218c622040108863188800082218c6218402088631886000c2218c6120402088631848000c2218c451000208863114210842218c450840208863114200882218c450800308863114010882218c4500403088631140008c2218c4410022
  | 84 => 0x8882284610042220883104010888220c40008222088308003088822086200022208821840108882208600082220882104020888220840088222088210003088822046100822208811802208882190400082220863180020888218c4000c22208621800308882188400102220861200030886528080000221948028000088651182000022190c118000088643008000022190a218000088642848000022190a11800108864280a000022190a020400088642808008022190a0200010886421040000221908318000088642088000022190821800108864204a0000221908120400088642048000422190802840008864200a0004221908020002088641944000022190641800008864190400042219063200000886418c6000422190622000108864118400002219045180000886411441000221904510001088641142100422190450800208864114010082219044200000886411060004221904410002088641102000c2218cc12000008863304600802218cc02002008863288800002218ca21840008863288600802218ca218001
  | 85 => 0x88841904000022210640840008884190200042221064000020888418c600002221063100010888411800004222104508001088841140108022210450040108884114001002221045000210888411400008222104408021088841102000822210440040208884110000882221044000030888410c4000822210430800308883304600002220cc02000008883288600002220ca21000108883284610002220ca11800108883280810002220ca02000108883210210002220c840800108883210000082220c83180000888320c410002220c83100200888320c400042220c830800208883208610002220c821800108883208400082220c812000108883204600082220c802000208883194200042220c650000208883190600002220c641040008883190400802220c641000108883190200842220c6408002088831900000c2220c63184000888318c600042220c63100210888318c400082220c630800308883188600082220c6210003088831848000822208c118400088822886100022208a210401088822884000822208a118800
  | 86 => 0x8c242806010423090812840008c242048200023090812040108c24200a200023090802842008c24200a100423090802082008c242008200423090802042108c242008008823090801804208c23300801002308cc01806008c23284801002308ca02044008c23280601842308c822004008c23204a20002308c812082008c23204811002308c8028c0008c23200830802308c802084008c23188a20002308c6120821088a611000000222946400000088a511400000222944400020088a511000004222908400000088a419400000222906408000088a419000004222906310000088a328c200002228ca210000088a3210200002228c8310000088a3208400042228c6410000088a228840004222888310001088a2208400082228881180020888611400000222146500000088851180000022214450800008885114010002221445000200888511400004222144410000088851102000422214440000208884280800002221084080000888420c4000022210821800008884204800002221065080000888419401000222106500001
  | 87 => 0x8c441848100423110612000208c441846100823110611800308c441808100823110601802308c43300800802310cc01804008c43284810002310ca12002008c43284800042310ca11842008c43284600842310ca02080008c43280810802310ca01804108c43208810002310c822000108c43208620002310c821840108c43208600842310c812080008c43204810802310c812040108c43204610842310c811802208c43200a20002310c802082008c43200820042310c802042108c43200601082310c632040008c4318c800042310c631840108c4318c600842310c622080008c43188810042310c621880108c43188610082310c621802208c43184820042310c611842208c431846008c231088020c2008c263006000023094c02000008c253006008023094a02800008c252808100023094a02000108c252806008423090c02800008c243008008023090c01804008c24284a000023090a12040008c242848008023090a02840008c24280a008023090a02800108c242808200023090a02042008c242808010023090a020021
  | 88 => 0x8c6318c200882318c630800308c6318c0008c2318c621002208c631884000c2318c620802308c631846000c2318c611040308c631844008c2318c601802308c622846200023188a11840108c622808200023188a01842108c622086200023188821042108c622084100823188820802308c622046200423188811840208c622044108823188801842208c612844208423184811082208c453006000023114a02000008c452806000423114812000008c45200a000023114802000108c452006000823114602000208c451806000c23110c11800008c443008000023110c01802008c442886000023110a12000008c442846100023110a11800108c44280a000023110a02040008c442808008023110a02000108c442806008423110831800008c442088000023110821800108c44204a000023110812040008c442048008023110812000108c442046100423110811800208c44200a100023110802040108c442008008423110802000208c442006008823110632000008c4418c6000423110631000208c4418880004231106218002
  | 89 => 0x8ca12044000c23210640000108c8418c2000423210630000208c83300600002320ca21000008c83280600042320c831000008c8320c200042320c821000108c83208200082320c811800108c83204400082320c801800208c822844100423208a11000208c822806100423208821000208c822082000c23208811040208c822044008823208811000308c822006100823190c01800008c642846000023190a02000008c642806000423190821800008c642048000023190811800108c642008000423190801800208c641904000023190640800108c6418c6000023190631000108c6418c2000823190621800108c641884000823190611800208c641844000c23190601800308c63300610002318cc01802008c63284610002318ca11802008c63284600042318ca02040008c63280610042318ca01802108c6320c410002318c821840008c63208600042318c821040108c63208400082318c811840108c63204600842318c811800208c63204410082318c802040108c63200610082318c801802208c6318c400082318c6308402
  | 90 => 0x10843188620044210c6120c0010843184820804210c612080110843184810844210c6118c2010843184630044210c61188211084318082084421086118c40094442806000025094a018000090a12802000c24208a100003090642006000424190801000209063280610002418c811000209063200400882418c80080230906228062000241148020000090452006000424110c018000090442846000024110a020000090442806100024110a018001090442086000024110812000009044204600042411080204000904420061004241108018021090442006000824110801002209043280620002410ca01842009043204610042410c811002209043200820002410c801880109043200610842410c8010422090432004010824094a020000090252806100024090c020000090243006008024090a120000090242846008024090a020400090242808008024090a020001090242806108024090a0180210902420481000240908020800090242008108024090802040109024200610842409080180220902420040108232888110002
  | 91 => 0x10863208600804218c821800110863208420004218c821040110863204810004218c811880010863204610804218c811840110863204600844218c802080010863200810044218c63180201086318c600044218c621880010863188610804218c621840110863188600844218c621800210863188410084218c6118801108631846100842188a210800108622882300042188821880010862208430004218882108201086220842004421888118c001086220462080421888110c201086220083000421888018c201086218842008421886210422108452808000042114a018400108442848000042110a028000108442808100042110a020020108442048100042110811880010844200a1000421108020800108442008108042110802040110844200800844210ca02840010843208810004210c821880010843208610804210c812080010843204810804210c812004010843204630004210c811882010843200a20004210c8020c0010843200820804210c802044010843200630804210c6310c0010843188820004210c6218c00
  | 92 => 0x10c442008100043110801880010c442006108043110801840110c44200600844310ca02040010c43280610804310ca01804010c43208420004310c811880010c43204610804310c811804010c43204600844310c8110c0010c43204420804310c802080010c43200630004310c801882010c43200611004310c801842110c43200601044310c621880010c43188420044310c620882110c43184620804310c611880110c43184610844310c611082110c43180620844310c601044210883284600004220ca01840010883208400044220c8118400108832046000442208a208800108822882100442208a1108001088220841004422088210002108822044200442190a118000108642808000042190a0184001086420c400004219082180001086420480000421908118400108642046000442190802040010864200800044219063180001086418880000421906218400108641886000442190612000110863288410004218ca11840010863284600804218ca0204001086320c410004218c83088001086320c210044218c8218400
  | 93 => 0x10c83208000084320c811040010c83204400044320c810800210c832004000843208a10840110c822804200043208a01040110c822080008843208820000310c822042100843208810802210c822004100843190a01800010c642084000043190811800010c642044000443190801840010c642006000443190631000010c6418c2100043190630800110c6418c0100443190621800010c641884100043190621000110c641882100443190620800210c641846000443190611000210c64180600084318ca11040010c63280610004318ca01080010c63208410004318c820840110c63204610004318c811080010c63204410044318c811002110c63200620004318c801840110c63188400084318c620842110c63188210084318c620802210c63188010884318c611002210c63184210884318c601042210c622804300043188a01082010c622044208043188810882110c6220421088431888018c0010c622004208443114a01800010c442846000043110a02000010c442806100043110a01802010c4420461000431108110800
  | 94 => 0x18c83204200046320c800840118c642042100063190801040018c63204210806318c801080018c63200410806318c800882018c631842108444208a008401110642044000044190810800111064200400044418ca01040011063204200844418c8100022110632002008844110a0180001104420441000441108018400110442004008443288810800210ca22040000c43210630000110c841882000443210620000210c83284400004320c8208001
  | _ => 0

def hardKey (i : ℕ) : ℕ := (hardBlock (i/64) >>> (50*(i%64))) % 1125899906842624
end PentagonCover

-- DispatchGraph

namespace PentagonIndependent
open Finset SimpleGraph PentagonCover
open scoped Classical

/-- The assigned child-step statement, copied from its checked parent reduction. -/
def ExactIndependentTarget : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i, G.Adj (v i) (v (i+1))) →
    (∀ x, ∃ i, G.Adj x (v i)) →
    let X := univ.filter (fun x => ∃! i, G.Adj x (v i))
    (∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) → (∃ x ∈ X, ∃ y ∈ X, x ≠ y) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i=f j then 1 else 0) ≤ (50:ℕ)

/-- Graph-side implication. Its two finite premises correspond to the broad
profile certificate and its 6,044 remaining cases. -/
theorem pentagon_dispatch
    (broad : ∀ (c t : V), c.total+t.total=20 → 2≤t.total → t.total≤12 →
      (∀ k<10, c.pack t≤(c.relabel k).pack (t.relabel k)) → Outcome hardKey c t)
    (hard : ∀ i : ℕ, i<6044 → MassData (fun a : Cell =>
      if a.val<5 then 1 else (hardKey i / 32^(14-a.val)) % 32) → False)
    (large : ∀ (G : SimpleGraph Vertex), G.CliqueFree 3 →
      ∀ S : Finset Vertex, 13≤S.card → (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) →
      ∃ f : Vertex → Bool, (∑ x, ∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50) :
    ExactIndependentTarget := by
  intro G tri w d S low high rooted induced _deleted v cycle dom X ind two
  by_cases big : 13≤X.card
  · exact large G tri X big ind
  by_contra! bad
  obtain ⟨g,h⟩ := classify G tri v cycle dom
  obtain ⟨v',g',h',_cycle',_dom',hX,canon⟩ := packed_cellulation h cycle dom
  let c := V.tab (fun i => cellSize g' (coreCell i))
  let t := V.tab (fun i => cellSize g' (excCell i))
  have member (x : Vertex) (hx : ∃! i, G.Adj x (v' i)) : x∈X := by
    rw [←show univ.filter (fun x => ∃! i, G.Adj x (v' i)) = X from hX]
    exact mem_filter.mpr ⟨mem_univ _,hx⟩
  have indep x (hx : ∃! i, G.Adj x (v' i)) y (hy : ∃! i, G.Adj y (v' i)) :
      ¬G.Adj x y := ind x (member x hx) y (member y hy)
  have bound : t.total=X.card := (exc_total h').trans (congrArg Finset.card hX)
  have lower : 2≤X.card := by
    obtain ⟨x,hx,y,hy,hxy⟩ := two
    exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  change ∀ k<10, c.pack t≤(c.relabel k).pack (t.relabel k) at canon
  rcases broad c t (core_exc_total h') (by omega) (by omega) canon with cut|rem|desc
  · obtain ⟨m,hm⟩ := cut
    exact (not_le_of_gt (every_price_exceeds_cap h' tri indep low bad m)) hm
  · obtain ⟨i,hi,hkey⟩ := rem
    have ctx : RowAssumptions G v' g' := ⟨h',tri,indep,low,high,rooted,induced,bad⟩
    have vals := graphMassData ctx
    have ds := cellSize_eq_decoded h'
    change cellSize g' = (fun a => if a.val<5 then 1 else (c.pack t / 32^(14-a.val)) % 32) at ds
    rw [←hkey] at ds
    exact hard i hi (ds ▸ vals)
  · obtain ⟨k,hk,less⟩ := desc
    exact (not_lt_of_ge (canon k hk)) less

end PentagonIndependent

-- Dispatch

namespace PentagonCover
def regCanon (c : V) : Bool :=
  (List.range 10).all fun k => decide (c.code ≤ (c.relabel k).code)

lemma V.code_small (v : V) (h : v.le (V.fill 31)) : v.code < 33554432 := by
  rcases h with ⟨a,b,c,d,e⟩
  change v.a≤31 at a;change v.b≤31 at b;change v.c≤31 at c
  change v.d≤31 at d;change v.e≤31 at e
  dsimp [V.code];omega

lemma V.relabel_small (t : V) (hn : t.total≤20) (k : ℕ) :
    (t.relabel k).code < 33554432 := by
  have small : t.le (V.fill 31) := by
    dsimp [V.total] at hn
    dsimp [V.le,V.fill];omega
  apply V.code_small
  apply V.le_get.mpr
  intro i
  have h := V.le_get.mp small ((Fin.ofNat 5 k) + if k<5 then i else -i)
  have fill (j : Fin 5) : (V.fill 31).get j=31 := by fin_cases j <;> rfl
  simpa only [V.relabel,V.get_tab,fill] using h

lemma regCanon_of_full {c t : V} (hn : t.total≤20)
    (hc : ∀ k < 10, c.pack t ≤ (c.relabel k).pack (t.relabel k)) : regCanon c=true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true
  have h := hc k (List.mem_range.mp hk)
  have bound := V.relabel_small t hn k
  dsimp [V.pack] at h;omega

end PentagonCover

-- Tape

namespace PentagonCover

def rowShapes (n a b : ℕ) : List V :=
  let rem := 20-n-a-b
  (List.range (rem+1)).flatMap fun c =>
    (List.range (rem-c+1)).map fun d => V.mk a b c d (rem-c-d)

lemma mem_shapes {v t : V} (total : v.total+t.total=20) : v ∈ rowShapes t.total v.a v.b := by
  rcases v with ⟨a,b,c,d,e⟩
  change a+b+c+d+e+t.total=20 at total
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr ?_,List.mem_map.mpr ⟨d,List.mem_range.mpr ?_,?_⟩⟩
  · dsimp;omega
  · dsimp;omega
  · dsimp;congr 1;omega

def runMany (n : ℕ) : List V → ℕ → Option ℕ
  | [], tape => some tape
  | c::cs, tape =>
    if regCanon c then
      match tree hardKey c n 28 (V.fill 0) (V.fill n) tape with
      | none => none
      | some tail => runMany n cs tail
    else runMany n cs tape

lemma runMany_sound (cs : List V) (c t : V) {tape tail : ℕ}
    (hc : c ∈ cs) (hcan : regCanon c=true) (h : runMany t.total cs tape=some tail) :
    Outcome hardKey c t := by
  induction cs generalizing tape with
  | nil => simp at hc
  | cons z zs ih =>
    simp only [runMany] at h
    split at h
    · split at h
      · contradiction
      · rename_i u hu
        rcases List.mem_cons.mp hc with eq | yz
        · subst z
          exact row_sound hardKey c t tape (Option.isSome_iff_exists.mpr ⟨u,hu⟩)
        · exact ih yz h
    · rename_i hz
      rcases List.mem_cons.mp hc with eq | yz
      · subst z; contradiction
      · exact ih yz h

def checkedBand (tapes : ℕ → ℕ → ℕ → ℕ) (n a : ℕ) : Bool :=
  (List.range (20-n-a+1)).all fun b =>
    (runMany n (rowShapes n a b) (tapes n a b)).isSome

lemma checkedBand_sound {tapes : ℕ → ℕ → ℕ → ℕ} (c t : V) (total : c.total+t.total=20)
    (canon : regCanon c=true) (ok : checkedBand tapes t.total c.a=true) : Outcome hardKey c t := by
  have sz : c.b<20-t.total-c.a+1 := by change c.a+c.b+c.c+c.d+c.e+t.total=20 at total;omega
  obtain ⟨tail,ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok c.b (List.mem_range.mpr sz))
  exact runMany_sound _ c t (mem_shapes total) canon ht

end PentagonCover

-- Tapes

namespace PentagonCover
private def tapesAux (k : ℕ) : ℕ := if k ≤ 5156 then (if k ≤ 3108 then (if k ≤ 2114 then (if k ≤ 2055 then (if k ≤ 2051 then (if k ≤ 2049 then (if k ≤ 2048 then (0x8fd1022f4408bd1022b4408bd1022d4408bd1022b4408b5102ed4408a51022d4408bd1022d4408bd10229440bbd102eb4409a51026b4408a51022f4408bd1022f4408e5102ed440ba5102ed440bb51026d4409a51026d4408ad102294408bd1023b440bad102eb440bbd102ef440bb51026d4409b51026b4409ad102694408a51022f4408bd102e9440ba5102e9440ba5102e9440bb5102eb4409ad1026b4409a5102694409b5102694408bd1023b440ba5102ef440bbd102ed440bad102e9440bb5102eb4409a59026d6409a59026d6409ad9026d6409ad9026f6408f5102e54409ad9026b6409ad9026564099590269640985902696409ed9) else (0x229440aad1022b4415529022b4408ed10556a40aad1022b4408ed10554a40aa51022b4408a51023b441552902a9440aad1022b4408a51022944155a902a9440aa51022b4408ad1022b4408a5102e9441552902a9440aa5102ab4408ad1022b4408ad10229440bad102e9440ba510aab442aa510a2b4408ad1022b4408ad10239440ba5102e9440bad102e9442ba510aa94428a5102294408ad102294408e5102eb440bad102e9440bad102eb442bad10a694428a5102294408ad1022b4408ed102eb440bad102e9440bad102e9440ba510aeb4429a5102694408a5102294408ad10229440ba5102e9440bad102eb440ba5102eb440ba510a6b4409a51026b4409a5102294408a510229440bad102e9440bad102eb440bad102eb440ba5102eb4409ad1026b4409a51026b4409a51022b4408a5102eb440ba5102e9440ba5102e9440ba5102e9440ba51026f6409bd9026f6409b59026d6409b59026f6400b51026d6409b59026564099d9026d6409b5902676409bd9)) else (if k ≤ 2050 then (0x22b440aad10229440aa5102294408a510556a40aad1022b4408ed10554a40aa51022b4408ad10239441552902a9440aad102294408a51023b44155a91554a44aa5112a94448a5102294408ad1023b440ba5102eb444ba5112ab444aa5112294408a5102294408e5102eb440bad102e9444ba5112e94448ad1122b4408ad1022b4408a5102eb440ba5102e9440ba5112e9444ba51126b4448a5102294408ad10239440bad102e9440ba5102e9440ba5112e94449ad1126b4409ad102294408a510229440ba5102e9440ba5102e9440bad102eb444ba51126b4409ad1026b4409ad10229462000102eb440ba5102eb440bad102eb440ba5102eb4409b59026f6409bd9026f6409b590065240b851026f6409b59026f64099d902656409959) else (0x8a5102a94408ed102a94408ad1022b446aad11aa94408ad1023944755291aa94468ad102294408e511aeb44755291aa9446aad11a294408a510229446bad11aeb446ba511aab4468a511a294408ad10239440ba511aeb446ba511aeb446ba511a294468a5102294408a5102e9440ba511ae9446ba511ae94469ad11a694468ad102294401d4902eb440ba5102eb444bad112e9444bad1126b4449ad11065240194902eb440bad102eb440bad10aeb442bad10a6f6409b59026d640194900672409959026564099d9026d64099d9))) else (if k ≤ 2053 then (if k ≤ 2052 then (0x8ad112a94408a511aab4448a51022b448aad11aab4448ad1022b449552922ab448aa511a294448a51022b448bad122eb448bad122a94468a5112294408ed11ae9446ba511ae9446bad11a6b4468ad10865240bad112e9444bad112eb444bad1106524419490065240bad102eb442bad10ae94489b590a6d6421949006724019c922e34409959026d6409959) else (0x2a2b444aa512a3b446aa512a2944a19492554a48aa511aa944a8a511aeb446bad11ae944419490867244ba5112eb44aba51106524419c90067242bad12ae944aba5110672421949006724019492a6764a9959)) else (if k ≤ 2054 then (0x10652475529106724219c932eb44419491065240194932eb44419c9086524019c9006524cb851) else (0x419c900672421949006524019c9)))) else (if k ≤ 2083 then (if k ≤ 2081 then (if k ≤ 2056 then (0x19c9) else (0x8a51022944c8a510a294408a510229442ba510ae94429a510a294408a510229440ba510ae9442ba510a694429a510a694408a510229440ba5102e9440ba510ae9442ba510a694429a5102694409a510229440ba5102e9440ba5102e9440ba510ae94429b59026d6409b59026d6409b5902696409b59026d6409b59026d6409b59026d6409b59)) else (if k ≤ 2082 then (0x2a944155a90a2944355290aa94428a510d54a42aa510a294428a510d54a44aa5112a94428a510a29442ba510ae9444ba5112a94448a510a294428a510ae9442ba510ae9444ba5112e94448a510a294428a5102e9442ba510ae9442ba5112e94449a5112694428a510a29440ba5102e9442ba510ae9442ba5112e94449a510a694429a510a29440ba5102e9440ba510ae9442ba510ae94429b590a6d6409b59026d6409b490ae94429b59026d6409b59026d6409b59) else (0x2aa511aa94468a511aab446aa511a2944755291aa94468a511a29446ba511ae9446ba511aa94468a511a29442ba511ae9446ba511ae94469a511a294468a510ae9442ba511ae9446ba511ae94469a511a694468a510ae9442ba510ae9444ba5112e94449b590a6d64499590a6d6429b590a6d6409b59))) else (if k ≤ 2085 then (if k ≤ 2084 then (0x6aa5122a94468a5122a9448aa511a29448ba5122e9448ba51222944619491ae9446ba511ae9448ba511865244ba5112e9448ba51226d646994910652489b59226d6429b59) else (0x296524aaa512ae944aba51186524aba512ae94461949106524a9b59)) else (if k ≤ 2086 then (0x18652441949) else (0x48a5112e944a9a511229444ba5112e9444ba5112694449a5112e9444ba5112e9444ba51126d6449b59126d444ba51126d6449b59126d6409b59))))) else (if k ≤ 3074 then (if k ≤ 2147 then (if k ≤ 2116 then (if k ≤ 2115 then (0x755a91aab44aaa511ae9446ba512ae944a8a5112e9446ba511ae9448ba512269444ba5112e9446ba511ae94469b59126d4449b59126d6449b59) else (0x2aa9449552922e9448d94922e9440835d289174a264ca48974a204226d6489b59)) else (if k ≤ 2117 then (0x15b29256ca495b2920aa948400800) else (0x1174a242ea49174a2241a6d6469b59))) else (if k ≤ 3072 then (if k ≤ 2148 then (0x8d9492174a48ba512554a409b59040304800) else (0x8ad1023f4408ad102294408b51022d44c8bd12a2b4408b51022f4408ad1023f44abbd12aef44a9b512a294408bd102294408b51023f440bb5122e9448bb5122694489a51226b4408bd102294408bd1022b440bad102e9440ba511aeb446bb511a694469ad1026b4409ad1022b4408bd10239440bb5102ef440ba5102eb440ba5112eb4449b59126d6409a59026d6409bd902696408b510229440bbd102e9440bbd102ed440bad102ed440bad10aed4429a5902696409b59026d6409b59026b6409ad9022b4409ad9026b6409ad9026b640995902656409959026f6409ed9)) else (if k ≤ 3073 then (0x45688155a20472882ab5204568811ca20aa948154a204568811da20aa9482ab52145288115a20472886aa521aa948555a2145288115a20452886ab521aad49155a2445688515a204568811da215d688975a23aad49155a2555289115a2145688115a2047688574a215d288d74a245d289555a2545689115a2145688115a2047688175a215d688575a245d689574a255d689515a2445288515a2045288115a205d288175a215d288575a245d289175a244d689134a2445688515a204528811da205d288174a205d288575a215d288d74a235d288d35a234d688535a2145688115a2045288175a205d688174a205d288575a215d288974a224dec8536b214dec8136b204dac8115b20456c8174a205d688174a205d288175a215d288575a214dec8537b204dec8136b204dec8136b204dec8016a215d288574a276a80ba51220174a2240008029959026764099d902656409b5902676409bd9) else (0x8ad102a94408e5112a94448ad1022944555a912a94448ad1023944555a912ab4448a5112294408ad11554a4555a912a94448ad112294408ed112e9444ba512554a4aaa51222b4448a5112294408ed112e9444ba5112eb44abad12aa94488a5112294448ad10239444bad112eb444ba5112e9448bad1226b4488ad112294448a510229440ba5112eb444bad112e9444ba511ae94469ad112694448a51122b4408e5102eb440bad112e9444ba5112eb444ba51126d6449bd9126f6449bd9002f4400f4902e9440bad102eb442ba510aeb444ba51126f6429b590a6f6409bd9026d6401949126d6449bd9026d6409bd902656409bd9)))) else (if k ≤ 3078 then (if k ≤ 3076 then (if k ≤ 3075 then (0x28ad112ab4428a511aa94448a510a3b446aad11aa94448a510a3944755a91aa94468ad112294428ed11ae9446ba511aab446aad11a2b4448ad10a29446ba511ae9446ba511ae94488ad11a294448a510a2b446ba511aeb446bad11aeb446ba511a6b4468a5112294400b4112e9444ba5112e9444bad11ae94469bd9126d64419490865640bad10ae9442ba511aeb446bad11a6f6469bd90a6d64219490065246bad11a6564699d9026764099d9) else (0x111ca245568911da2355689115a2447289155a2455689114a2447289174a245d289155a250ce48d14a224222b44819c91aeb446bad122eb44819491aeb448830cec88339225d289175a245d289174a245d28c7ca22e9448805d288900020186524419490867248ba5122e9448ba51226d6489b59106524219c9006524899d9226d64899d9)) else (if k ≤ 3077 then (0x2a3b44aaad12a2b44aaad1206724aba512ae94461949106524abad12aeb44619c9106524219c92aeb44aba51206724419c9086524019c92ae344a9959) else (0x106724619c91065242194932eb44419c9086724019c9))) else (if k ≤ 3105 then (if k ≤ 3079 then (0x8672401949) else (0x28a512a294428a510a2944aba512a6944a8a510a294428a510ae9448ba5122e94489a5122694428a510a29442ba510ae9442ba511ae94469b591a6d6429b590a696428a5102e9440ba510ae9442ba510ae94449b590a6d6429b590a6d6409b590269642ba510a6d6429b59026d6409b59026d6409b59)) else (if k ≤ 3106 then (0x2aa510aab4448a511554a44aa511229445552922ab4488a51122944555291d54a4955292aa94488a511229444ba5112e9448ba512ae944a8a5122294448a510ae9444ba5112e9448ba5122e94489a5122294448a510ae9442ba5112e9444ba511ae94469b59126d6449b511229642ba510ae9442ba5112e9444ba51126d6449b590a6d6429b590a6d2449b590a6d6429b590a6d6409b59) else (if k ≤ 3107 then (0x1aa9446aa511a2944755a922a94468a511d54a4755292aa944a5d4922294488345288d74a235d289174a265d289974a367b86ba51220574a22400080c99491a294448345288d74a235d288d74a265d289974a366886ba51220574a2240008069b591a6d4468a5912e9444ba511ae9446ba511ae946c4f0974a2440ae9444800100d36b224dac8932b234dac8d36b35d3869b59220536b2240008069b591a6d6429b59) else (0x455289154a252ea48d14a22422e9448ba513065248aa5112103292345288906ba5122e944a99492265248ba511ae9448ba511ae9446994906020500010110819492269444845d289174a234cac9132b245d289174a36a8809b59220301045d28890002022652481949226d6489b59))))))) else (if k ≤ 4131 then (if k ≤ 4097 then (if k ≤ 3139 then (if k ≤ 3110 then (if k ≤ 3109 then (0x286524aba512d54a4b55292ae94461949060205000101555a240ca48a0899492ae944abad12aeb44aba512ae946d6b09329244060b0102800080aba512065245840ca49532b254cac9575a255d689574a255d28dad2026d64880c026d64482c040a00020) else (0x81949)) else (if k ≤ 3138 then (0x2ae944a8a5122e9448ba51226d4489a5912e9444ba511ae94469b59126d6449b51126d6449b59126d6449b59) else (0x12ab524aa949174a2202b6524a5d691aa94448201ae9448ba512974a4aba51bc0c35d288904ba51020d74a20010110cd94923652469a51100906ba511ae944aba512ae946ee50d74a24412e9444800100d36b234da48d74a255d28dd1a1ae9448825d2889000201a6d6449b59))) else (if k ≤ 3171 then (if k ≤ 3140 then (0x85d49236524ad9491aab448ba51bc940c2365241025d288136a20c020a000201211b2924aa9492aa5235d289174a254da890ba53791af21092f1f0008830060b01028101574a2455688db29236ca48cba9378e86d9490411009b51120004028061132b244cac9175a244dac9174a255d28de2a026d64880c026d64482c040a00020) else (0x23652485d691aab446ba511ae94469b516ef37021b025e6a000c0182c140904042e9495b2b2455688d74a235d288d36b234dacbf798801799848101803058281011069b59)) else (if k ≤ 4096 then (0x8a51022f4408bd1023f44a8b51222d4408ad1022f4408a512ae944a9ad12a2b4488ad102294408ad1023f448bad122ed448bbd1226f4489a51222b4408a5102294408bd102eb446bb511aef446bbd13a6d44e9b512f6c04da899009b51220136a2240008069a591a696469bd902294408ad1022f440bb5102e9440bb5112ed444bad13aed44ebb5127dc05da89900bb51220176a22400080e9bd1326b649e30135b264026f448804de88900020126d6449b5902696409ad9022b4408fd102e9440bad102eb440ba5102e9442bb513ae944eba511c7405d289900ba51220174a22400080e9bd93a6f647090137b264026f648804d688900020326964c9a591ae404d2c99009a59220134a2240008029b59026d6409ad902696409ad90229450b95142e5442cb0172a26402e5448805ca889000203a6b64e9ad90b2404d6c99009ad9220135b2240008009ad9026b640995902656409859026f6409e59) else (0x115a2055688115a20aad48515a20456886aa52155688515a20456886aa521aad48d14a2145688114a22aad48eaa52455688d15a214528811da2d758355a93002ab52400556a440d748555293006aa524002a944403aa9492ab52445688d15a214528811ca2d7182bad1300175a24002eb4440d7082ba51300574a24002e94440d6a86bad1300575a24002eb44404aa949554a2445288d15a2145688114a215d688974a235d689174a255d689914a264528b3d6022944c80452891008a511200040445688d15a214528811ca215d688574a235d289174a245d289975a265d68b1fe02eb44c805d689100bad1120004064d689935a2c31809ad1320135a244026b444800101114a2345688514a2047288175a215d688574a235d288d75a265d689975a2b1180bad1320175a24402eb444800101d34a274d289d34a264da8ac32585c00080301004d2891009a511208069b591a6d6428ad9022f4408e5902e9440bad10ae9442bad112eb44cba5132e94538d0174a26402e9448805d2889000203ae944eba514e1c15d289900ba51220174a22400080e9ad12a6f653630137b264026b448804d688900020126d6429b590a6d6408bd1002d440ba5102e9440ba510ae9442ba5132e944cba51453c05d289900ba51220174a22400080ebad13aeb451490575a26402eb448805d688900020326d64c9b5944a414dac99009b59220134a2240008029bd90a6f6409bd9026d6409bd9002d44e9b593a6d64ed30536b264026d648804dac89000200a6764299d93b2c04cec990099d9220133b22400080299d9026d6409b5902656409959)))) else (if k ≤ 4101 then (if k ≤ 4099 then (if k ≤ 4098 then (0x145288954a2145288954a2245688515a22aa948955a2245688514a22aad49155a2345288914a214568c1d61554a4c02aa9490015529100eaa524aad49155a2345688914a2145288975a235d689174a255568983b524456899068a5112294428e5112e9444ba5122e9448bad132eb44cbad182cc25d689900bad1220175a22400080c8ad1322b4606b0915a264022b44880456889000201a294448a510a2b444bad112eb444bad11ae944cbad132eb45ff50975a26402eb448805d6889000203a6944e9a513a6944a9b517facff4800100602049a51220134a224100d37b2245a88816a2007a88974a225d288975a225d689975a265d68bd0212eb44c805d689100bad1120004075d689d75a275d689537b2f3d9e79000200c040975a24402eb444820126f6449b59126d6440bd1002f240ba510aeb442ba5112eb444ba5132e945d430974a26402e9448805d2889000203ae944eba513ae944eba5174f404dac990180802e9448805d288900020126d6449b59745424dac99009b59220135a2240008049bd90a6f6429b59086724ebad13aeb44ebad13aeb45bd70133b264060200bad1220175a2240008049959126565bd50932b2640265648804cac8900020126d64499d9026764099d9) else (0x68a5112ab4468e511aab4468a511a29446aa511aa94468a511a29446ba511d56a48aa513076a468a51220d14a2345688d75a235d289174a250ed4c69e1aab4400455689106aad11219081dc91a2b44c834568841e8235d688d74a235d689975a265d68c65e1aeb44c835d689100bad1120004034cec8d33b274d289d34a3190809bd1320301034d2891009a511200040305a88817a2107e08974a225d288d75a265d289974a316786ba51320974a24402e9444800101d75a234dac9d75a234dacc5828afc00080301035d689100bad11208069b59106724219590ae9446ba511aeb446bad132eb462030d75a2641aeb448805d6889000203aeb44a9b591a6d64ebad187dc04dac99018081aeb448805d6889000201a6d6469b59106524219c91a6f6469bd9856c34dec99069bd9220137b2240008069b591a6f6469959)) else (if k ≤ 4100 then (0x1114a245568911da245568983b522456889088ed12556a48aa512875248aa51221033922456889020b411ae9448ba512074248194922e9448ba518fdc0c040008ba51220d74a2243210329234528890619d922eb448bad122e944cba5122e9448ba518f8d1f08c80c041174a24412e9444800101174a230ca48b0419490865648bad122e9448bad132eb448bad122eb463b30136b264060208bad1221175a224000808995922656489b5922e94489b598e851cf8c810026d64882c041174a22400080619c9106524219c922e9448ba5122e9448ba518db404cec990180822e9448845d288900020226764899d9) else (0x287724b55a92a294428a510a294428a510a294642503058081400040042aa94440b41106724e0082d54a4b55292074a4755292d54a4755292d54a64230037a224006f44080c16020504400080aaad11865245030ce49575a255d689575a255d689575a255d688c1a132108c800da491001b51120305808140004055d288c32922c106724419492aeb44abad12aeb44abad12aeb44abad1906d20c8c804dac91009b51120305808140004055d2888329220ca4c82e106524c800dec91001b5112000400c18652441949086524a99592a6564a99592a6564ab8d12ae34640d0132b2640265648804cac890182c040a00020))) else (if k ≤ 4103 then (if k ≤ 4102 then (0x419491067246194910672421949) else (0x21949)) else (if k ≤ 4129 then (0x1114a2145289574a2545289114a2145289174a245d289934a244d289134a244da8cf769ee400080301014d2891009a511208089a5922294428a510ae9446ba511ae944cba5132e94675b0574a26402e9448805d2889000201a6d6469b591a6d4428a510ae9442ba510ae9444ba5132e944cba5199d415d289900ba51220174a22400080a9b592a6d6666b0536b264026d648804d288900020126d6429b590a6d6429b51326d64c9b5994a414dac99009b59220136b2240008029b590a6d6429b59026d6409b59) else (if k ≤ 4130 then (0x255288aab52345288aaa52455288d14a23aa949155a272e949114a2441a2946b4b0974a26012e9448015d28882b490d74a26012e9448025d28882b411174a26022e9448025d28880aaa512aa944aaa512aa944aaa512aa94469959acdd59a880600174a440101803058081418ba524452899068a5112e9446ba5122e944aba512ae946b0f0974a2640ae9448805d288900020326944a9959326944c9a51226d46ad755aa00040180812694488200a6944484022296448a5912e9444ba511ae944aba512ae946a5b0974a2640ae9448805d28890002032e944cba5132e94469b59a95552980010060204ba51220574a224100d36b234da88914b215d288974a225d289574a255d28d29e12e944c815d289100ba51120004065d289974a265d289536b34a5a949000200c040574a2440ae9444820126d6449b590a6d6429b4932e944cba5132e944cba51a17404dac99018080ae9448805d288900020126d6449b59a16c24dac99029b59220136b2240008049b590a6d6429b59) else (0x1aa9448aa513175a468a511212ab5262e9494b2d2355688106aa5110110c5d491a29444835d289174a252e949174a245d289174a252e94d9e60059ea02e9444044180301045d28890c860ea499329234568810c99491a294428b510600068a51120514a20410110c19491a29444835d288d74a255d28d99a1ae9446ba51b33d6658000c041906ba51220d74a224101132b250ea48d74a235d288d36b244cac8174a244b2ad65481005d289100010160a0c835d288904044cac8d34a22418652468a51120974a235d289574a255d289574a235d28d89ab12c64060206ba51220574a2240008069959226d64cba511a6d66c3d5876b0e4640004009b59220b01025d288904034dac8d32b234dac9536b254dac8d36b35d2aba319020081a6d648814dac89000201a6d6469b59)))))) else (if k ≤ 5121 then (if k ≤ 4163 then (if k ≤ 4133 then (if k ≤ 4132 then (0x2975a4a596922ab448aa511aa9446aa512aa946d67001682040000bad250060b010281009085d492965246aad122a94485d4922a9448aa51b594005a880005949280305824040a0404430652488a51182d0461949280204845d289174a245d689175a235d289174a242e94dac6b58444320136a224060b0102800080a1d292265648aad122e9448ba5122e946d5f1174a244026d4448001a652461d49026d24880004030582810190cba512065245045d288c36920c2065242ba51100c04845d289174a235d689175a245d289174a36aaad5319009b59220136a224060b01028000808995922eb448ba512ae946d4d1136b36a4809b5922002d4f5a96000174a2440819009b51120305828101974a265d288d3292081a6564182c2065248995922eb448ba512ae944a9b597ed255a46320002004dac91009b59120305828101132b244cac9136b244dac9974a244dacda42b47c64080136b244026d64482c040a00020) else (0x1574a255d689574a230ea488329244040c32920c140b081949)) else (if k ≤ 4162 then (0x15b29252eb494bad2245289100056ca48914a2201229440824201174a252ea49932b264cacdc8612e946e410136b208060004ba51220804ba5112100c866ca48934a204126d644025d288d74a255d289574a234dacdc52b8b571580008080304ba51220974a224100d36b234da89574a255d289536b2fdb76b6e464000401825d289104ba511208049b59126d6449b59) else (0x2975a4859691aab446aad11d56a4755a92554a6f0d5e160208005d69180305808140d54a200200908d9691d54a46ba515ef090117bc1c24bc140420030103aa94880c046ca494ba52355688d74a235d288d36a24aa94ddfa1ae9444805d288104035d28802eff5df2105dee005e02bbec201800ba521004140182c141108042ea495b29256ca4dde61ae946ef10305042ea48200034da8ddea02e9441025d288404ba51000c04835d2881040441ae94485d292aab446ba511a6d66edd5dc2bb6c00040d74a3771aedf0801044180305035d28890c856ca49155a255d288d36b234dac95b29252ea495b29375f805d49040004ba51bb0575e8000c221904025d288902030161208064ca49532b254d2c8936b22c0008069a51021132b244dac9574a234dacdd16ba25743ae85020c800080936b244160a069b591208069b59))) else (if k ≤ 4195 then (if k ≤ 4164 then (0x46ca490ba524aa949174a234da89174a244da8aeb8917000c009b510203085d29bc6d78c808241b65241832ea4de2e120001050160a088202365248bad122e94465d492174a485d497ef11000200c321174a245d28de1e026d644804dac8101000bc4c04dac89009b59020136b208026d64000c220b05020) else (0x46ca490ba92355688d74a234dac8d36b31c779785024bcb5795851794848000365241005d288102030161208820)) else (if k ≤ 5120 then (0x116a2045689115a2345a88116a2045689576a255da89576a255da89576a255da8b6da01b3019ae335420334c002004018082813090545e89517a2545e89517a2545e89517a26688ccf200ccd180ccb199210198e00100200c041409848222f4468b51022b4408e5122ed44aba512ae944ca70174a28402e944c80002e9448840326d44c9b51326d44c9b5132946518ca100040100602009b512210089b59222f4468a51022f4408ed11ae9446ba512aeb44abad12f7405d68a100bad1320000bad122100cbb5132ed44cbb5132ed44cbb512f645eb80010060200bb51320800bb5122100c9bd1326f44a9bd92a6f64a9bd92f045df800100602009bd13208009bd12210069bd91a6f6468ad1022f4408ad102ed444bb5112eb44abbd12aef449f90177a28402ef44c80002ef44884032ef44cbbd132ef44cbbd132ef449f513e600040180802ef44c82002ef4488403a6944c9ad927744ed89d913c2277c00080301004d6c9904004d289108064d289537b24c7809bd9420137b264000134a244200936b224dec8136b2045688116a205da88176a205d288574a255d289574a238f80ba51420174a264000174a244201976a265da89976a265da89976a238d8719000200c040176a264100176a244201d74a275d288e061c0437f87070e0a00040180802e944c82002e9448840326f64c9bd91acc35886af0d6e1ad400080301004dec9904004dec9108054d2c9534b22ef809a59420134b264000134b244200534b204dec8137b204dec8114a274c6c9d31b216382c505860b0415f8180842000098d932080098d922100c9b59326d642ab0136b284026d64c800026d6488402a6364a98d9096c04c6ca10098d932000098d92210009bd902696409b59026b6409ed9) else (0x115a215528811da21aa948514a20476886aa52355688515a2045288aab523aa948d14a2145688114a2d738555a94006ab52600d56a4803aa949155a2345288514a204768b5b66b64d6f9add35ae0220018080ae944c005d28901acf359a6b2cd699ad1200200c040974a2600ae944805aad496ab525aad4b56e6ad48008030103aad49806aa512012aa526aed49514a2445289114a2445289abb521452899008a510014098482021068a510a294408ad16a3415d28a002ba51300174a2406a2c25d68a002bad1300575a24069fc35d68a006bad1300575a24022eb448bad122eb45a5334a240040180822eb44c045d68900aaad12aab44aaad12aab44aaad12aab459e933ce679460678ccf0840404033be000401808281309060ed49514a2445289114a2445289514a2cbd808a51320114a244022944482002294400502612080841a294428a510229442bad112e9446ba5122e944aba512ae9448ba5122e9448ba5163f4c7d80010060202ba51320800ba512210089a5122694489bd122694489a51226f44c9a5122694489a51326945859000200c226944c9a51615c00081934a2c2a800c30985f30ba616c0010100200c040134a224300c058282813090545289514a2b90828a513208028bd9000114a244200d14b21452c8115b215d688575a235d688d74a255d289574a2b1082ba51420174a264000174a244201974a265d289974a265d289974a2b0780ba5132000cba51583405d2899000b0a960b2c26584400080174a264100301030160a00ba5122100c9ad11a6f64a9ad91a6f655cd2b96572400100401808026b4488401a6f6468ad90a2f4408a5902eb442ba510aeb444bad12aeb44abad14e2c15d68a100bad1320000bad122100cba5132e94538126fe4df49c29383000200c040574a264100174a244201d34a254daca6ba4d649ad936126be0003020080a6d64c820026944884032694489bd94ba414deca1009bd93200009a512210049b590a6d6428bd1002d440bad102e9442ba510ae944abad12aeb4514d0575a28402eb44c80002eb44884032e944cba51450c8a09147228a44fc84000301015d289904005d289108075d689936b2891911f224e4494890908000802029b59320800bad122100a9b592a6d650c30536b284026d64c800026d6488400a6d6429b59026d6409b59003d24eb8513ae145f3b3cf9da23b3484060200015c289904005c289108064dac9936b27648ec51d823b1c761908100400009b593208009b5922100299d92a6764e7b0533b284026764c80002676488400a6d6409b59026d6409bd9)))) else (if k ≤ 5125 then (if k ≤ 5123 then (if k ≤ 5122 then (0xa29444aad10a3b444aad1122b4428e511556a46aa5112294428a511d56a48aad13976a468a51320915a214768c1d212eb450025d689804bad1200d74a235d289574a3073a0e5200200c040d74a26012e944804aad498bb52555288954a2255289154a262ed4c1a202a94488055288904aa51101904aa5100140984820210c1da91a2b44c824568851ca225d288d75a245d289574a305688ba5122e9448ba5182c505784010060204ba51002104ba512210088a5122294488b5122294488a51222d44699d9226764a1da93229460630114a26400143b524452899206540c20040d2819c2008030108402294488400229444860180b0505026120a8ad122656448b59000915a244200817a2105a88975a225d288d74a255d289574a235d288d74a255d28bfe67fc400080301025d289904025d289108065d689975a265d689537a265d68bfbe02eb44c80032eb45fdd0175a264003fce7f84ff29fdb00108ff18c82006020602c140975a244200d33b234cec8d36b264d288d36b2fc39f8b3f120003009a51320405808100934a244200d17a2205e8801fa225d288975a225d689574a255d28bcfe12e9450825d289900025d289108065d289974a2f399e713cee79d4f3790800060204ba51320804ba512210089959226f6489bd9226f65e513c9e793484000401024dec9904024d289108024dec8936b2205e88017a215d288575a225d688974a255d28ba8212e9450815d289900005d289108065d689975a2e9b9d353a7674e4e9990800060204bad1320802bad122100a9b592a6d65d0f3a16744ce889d0d2100010040936b264100536b244200933b224dacb91e126d650814dac9900014dac9108024dac8537b210ce49936b264dacb7a66f3cde59bd1379a420401000126d64c820026d648840126764a99d96edc24ceca10499d932000099d92210049959126564099d9) else (0x345688d54a2347288d54a262eb48914a2441a29448aa513174a46aad132183a922452891020fc11ae9448bad12876a4a1da91aa944a1da98d240c04210005aad48d54a235528c69a8d2c20060206aa51000d54a2441aa944484032143b5240cac8d15a2305e8883a9230040d15a2441a2b444840321432922452891020f411aeb446ba518cac55d688d75a235d689575a255d688d75a235d68c65a8ca400060206bad1320175a24402eb444820281309040420d33b234cec903a1240ed4c63e8c6d18c81000062106ba511ae94631d0136a20006020c8201ae944884018676468a51220817a2105e08975a235d289575a255d689575a255d68c59a8b2d16490800060206bad1320804bad122100cba5132e944cba51226d662bd456e8acd15da2b5456204000188412e9444ba518ae408026d64000c32080602c140d74a244200d33b274d289d34a234da88d33b234dac9934b234dacc4e289bc84080136b2641602009a5122000a04c24100619491065646bad11ae9446ba512ae944aba512ae94620143fe420301035d289900035d289108065d289974a265d289974a254dacc3e287bd0f6a1f543e60004018080ae94409b5906190602c140806ba5122100699d9226f6469bd93ae94469bd986ed0dc90810026f64c82c0400069bd92210069bd9106524219c91a6d64c9b59326d64cb8d17e1573f0aca1552101808000136b264160a04034dac9108034dac9536b254dac9536b30a9a15121020081a6d64c8001a6d6488401a656469bd9)) else (if k ≤ 5124 then (0x18b3d24aad492ab5244768911da244768911da32018182c040a0001476881080242977a49552912ab444aad12554a48aad122ab4640147fe120301005568810001aa94940984820110c1d49083f0408a5128090aaad1207724104aa948d55a23556892aa52455689155a2305a8c7f68fe4000554a44870060206aad10208098482011081dc922294488a5122294440bc10867a4a0081408048a511811020bc122e94481d2922eb446bad11aeb4481b511aeb446bad11867263f547e20047e622080180802eb44485026120806432ab44619c9186724619c9182f440aad12811000201aab440828222944619c9241175a2306c49174a245d289174a244de89174a245d289174a31efa3dd1923db47b232000180802e9448805d28890405026120808432eb44619c922eb4481bd118672460d0922eb4461bc91834263cf479a040304bad18f2c08006f241864180a10805d689100050241005830ca48832b245d689175a245d689175a244dec9175a255d689575a254decc7628ebd1d69080002eb44c830060204005d68910a04c241008995922e9448ba51226f6489959226f64cba51226f6489bd932e94639d0137b26406020cba518e6404dec990191caa39319239b472e420401000180137b244160a04050261208075d288c32924c10652421949226764899d922e144a99d92a6764cb8512a676636b46d242040099d9320b01000026764884c2410089959) else (0xaaad11865249055d688c329255d689575a2306d49575a320e81044006f44480018652460d892aeb4641f0a041949041900020ca48037a200220309040160c339220cec9575a255d689575a240da4903392206c49575a255d68903692206c4c82a904d20881000061575a215d68c81e040000195906190602c142104040da48175a230221409848201575a230ce4930419c9086524a9bd92a6f64ab8d12a6f64a9bd92ae345f9024fc816901c84060200055c689571a320281000026f641864160a04055c688137b22c221309040))) else (if k ≤ 5153 then (if k ≤ 5126 then (0x10672421949) else (0x345289514a2545289514a2545289514a2545288d32b2dcf7a2018005d291004018082813090445288d14a245d289174a245d289174a255d289174a255d289574a33dba7b54f66101027b1000c01006020a04c241134a244d289136a244d2c9134b244da88d32b33d4a7a708009b5900100200c04140984822294468a511ae9446ba512ae944aba512ae944aba512ae9467594eae0004018080ae944c8200ae944884032694489b59226d6469b599d3d3a6a74b00040100602029a512210069b591a6d4468a510ae9442ba5112e944aba512ae944aba512ae944aba5199cd33880010060202ba51320802ba5122100cba512a6d666614cca998d334a6670001808080536b264100574a244201136b244daccc560a6d650814dac9900014dac9108024dac8536b214d2c9974a265d28bf2919f949d29290800080302ba51320802ba5122100a9b592a6d665210536b2840a6d64c8000a6d6488400a6d6429b590a6d6409b59)) else (if k ≤ 5154 then (0x1aa9446aad13574a448ad1220eaa524aa949154a24ae948404aa5122100c5d6912294488bd68aad1cbd6860220018081554a4c02aa94900755292554a495529acec3aa94982b3f567a40567230040600c040d74a24022ab448aa5122a9448aad12556a48aad11974a4c5d29acc55978815998155293009088055288805552902190600c0414098482975a4ad9493174a448a513174a6b2b03010442014bad22452891048a5100080555291219068a59ac8c25d28a004ba51300974a240ac8435d28a006ba51300974a24022e9448ba5122e9448ba5122e9448ba51226566b0d5616305612ac1c202020005d29000401808281309052e949174a245d289136a245d289174a244da88d32b254cac94ba5245d28990a5d29ab2d56481000ab4d567aacd0204005d28800c825d28d5a2040174a220220308015d28890c030160a0a04c24210a995922294488a51122d4489959207526a891132b2083208089959022944481452888088245ac800a04c2410068a5912e9446ba5122e9448ba51a96425d28a102ba51320004ba5122100aba51a92c35d288d74a234dac9574a352380ba5132002a49549ea91400040d74a3528aa4d0801064060c05828420974a244201132b264d289934a234da88d36b234cac8c3a9234d2c8936b3506aa0b192a09000202c420134a24410020a04c2410069b511a29644ba5112e9448ba5122e94694d0974a2840ae944c8000ae94488402ae944aba51a5054a1a947528aa4fc84000201825d289904025d289108034cac9136b244dacd252a4b5495a9272100008080936b264100936b244200936b224dac89369254dac9536b3428a85950aaa15d429908080004049b593208029b592210049959126d6683d0936b2840a6d64c8000a6d648840126d6429b59) else (if k ≤ 5155 then (0x62eb48d54a2442975a4755291aab446aa5122a944755290d54a42aa51b4040c040154a22402a944082002a94400502612080442975a4a5969122b4468a512975a460b510a2944a0001a294448345288109848201108d9592554a4755291ae944955291d54a46ba515ecfd0117b3ec24b3e40430030103aa9490035529101409848222006aad11ae9448ba5122e9448ba511b652465d29b39d672801676ace908061678805d2920042cef59d6200901552902190c00c0414098482aa944a5d292974a4a5d29b37c0c3200085d49040a0ad9491aab446aa511a2d448d9491aab446aa51b38c0c140806aad1120db29235528d9c2060154a224100200aa51020554a20028130904022183a9260ca48d14a2345288816a23452884329208281309040220d74a242e948d74a242e94d98eb30c00060210845d288d74a235d28d992b31420b30400060206ba51220d74a224201908995922ab446ba511a6d44aba512ae94469b5928752461d49b28420ea482108001ae946ca5593a000206ba5122594eb27c001ae9448834cacd94610020186402e9444830160a0a04c24100699592a69648995932694469b511a6d4469b5112656401d49000405024ca4820a048100b08040cac8d14a2241ae9446ba5122e946c470d74a235d28d8921ae944c9622ac43190000c042104035d289108034cac9575a235d288d36b255d289574a244dacd85eb0dd615ac29586ab0b400080306ba5112e946c2702001619ac3102009b5900030c820420574a244180b05050261208034cac8d36b265d288936b234cac903a9234dac8d36b35f9abf11902004dac83010840a6d6488002813090401a6564a99592aeb446ba512ae944aba512ae944a9b59ae84fd73a7eb9f000200c420d74a235d28d7360400009b5906190602c1408029b592213090401a656489b59226d6469b59ae655cb9095ca8c8100400069b592210069b59) else (0x2175248aad121652485d4922a94440b41182d4425d690406aa520aad48200870160904022ea48cb29205528800481aa94810a0282211b2924aa949174a24aa949174a242e948d36a245d2892aa52bae44026d444800060cba9245d28dab2000d36920c22e946d5b0006ba51180db2936ae8400c280174a21022020e064160a098482012aa5255568daae22ab44884556889000202ae94461b5110652441d49106524619492065240ba511809061b490075241005d288900ba51180000ba51020808840280b05044cac9175a245d289136b245d689174a2306949174a245d28da82b4fc64026d648800061174a230694da7ab4e4443200089b59b51d6a2ad431904004cac9106030694da76320001808420174a204160a0a04c24100aba511a65648bad1126d24699591a6d2481d492265248994902e94420442ae94449b4906003a9208b4dd69a85005d289102000320174a22418080a048200b0cba512065248194922e94441949140836922c221009844cac9136b245d289136b244cac9136b255d288c1a1368ead195a2eb4540c0400109688ad1b5a260004009b590619009b59220b05020281309040)))))))) else (if k ≤ 8196 then (if k ≤ 6211 then (if k ≤ 6147 then (if k ≤ 5219 then (if k ≤ 5186 then (if k ≤ 5157 then (0x81949206524b55292ae94481949106524819490554a4200aa948100050261208840) else (0x22ab448ba51226d448ba5122e9448ba511b656465d6922e945b6c8171e840106ee3f5c76101006d9590174a48010040174a20402e9440064300c01828281309056ca49534a244d288d36a242ea491b29224d28dc72b8dc280609b29208120934a371a809b51140136a208060934a224100134a204220936b2002813090401ae94485d291ae9446ba511a6d648ba511ae94469b59b88d70eae1b02001712ae215c3e040800ba51001906ba51b89c05d289001044180305035d28890a04c24210a99591a6d646ba51126d6469b592ae94469b5919752469b59b83d7068417048000c19752449959b82c20320210805d28890202c141409848201532b224dac90089959226d66db50936b36dbadb35b62040002084126d64c820126d648840126d6449b59)) else (if k ≤ 5187 then (0x42eb491b292355688d74a2355688d74a234da891b2923aa94dddebbb40c0401069b5122e946eeb5dce0003045d69bba424040174a2042808bad205d2889060200175a42070160a0984820110755291ae94489b592554a46ba5123656485d292a6d46ed75da6025d9ebb2c24200c075529105da2bb1c20bb0c00bb6576688176284176aaec91004844026d440808321801828281309042ea491b292355688d74a234dac8d74a234dac90ba5246ca4dd5ebadd7568002801752410200611b29235d28dd62040804ba51000974a2242554a6eb502aa5224105d76bae424bacc20140155a200036524100c220174a204180b0a04c24100c856ca49574a234da88d36a256ca494ba9255d288d55a234dac89b29228126d640056ca4c606ca48a08974ca3ba6c440600ba9228000955a205d289204810340b04d949041904025d2881060502610085d492265648bad11ae94469b591ae94485d29217525fb9fc000803049b597ee7b5cee040004ba51223f73c800fdd06105cfa0004049b597ee810802044060c0c824dac89058502612080841a656469b592ae94449b591a656469b591a656469b59187526e75083a9208b9cd73881064420174a244080005020281309040) else (0x36ca48cbad23aa948d74a234dac8db29232eb48eaa5235d28de4e026d640804dac8005804dac8305035d288136b22c040904050261208840))) else (if k ≤ 6145 then (if k ≤ 6144 then (0x2394468ad102294408bd12a2f44a8bd12a2f44a8bd12a2f44a8bd12a2f44a8bd16db403660330465c8406588004008030a8bd16db40366032fc65b840657800400836da01b30197a32d42032b4002036db66628c06618808032ec2050196600040180818140584c1412088bd11a2d4408b51022f448ba5122eb448bad122eb448bad122eb448bad12aeb448bad122eb44abad12aeb44c930004010061175a255d689575a264880020081575a255d68991e00080c9f193a326c64c8c97192a00080806040040180802eb4408a018140584c1412089bd1226b6489bd1226b6489bd1226b6489959321c6428c8319021018fe00100c08008140184c0412088bd11a294408bd1022b446bbd11ae944abad11aeb446bad11aeb44abad12f3c05d68a100055d68979a02eb4508002aeb44bcb000bd517a62f440010040180802eb44c830160a00bad122100c9ad12a6b64a9ad92a6b64bbd1535b254d6c976e2ebc0008030a9ad92ed45d6800102ecc5d58005dd8bb9176200080200c040135a264200c05828026b4488602a6b4469ad91a6b6469ad91a6b6469ad91a6b64b5716aa2d4c0010040600c160205004d689108034dec8d17a2045a88114a205da88974a225d289576a255da893da27ac4f489f113de00040180802ed450805da8910404032e944cba5132e944cba51275c4e589c9138e27544e680010060209d313a2273c0c040174a200420800ba51320c0582802e94488402a6964a9a592a6964a9a5926344c389851306262c4c4800100602009a594208009a59320c05828026f448840226f6489bd9232404deca9009bd9420137a2440010049ad9126d6408bd1023b440bbd102eb440ba510aeb44abad12aeb447130e221c3c38b8715000200c040175a28402eb448820201974a265d289974a265d288dfa1bc437786ed0df61bcc00080301037c86f70dea060200ba51002104005d28990602c140174a244201935b234d86950d221ab4350869f0d3a1aac35180010060206a90d4e1a940c040d321a5c0c1a4c08002104030160a009ad9320135b244201537b254dec8bb2175c2ea85dd0bb6000401808026f650804dec9104040226f6489bd911d404deca9009bd9420137b2440010029bd902696409bd9023d44e9a597df0aec15c9f0adc0c042900015e9f7c18080ad415982b103050f855e16055a060200084100134b2640269648840326b64c9ad90aa415382a505460a840c042900004d6ca1009ad9220808054c6c9531b212c825704aa094c1288180852000098d9420131b24410100098d9026964098d902656409cd9) else (0xa3b442aa510a2944355a912294428e511554a46aa51122b4428ed16b942aa94a80555294006aa52401d54a4b5da91a2b44c824568851ca2bb57a5dac735925dac5011400c0435825dabf01018bb576022ed61848d5c8080c0420058280d54a4c01aa94900b55292d54a4b55296abcd569aab35666ac4a008030102aa948aaa52d549aa70901808400aaa5260180b0501aa94900755a91d56a4755a91d56a4755a92556a5aa53546503542400eab5260080c0182c040a06aa512012aa525ae9496ba52d4882aad1201902aad1102102aad122180d5da91a2b4508245288514a2d429a8335126a1cd40808a0060202ba51400174a2402aeb44abad12aeb45a7934ee69d4d3e9a7b280200c040975a225d68b4e602eb44480c042004bad1300c058280aeb448055d689575a255d68b4961aeb4500d2486bad140348e690c80693cd26940d229001006021a410175a24402eb444860180b05035d689008aa512554a48aa512554a48aa512554a495da92d76a59d933aa4033a2301154a2406774ced99d72019d31819cf101401002a944408402a94400a418140184c0412088ad1222b4488ad1222b4488bd1222f44a99592a6564a5d292974a4a5d2965b4cb58100c001115a2445689515a2cb8840100614ba5244568990a8ad165cccb78404065e4cbb8c0cba880100602008ad1002114804568891000aad48114030280b09828240d15b2145e88017a2c9c82ba51500574a28002e94480c9b84ba51500974a2800ae94480c9586bad1500d75a2801aeb448045d289174a245d289174a245d289174a2c7c98f72818f52018f331e22031de1018004da900040a00c260209045d289174a245d289174a245d289574a244cacb082614c55d289174a245d28b08e60fc00080300ba5132080aba5122e945845307a000404055d28b096610cc1d800202030a2613cc26880c2484060080301005d2889100a402e94408a018140584c1412088a5122294488a5122294488bd1222f4469959226564a1d2922294488bd12a294571708008b590004018445289514a2b8a84000e9480020b8d971308171f2e3a5c64202004008b590003010a40229448860022944488018140584c1412068bd10a2d4400fd10aeb444ba511aeb448ba5122e94561f0574a2a402e9450805d2891000402aeb44abad12aeb44abad1582455d68abfe02eb4508002aeb455fd0175a284002c0657ec00581cb0296010004010060200bad132100602c140575a244301132b244dec9535b244dec9535b244decab8656ecad9800200803089bd956fcadb95af000400c5704adc95b100040ae395c52b7a101015b50001810040c058280a694488601a656469b591a6d6469ad91a6d6469b591a6d654e729ca1029c600040600c160205004d28910803456c8515b2005e88575a215d688975a245d289174a29c482ba51520174a28402e9448800201574a255d289574a255d28a6f64dd49b9937126f24ddc00080301005d28a104005d28990602c140174a244201974a265d289974a254dac9974a29a180ba5132000cba514cf405d289900054daca67202e944c8004d5c9aa9349268a4d2c9a99347001481004269e4d449a68100c4d0499d81099f81800420800ba5132100602c1414098480ae9448860226f6489bd92a6b6489bd9226f652e10137b284001137b296e809bd9420012e725be4b949718000c026f6508200802009bd9320c05828026b448840126d6429bd90a2f4400bd102e9442bad10aeb448bad122eb4514b0575a2a402eb450805d6891000402aeb44abad144e489b913d227644d4a4000301015d68a100bad1220808065d68a216441488e9111221e446c889910d290000c04221244648838000c445c88180088a910100018084208058280aeb44c805d689108054dac9536b254daca18242e485a90bf217642dca4000401014dac8536b285e90b300020084208029b59320c05004dac9108044dac9136b27f5829b59520536b284026d648800200536b214dac8137b2007e49936b275f8ead1d463af47598eaf1d6a3ac4a4080200075c8eab1d4e3a942c04000ebb1d6e041d520003108301408029b59320136b244201532b254cac9cf239d47388e771ce65204010000a65650804cac91040400a6d6429b5936f414daca9009b59420136b24400100299d9026d64099d9)) else (if k ≤ 6146 then (0x48ed112a94448ad11aab44d5da9122b44c8247688eab526aed48aaa52643175a448ad1320914a255d689575a2bc1c2838cbc1be02280180812eb444bad15e0dd0920db0101808400975a260160a04bad1200eab523aad48eab523aad492ab5306a8755a94041b2835ca0834c80080eab5260180305808140eab52402554a4c5da93176a60cf0955a240320955a220420aaa52443018bb525aad498bb5262ed48914a262ed4c19a06020c8403176a4c5da9022d441800122944c8201229448824528890c084102f4420fd1832425d28a804ba51400974a2401aeb446bad122eb460c7418a5004018081aeb450025d689008bad122eb448bad122eb448bad122eb448995982ad054901053a0a5100c0a00174a4401028030980824143b5250ed4943b53026a04b02018a4001155a2455689155a2455689117a234cec9133b2455689155a302ca05308020255688004aad122030a1da912ab440102b84aad1100155a200320955a244813d02480102da05108205f40aa201906102e80aad1201101808300aab522440140584c141210844cec9133b250ee4943b5224568992017103b9208022d44c8045a88001884100915a244300817a2107e88974a235d28901b5245d28bfde12e9450825d289904ba51000804ba5122291fcb0d74a235d289574a2fe19fc73f927f4cfe280008063fa27f3cfeb9fcd080180802e9440084180d74a235d28bfb27f5440060200ba5110190a02c140d74a244520d33b234dac8d36b240e849934a240e948934a2641a6d64c9a517dbc007e0cfbd840fb98000c083eea7db4007dfcfbb840fb88000c7e14fc08c8fbe9f792104000e948002008161314830140934a244200d33b2245ec88040b51082f444ba5112eb448ba5122e945e7d0974a2a412e9450805d2891000402ae944aba512ae945e6d3cce7994f319e6b3cc20003010a412e9444ba5179a4f2f8000c042104025d28990582812e944884022656489b59226d64cba5132e945e370174a264003c8278fcf1d9e493c7a000401024dacbc8e78e400083c8678d400792cf2284010042114825d288136b20c320b09830140974a244200932b224cacbba2126f6449bd9774cee7800100429049bd9420935a2441010049b59102f4400b490aeb444ba5112eb448bad174fc25d68a904bad1420175a24400100aba512ae944aba512ae945d2b3a5274c4e969d27290000c040974a225d28ba5e749400060210825d2899058280ae9448820201975a265d689975a254dac9975a2e7b80bad132000a9b5973b404dac99000e789d0939fe73f4e7c9d0739f60004010a4740ce7a9cef02000e829d01021cf30001884100b00bad1320c05050261202bad12210089959226d6489b59226d6489b59722424daca100044dacb90a126d6508007234e459c872900024dacb906002102008126d64c830140536b2441010049b590a6f6421949326d64c9b5932e145f6f04fb7727dbc53ede39bc32901808003eddf9bbb02000de49f04377a000310830160a04004dac9909848126d6488402a6f64a9bd92a6f64a9bd96ed4dd89bad37666ebca4080200024dec8937b2dd5809bd9160200084126f64c830140137b24410100499d9126765b5b0933b2a41267650804cec9100040126d6449bd9) else (0x72ef48d14a2643175a46aa513218bad234528910c5d291aa944c852ef494bbd252ef494bbd252ef48017a20c322100020102f4448ad12811020fc1226764755a91d56a4755a91d56a578d54045e353092351011003aad4980182c040a0755a920280a5da92554a46aad11d54a46aad11d54a48aad12976a6341002347468a20468610190a00c16020503aa9491075529121810850e94943a5235528943a5319d818282077241084001033b2355288d54a2355288d54a2305a8943a5319e84119f88850060b01028200d54a224321033b2545289433923452891020b49000b080107e08d74a2406d49174a235d288d74a3193a32508232300018081ae944c835d289106ba51121010840ed48d32b235d688d75a244da8903b53188a30b002317461e8c2400100201835d688d75a318aa30d0801808320d75a235d68c626060175a22004110a02c140d75a224202106195920772460bd1182f446195908772408ad13200008ad1220c05084100d15a224102f4420b411aeb4460d291ae9446ba511ae9446ba511ae9462c70d74a2848b15161908001ae944c80c1602050201ae94488a4183424aba511ae944aba511ae944aba51226d6629f45568a8514e81000060d74a3154a29b00019153a2990022af454a10452e00030108412e9444ba518ab51518400c041900ba5122140584c1412080a41a6564699591a6d6469b5932e94469b591a6d6460d8918362460d8989b5131a261020000c89a512fa25d02001135a26702009b5900031082c12e9444ba51899408026d641804dac8005864520c00ba51221409828240808054d2c8833b24c1065646ba511aeb448bad11aeb446bad11aeb446bad187f50fd9490fc90835d68990182c040a06bad1220008055d288d74a255d288d74a255d289537b30f5a1e543c687850f4a1df00018085243b6879d0eea1d9020000c02e9442084100574a204dec830c850026f64882c260a090401a6564899591a6f6489bd932e94489bd986cc44dec8d37b30d8a1ab2102000226f661ad434e420021b7436a42435e86a4840004010a40ae94409bd9161906004dec9109828240808034cac8d32b234dec8d37b264d6c8d37b234dec841b130b2a1632114810180137b2442602090002008329210ca48d37b254dec8d37b254dec9975a254decc282853d0a4a1454296851ca408020010a6a143427e0400009bd9062105804dec9906004dec9109828240808034cec8d33b234cec8d33b234cec8d33b3093a125292123210699d9320406008140d33b2440010069bd9)))) else (if k ≤ 6177 then (if k ≤ 6149 then (if k ≤ 6148 then (0x4a8d494bad2445289114a2107a0841e824452892a3531fe8000c0175a41070480b0500a8d494088402d56a4aaa512874a48aa51102d0440b510877241010ee4940155a9121c05025528803ad228181905840082f04819492076a4755292554a4755292554a481bd118652578fbc448fb4245e3eb110411f48004038030980824190c0555688c339230ce49555a2305a88c33931f38619c904110aaad1102d2418205a4803a925004000155a9121c05810ea482ab5244180808028102d4440b41106524a02822eb448bad122eb448bad122eb448bad11836a63d747aa3247a68f44640021009b51220309808240808055d688c329230ca48c1a1245d688c3692306d48c1b931e4a3c70223c1000600c22eb463c3477e000223c500369208006f64000c321405084086d240bad1281104040161975a220cac930419d922eb448bad122eb448bad122eb448bad11034263ab475242474a8e8c84002923a70136b200320136b244061301048101008995922eb44abad122eb44abad110342489bd922eb448bad18e4404cac990180810342638f470e8e1408000308bad18e2d1c0800088e351c48111c1a37f020000c421137b214decc6fa040000bad1181904050520137b244160137b224260a0904032e9444194918652461b5910362461b49206d2461b598dbc0832041b1205d289902030420a001b5922000804c106724219c9226f64a9bd9226f64a9bd922eb44a9bd92aeb463673f1b29f8d8c0c040014845d689175a31b081000026f641884160175a264180137b244260a09020201136b244dac9136b244dac9971a244dac9136b31afa35d46b6422902030026d64884c041200040) else (0x55d689575a220ce49309020cac9574a22068488329215d288c0884c1065a421949)) else (if k ≤ 6150 then (0x219c9) else (0x1114a2445289114a2445289114a2445288932b202e9490020500613010481a29448ba5122e9448ba5122e9448ba5122e944899596db9ebc609eb440404f561028005d2900040a00c260209044d289134b244d289134b244da89136a234cac94ba5252e949132b33d28299590409089a51226944699599e653c9840400802089b519e7d3cb8813c8840089e853cd8813ca8413d1a79d1001010060134a2243021029b599e3c02e9482009a594204000a4026944088018140584c14120a99592a656428a51220516b220300d14a235d289174a235d289174a235d288d74a235d289174a33aaa7530827510002030060b010280ae9448840226564aba51226d64aba512ae9467310174a264004e72226d64aba519d0d39da733000400c041574a339fa7370001939ea7474e82100327350001035d28ce929d14400619020a414120602c0ae944886022656469b591a6d6469a591a6d6469b591a6d64699599c0537f840400075240010180305808140534a244300d34b2345288574a225d289174a245d289174a245d289174a3337a66d000200c040574a2840ae9448820201574a255d28cc9a992532fa6554ca29975329a64f020000c524cb2996d32b8100c0ae94664b0300ba51040010820180a02ba51320b02ba512210089b59226d6489b59226d6489b59987c04daca1001314a6234c42989d3128000c040536b2841004009b59320c058280a6d648840126d6429b590a6964a9b592a6d6651f4a22947528ba5154a260429000100a6d6651b4a32044a1e943428942c080004108200a6d64c8300a6d648840226d6489b5993ac14daca9029b59420136b2440010029b590a6d6429b59))) else (if k ≤ 6179 then (if k ≤ 6178 then (0x1aa9446aad13574a4d5d291229444024568890c85ae948aaa523aa948eaa523aa948eaa523aa948db2d3596815d29302002030060b010281554a480642975a46aad122a9448aa5122a9448aa51ac9d5928400c1175a6b290154a240220c01022e94840a02c140aaa52243214bad252eb48516b22c000915a24422e9448ba51ac7d58cab1b563aac5c04040304ba5112e946b155626125622020301080500974a260160a04ba512011b2b23aa948d74a235d288d74a245d2894ba5246cac8d74a280ac15581ab010200957e84ba51020d74a260abe435d28982aff55f61255eeabd444300c01080060974a240320d74a220280b09828242808aad122e9448ba5122e9448ba5123652485d2922e9448ba511a6566abd18005d29200401045d28d586aae460aacc40aabd556800200410ba5252e94d562040808ba51ab1d55faab7100c010ab1555daab5100c034cacd582300401005d28880c80aa948100ba51000c0188440140584c14120ad9492a294488a5122296468b512974a4a8ad123652448ad11209b292081414ba5254568d50e236524102452891b29208aa155418100c220a0a5d29aa0553f850045a8820181452891040642974a428a51320116b20c000114a224200114a20442140584c2418089959122b4448245a48914a244200974a235d2890ba5242e94d476a8d551981000062906ba511ae9446ba511ae9448ba51a8e415d289900ba51220974a200101174a351880151faa37082a41547a201906152184ba51300174a24022020a00c160a06ba5112210899592ae944aba511a6d6469b59226564a1d492ae94469b59a7e54f98001006103a5225d2899069b591875269f753de005402a7ec20062101055d28d3e200540aa7fc20a7d40006540ea80c641075269fd21001d29000801010160a14815d289108005d28890605026120c044cac9132b224d2889049b59100936b200200d32b2245a89004ba5112e9469371174a225d28d266a4d549da931000100c12e9444ba51a4f549c8414978000c042104ba51320b05025d289114948c889b59226564aba512ae944aba51a42c05d2899001488a9155226a48548b8001006521aa46d48480008a47d492a91d0801148780010420a04ba510a6d669230174a22008030c82c26120803012e94488a420752469959126d6449b591a6d6429b59126d668c55186000136b284080c058081408049b592229049b59126d24a9b592a6d64aba512a6d64aba517c2ba513200284d3f4249fa12c00080314941f9fa115420810007e843001fa13c20a11c000803060840a6d64c82c281309024dac9108044cac9136b244dac9136b244dacd066126d650800a0ed41ca837506a042900024dac8936b3418810004204049b59320c05014dac9104040126d6429b59) else (0xa5d691d54a44aad11aab446aa511aa944755292975a4755291259fe002d444820040016a2000613050482011085d692165a46aad11aab446aa511d56a488b512165a485d692175a6cd30116920800030755a91d54a6cd908008b5100030555291212aa5366b8155a912082cdd59b61259aa1003005d69180154a2000411005d290810035529021c0584c14120c0642a2b4485d492414b292345688d14a2345288816a242ca48d14a212eb48114a224040416a2045688c0182002294408701613090402210ba5235d288d74a235d288d74a254da88d32b365dacb5102cb1595a00082cbf5972305966b2bc202011069b51b2f565b8c004cac810a004da890048803803098082419085d292174a46aad12174a6c890305032ea482108002365246aad11ae9446ba511ae94469b591ae94485d29b23d642800201ae9448835d288901164d86ba51120db29208b26564884164aac8b0808964bac93112c8d0801005d28890816438000c02e944085016130504830190899592ae944aaad11a6d4461d491a6564699591ae94469959140908834da49574a224dacd8d6b19c000803041d49b1a563280020ea484001d49041905015d288136a20c220c00ba51120800ba5102210a0482610081959182d4448ad1080c169220ea48c060b490dd4a4a004141106ba511ae9446bad11aeb446ba511ae94464d29b10561f8c884026d64880c26020900020101a5240694901a5360fac13000200c520d32b235d688d75a235d288d74a234dacd84a1ae9446ba51b06c35d28992c0f5816320004008b03560a809b5900192c1d5822005846b06420045842b05c2002e9442064180308024dac8574a230220174a224280b09828241810834cac8d32b234dac9574a234dac8d36b240ea48d36b255d288d36b35f280ba5132002bef57d23257c6000a058102ae946bed57d60657ce320b041d49af8464000210805d2891060502612040402a696449b49260c1a1234cac9132b234dac9574a234dac8d36b35c3869b5932002b8b5712ae4d5c680010065706ae055c7ab85000202cae4404dac82009b59000310834dac8d36b35bf8100002e9442064140c009b5922130902020290699591a656469b591a6d64cba5110352469b59ad9d5b28c810026d645884026d64886c041200040)) else (if k ≤ 6180 then (0x22e9446995922eb448ba511874a48ba51b49c04da48901005d288c009b51021100030e94903a9220ea4da5e1075245020ea482108000609369234cac9175a235d68da5a026d64880c001136b3699ad2b0006020ea4822d315a52000136b20c02e9446044140575a205d288a04805d288104044ca48174a2440aeb440ba51140800bad100040a06416120804c2ae9448194920652481d4922ab4481d4922e9448aad122e94401b4916120004410652441d49006d244800140836920c341904040261132b245d689174a2306849136b244cac9174a2f8132b264060208bad122eb46d0d0136b264060008ba511034a48ba517c1064000c1a936879f7c1808b42d684818006948200030b414fda0e000c009b59060174a210320b05020282108ba5122e946d0302009b59120136b204000536b22c221309040) else (if k ≤ 6210 then (0x46ca491b29246ca491b2922aa948aaa5225d288136a20c040a008243020085d692175a485d692175a489b592175a44aad1026d6490001175a45030060b0c88412ab444ba51126d444ba512175a5bb8cc28b8c408060974a225568b628060904ba51b8bc04da88a01805d28890402c02e9440850261204ba51001108035d288d74a235d288d74a235d288d74a246cac90ba5235d28b6d982e1510005d2910041bb84c40b844206ee19182e171002006cac890108402e9440802e9480100302803098282411b292455688d74a245d288d36b234dac8cba9254cacdc0e12656410442174a485d49b7dd6f6adeb0a00002ea4820400cb7fd6f9adef0204025d28802dfd5be2105c02b7d420080136b200060974a36fdadf90a009b59100308864200974a3702ae030a00ba51200304805d288110830280b098483015b29256ca495b29234d2c8936b36eaadd3090200c1b652450401269440844126d6440602174a485d29217525fb6ac00080314844cac8974a224dac9175a2fdb4eb68c08003f6d2800fdb5e105b52000401825d288936b2fdb5a100401864240c05825d289104ba51121010850ea4943a936d0861d49042900024daca1049b59) else (0x1b652465d691d54a4755291ae9446ba511a6d66ea92f7538480c5eeab032ea509010bae0cba8408ba7c24102e10ba8c04ba7400280b09828241108046ca49174a242ea48d55a234da48eaa5236ca48db2922aa948db29228020909032eb48d74a235d2888bad205d288901028220cba9242eb4dd221975249004dac8a018001aab4469b591a6d66e930a04974ba3064628ba5424185d1e026d641804dac8a009b591200090440175a4100aa948105820281a0c84c2011b292455689174a242ea48cba93730865d491408ba92084200049b59126d646ba511ae946e5b5cd2b95c00040974a24402e9444820140d36b236ca4dcceb96400026d648820126d641828236526e6f01b29228221155a3732ae5f00019735ae5d002e6d032e6311090201554a40ba51240900d949040405805d28810605032130d040)))))) else (if k ≤ 7202 then (if k ≤ 7171 then (if k ≤ 7169 then (if k ≤ 7168 then (0x24568811fa2445e89117a2445e89117a2445e89117a2445e89117a2445e88d30b2db66558c08032a4405002b95220080c0e00c161b01028340d17a2245288115a245d689175a245d689175a245d689175a245d689175a245d689533b2db6a06d006468c8b100c89080c0c00530a40010181c0182c360205068226d4489a59226d4489a59226d4489a59226564c571134b244d2c98ea31b46328c5d080c5500080600803089a5931cc6358c6318b610100c06298001031c46348c6118b21018a200100c063e8c7718de319c403018be10200200c043108995931ec63c8100c026d450004da89804804da88114030380b0d828341116a2445a89116a2445a89116a2445a89116a2445a89116a234cac987230dc61a880619840600076a40080080c0e00c161b01028340d16a2245288114a235d689177a235de89177a235de89177a235de89177a25e48bc7178a2f0c00101002030060b0102802ef44c8601ae9446ba511ae944aba512ae944aba512ae944aba512ae944b8b0174a28402e944c800101574a255d28970a02e9450805d2899000202ae944aba512ae944b810174a28404000405d48ba717262e245c38b99172200040185c18b97171e00040b95171a0017462e6c2008030105d28ba1173e2e740c041000ba51102118805d28990c005d289110030160a00ba5112280a04c241c0d8681a694489b591a694489b591a694489b5922636489b59226d64a9a512d2c5a18b3b00040400803089b592a6944b4916822ce400101002054d28968e2cfc59b800202016a22d3c5a68b450808059e80060080301004d289110030380b0d828340d36b2345288917a2045e88975a225d289176a245da89176a245da89176a24f389e5000200c040176a2a402ed44c820301576a255da89576a255da89576a24d880bb5142000abb5126ac05da8a100055da8934e02ed45080027144e189b7136a26cc4e089b9000200c04137e26f44dd8180826bc4d68184d481000520800bb5142100602c14140984802ed44c8602a6964a9a592a6964c9a512a6964a9a592a69649811534b24b2809a5942000a9a59257c04d2ca100054d2c92b6026965080025fc4be896d12ea25ac4b4896703010006212e625c44b781808258c4b08184ae810005208097b12f225dc0c040134b2200269640084200c05828026964c860281309004d289110070361a089a5922696489a5922696489a592269648c10134b2a4001134b245f809a595200089a5922f400231c46288c300040100602009a5942100602c140134b264300936b224d6c8917a2045a88177a205d688574a245da89176a245da89176a245da88e1a1c2c00080301005da8a900bb5132080c055d289574a236c86d30d9e1bac36f86dd0db61ba437080010060206e70dca1b8c0c040dae1b540c1b4408002904030160a00ba51421000ba5132180cbbd132ef44cbbd132ef4468f0cd2198c32f86710d0a19bc336866b0301000620d1a1a0c340867f0301020199c33281833081000520c058281a2c34486870301033e867b0cf2060a06770cea160ce6060204005de88010840281309005de8990c054d6c9535b22e085bb0b6e174c2e385c50b8617442e480010060205cf0b9a172c0c040b7e16f40c16e408002904030160a009ad94210009ad93218089bd9226f6446f08da11ac2398471000200c040137b2a4026f64c820300537b204dac8137b2045a89935b264d6c853e0a7414a829305220a3c0c043100014d8299052e0602028d05160a240c14050e0a142c0a0c0c040014820026b650840026b64c8602a6964a9a59093c12682450486090411f818086200024b0492091c0c04047a08ec11c8182808dc11a85811981808002904004d2ca108004d2c990c044dac9136b244dac81b6026d658804daca9009b59320004060026f6409859026f6409cd9) else (0xa3b442aa510a29443552912294428ed11554a46aa5112294428ed12556a4955a92556a5a9b0aab52a06a642aad4a81a9f353a6a5c0460352a6a4c2450030102aad4a00602c140aab52601d56a4b5d292554a4b5d290a2944c814528880c084122d4428e59697cd2c9a7134da69acd379a6901018086034ba6994d2d8080c698cd2b808d339a61091a550101808500b05015d68a002bad1301575a255d689575a2d1684bad140344e12eb4500d1f9a23347668e4d1e9a37010180868ccd189a35345e1203010d149a25021a2b04008a018301a1f0575a224687415d68891a213436223432120301005d68811002c14140984812eb44c03aa9492aa523aa9492aa523aa9492ba524aa948eaa523aa94b3761d54a5003aa94980180867343aa9492aa52ce499c12819b72007552930040184aa94b38e66fca066d4801d54a4c0106714cde940cd9900ce599c32819b920020cd899af190c00c0430060500aab448084380b0d828341155a2455689155a2455689155a2455688ebb524aed49532b254cac9155a24556892aa52cb0995b100c010061155a24aa94b2be3002bb52400832ca6574cac8806065a4cb3900cb18c01006020155291228015529023000aad1102100aad1002906070161b050681a2b4468ad11a2d4468ad11a2b4468a591a2d4468b511a2d4445d29080d15a204cac840c83038030586c040a0d02452c8417a2c98992f326a64ccc96808c0060202bad1500575a26022eb448bad122eb459250975a2a0648c25d68a819213252649cc008323e02eb4448a0060204bad1400c058280aeb44c035d288d74a235d288d74a235d289174a2c7698e90d74a2a01ae94500c7386ba51500d74a2806394c7094035d28a018eb31c65031be400418dd0174a2643003010c01ae9448030380b0d828341174a245d289174a245d289174a245d289132b242ed49174a245d28b06e60c4a060a4806084c0c880c09840600176a40010061174a244cacb05e609c80607cc0b880605000bb52200814bb52c1c983501182d304a40303a30302a60442020306660ac80608c60606c400828148c078000c043118030380b0d828341114a2445289117a2445289114a2445e88d32b244cac943a5254528adde022944c80452891068bd900080a8a512874a4a1d290229450800022944c820222f4488bd15c0cb7a880b73840345ec80018082874a461d295b94b718100c001132b2b88970f2e1a041101850e94ae025bccb7881020062e0e5c2cb849705020c80c5bf4b7f96fb02018b7c96f702008a510819080b7696e90216eb03008a51320810804528910c0b7096df02008bd9060114a28400290602c1431008a5112200155a902280a04c241c0d8681a2b4468ad91a2b6468ad11a2b6468ad91a2f4468bd112656468bd10074a42040181c0182c360205068122d4428ad90ae9444ba511ae94480da91ae9446ba511ae9446ba511ae9446ba5122e9448ba510ae9455ef0174a2a40600040406d48d74a2a422e9455f12bda000815f72bea57cc20200415f90174a260320301035d289106070161b05068620d74a235d289536a244cac9574a255d289136b2ac68aba51561405d28a100ba513200157f0d74a2842ae944aba512ae94558f2af60008018085624acd958b2b0e040001855d28ab265684acc84010062b22567cacb84010568caca840ad5959d101080c042b52569cad695a5180180802e94480645604abe810ac182005d28a1000a4180b050c4281309015d289110070361a0699d91a6b4469bd91a6b4489ad91a6d4469bd920762469bd91a6f654df29b22029a2532c00100401834deca9ba5354405334a64800200629c2535ca67840a6d94d30801840026764c800ed48002008620135a244181c0586c141a0c034cac8917b260122f4428ad90aeb442ba5112e9448bad122eb448bad122eb448bad122eb453690175a2a4001175a29b380bad15200136f26d64db49b2800c402eb454820060200bad142100602c140575a264301575a255d689575a255d68a6464c7c990932d263a0002018c42aeb4531b0175a284001575a298a80bad14200131926564c5c000626524c4c004cd49938409888000c0426660aeb444099882bad110266e4cbc404c9420060200bad10021058285214098480aeb44c86022676489b592a696489b59226d652bf0136b284001136b295a809b59420012c725724b1496192d12582000301096792cb25b24b3420080212bd256e04257606001482c4b5c14dac8812d30536b2204b6c96a88096484010040136b200423106028281309014dac990c024cec8d36b28fb91f90536b200620536b2a4026d64c820300936b2145a88114b205d688574a215d289174a245d28a25e44b4899913122566200018080ae9454805d2899040602ae944aba5143b487390f521e643c487e90ef00018086221d643ec8748000c43e487280087f90f70810e30001808520b05015d28a108015d28990c054dec9537b254deca132425c84990a7212a0004010c44244843908d214a423c0008214242240042bc85184084580010040c050a40a6f6429bd90a6f650ad213e10210a000410a9213610210200216242ac40427420420c00080206028421409014dec990c044cec9136b244dac9136b27f48fe11fba3f9c7f18fdf3100010040536b214dac9fca3f6c000802148200a6d650840180a029b593218029b590a6d6409bd9002d45f3a2cf9cfa7ce953ef9d367ce991d2e0403188007ce931d1e04000ea13e083a4474681000062905828103e7429f04001f3a24f9d0639fc08003e101408058fbe083a7c74e850f820407438e810a0000c421409848200574a2642a6564a995939bc72e8e531cda398c72f8e651cc262040100039a472d8e571caa16020007358e67020e5900018a4180a04014caca108004cac990c044cac9132b26dd8db71b6636e46da988100400029959520132b2641018029959026564099d9)) else (if k ≤ 7170 then (0x48ed112a94448ed11aa944d5da9122b4508105e88eab5262e9492aa52255688955a2355689155a306584aad1320955a24402ab4448255688004002e948c01028341810852ef48914a284083f448bad122eb460c3417e82f5060a0bb010180812eb444bad182e505b84905a8080c042818025d68a00582812eb44c044cac8d75a235d688d75a235d689175a245d6894ba5244cacc146828504f81004061175a225d68c13612eb450005d689801825d688104845d68c13212eb450005d689804bad102092095411e40413a825c24824d0488888018411a822c6402eb448860060214025d689010835d68880a070161b05068601154a2455289154a2455289154a2455288d33b232e949133b232e9494ba5225528c05e0400018455289154a301fa0371002025528880555a922030a5d292556a603d0aab5244300954a24032406680c420810501a881022a03b180c830810d01c8c044060200aa5100211002aad48aab53023818080556a5000aad4980480aad481148a0281c0586c141a0a8ad12a2b4468bd1226764a8ad12a2b4468bd12876a4899d92a2b4600f0115a264022b4488245ac80040545689515a2345e89515a3009a00d08080045ac800600c1a2f460154022204016100116b200060933b200ed49006008160933b200ed4900202830290155a9121409848401c0d868102d4420b5112e9446bad12036a46bad11aeb446bad11aeb446bad122eb45fb50975a2001aeb450835d6899080da91aeb4508fd89faf001fb93f66103f7a7edc40420c1fbf3f76300175a240323f8212eb450005d68980880c041406bad1121c0586c141a14834cec9574a255d288d36a255d289574a234dec903b5255d288d74a234decbe9e7d1400080300ba513208069bd92ae944aba517cfc007d54fa3840fa08000c16021f673ed67da4fb28106406103b5240ed4bec27d4cfa8810207d0c00063eba7d7cfad8100c7d2cfa4810fa68202002e9440084163eb27d5c0802e9444005d288000ba51081908030140974a225d28bec6060200ba51200174a220222900ba51121409848381b0d0601a6764a8ad11a2d44a8ad1122d4468b5112676448b59126764102008772408ad9420006070360a0d040102d4420bd112eb444bad11836a48ba5112e9444ba5112e9444ba5122e94460da9795cf2d9e55000100c12e9444ba517974f2c840f298000c042904ba51420174a244380b0d8283418188306849574a255d289136b2f069e173c4e7864f0a81000063c267844f119e0b00010f129e2f3c4210021e0f3c12040001828520b04ba5112e9444ba5178b4f0f84004dac80018f159e1d081e07001e333c52203c3610030102c14210a04c243104995912e9444ba5112e9444ba5178c404dac9001804dac8805808140974a24412e9444860320c1b12306c4bb967704edf8100006310499d9126d64a9a59126d64499d9126d6469b597724ede80024daca1009a59320802034dacbb8a76ec00126d650804d2c99040ee68499d9423b8e770c84100134b264003624001004100604c140935a2443029049bd9102f4420b510ae9444ba5122e9448ba5122e9448ba51747ce8e9d1b3a46746400060218825d288974a2e909d170001808520974a284160a04ba5132080c055d289574a2e759cbf399e7324e6b9cd339ca7354e688100006399a738ce658000c7384e63800e749cdf081cc5000180852310582812e9444ba5112e945cdd398600031cdb39820039ce736420060200ba51080b05084281009848126d642ba5138190899d9226f64cba5122676489bd9226f65c7338de71f4e389c6d020000c620937b2e35849bd94200049bd9718424deca1000e2e9c6738f671a4000838ee718c007204e3c9c650004010040937b2e2f809bd916001c7538b60038fe026f64402c040137b20c4213060285214090400a6f64c86c3418040d8912656449959126f6449bd9126f6449bd92a6b6469bd96f6c04deca9009bd9420137b244026f64182c36020506800080c0c4126f64219c92a6f64a9bd92a6f65b8737526e54dc59ba7373a6e6cdcc9b9703010c40037466e4cdc79b8d0b010006e94dd0810dc88000c520c05020126f6449bd96e7cdc49b850200004dec8b009bd9060a0408426140904012e94409bd936190499d9226764899d9226765b590933b2a46d5424ceca91b510933b2a46d5cda9988da79481004000499d9420c05024cec9904060126d6449b59) else (0x1d56a4955a93167a420bc10556a4a06410180a5de9102f44755a91d56a44aa510977a425de98d5c0c1602ab52440556a448055288001020301c0c8107a094ba524aad48d54a2355288d54a2355288c17a23aad48d54a252e94c666000d54a2640556a4880c1012ab5242e948d54a2648cdd19aa3310004119c805d291014018400174a460080174a4200aad4890e02c360a0d060421032b2545689515a2205e8903b9234568903b922456891040bd1122b4421dc9240115a264180805810ee4820155a912210e06c3418020b411aeb4481da91a67646ba511ae9446ba511ae94489b511ae9462ff45ee1045e2000306ba51320d74a2442076a46ba513245fa8bd5177800208c1517d881179840648c0d17c880448c1c108c0424060200ba51021c0586c141a0c084207524619591aa9446aa51182f44619591aa9446aa51182f44619592074a62dd0c3a9228002d64000c08752410305e8843a920802a9446064100d54a2005e8830619c9040154a22002a94400442813090401865640aa5120090e06c341810830cec9114b230cec841792202618020fc11ae94460da922eb446bad11aeb446bad11aeb4489b591836a628d450a0045268a2c208a0c00040306bad11aeb444bad18a040c02eb44c800100d75a235d68c4fe02eb44c80010452a1aeb44c9148a28908227d00228f450e10190800c042104bad1221c0586c141a0c0a41a6564abad12aeb4469b591a6564abad12aeb4460d891834a460dc9893d11f80112da25108224100020300629069b591834a46bad188ed125a23d002257448e100206028896512a811126a2490a224502009b5900080182c12eb444bad1894c0812eb462430204004dac8005804dac830c805d68910a005d68891084c24100e06c34180a9ad91067244195910656461b51186d4441b490077246028340004060360832b235d68881b1220694c3aa873d0e681000063106ba511ae9446ba511ae9446ba511ae944a9bd91ae9446ba51875c35d28a106ba5132030110e5a1c943a6871c00060221c5438687450e08000c040174a230420574a204dec830c805d288404070200137b244161b050683029040d8910362619d4326864408000318834cac8d75a235d688d36b244cac9575a255d68c31286650c6a187020010d2a19b432e0408218f431614430a04000182c1aeb461a1430286550c1a17f020002c02eb442020144346867c08026d644004dac8001884261208015d688532b204dac8805864280d75a204dac8b0886c341814834cac8d32b234dec8d37b265d688d37b234dec8d37b234dec841b130b09081004041b1234dec841b130af9081008352440d8985744c4202148000aeb4409bd9261906070360a0d020301535b220ce49b0219492aeb44abad12aeb44a9bd984ec55d689575a2f8137b28406021f84e4fc26e060200109a9f84ccfc25e160200109e9f04426284b4080003050a41aeb446bad17c10001aeb45f84ad0948100002eb442028026f64182c420818850026f64c84c241000bad1020d36b244dac8d36b244dac9970a244dacc2361a6d6469b59848508f94908e90810040d36b308ca11329210d2102108aa10f2921092121174222524216420401000620c009b59321b050681018069959))) else (if k ≤ 7173 then (if k ≤ 7172 then (0x8194920652420fc10544a46064300c33925556892aa5230ce492081d49082d244aad100752490303208098601867a48ba5122e9448ba5122e94460da91836a460da9183724419498ef51dd84005d288408030062114820da48c329245d288c32920c206d4481b498ed44400372400088ee51db81005d289100ba51001404005d288908030ca48174a240181c0c82c360a0d0602ae944419c9106764419d918752421bc902e944606400080c04c1067648bad122eb448bad122eb448bad122eb4440d89226d6440d2910352637946e60046f68ddc20041401845d689175a31ba8411b880008026d641864380175a210420136b244160136a204361005068301574a220684881a9210de48b021bc922043792240ae9442064260833d210ca49132b244cac9132b244cac9571a2107c4841f1244cac9132b244cacc6b2040000b8d1080c108a4026564c84c141a04060) else (0x1065a4219c9)) else (if k ≤ 7201 then (0x68a5122ab448ba5122e94489b5122e9448ba5122656485d2922e9448ba512554a5b6cc13c18813bda7750004080080308ba5122e945b6d00d98277f4eee1010009b59000301044cacb614cac8204842e9494ba5232e94cefa060204045d289174a234caccf163000ba524008021b9e04406db304f0e20041b9e253c2880606e78d1802008060574a33bc81805d288200ba51320810815d28b60c02e9441005d2898048801a6565b060132b20802e94500041974a677303005d29040174a284000c050a4501409070161b0d0445289114a2445288d16a244cac9114a24452890ba92445289132b2345a89532b214568cee21411068b519dbd3b68c810200c0c01456889018445a88132b22411752409959320c010045ac88108145ac800a048401c0586c340d14a235d2890ba5242e94ce3e9c5d38a81000063108bad11ae9446ba511ae944899591ae9446ba511ae9448ba519c4c05d28a100ba51320001835d288d74a245d28ce1e000301035d288d74a245d28ce469c6c20200401045d28ce569c9538e84040084e529c8538c840409cbd396a727100c010040302ba519c440c02e9441005d28a100030141409015d289110070161b0d0a41a6d6469b591a656469a591a6d6469b591a6d6461d291a6d6469b599be537888137584000ea480018081a6d666fb4dea204dde9ba4001003061d299bdd37684137ea6f310108a4026564c800e948001010620134a244181c0586c300a0d044cac8936b2601a29442ba5112e94663b1174a235d688974a245d289174a245d289174a3319a62f4c6e990d31ca635020000c98fc15d288026454c8298f408104c62000314830144c8e0ae9448015d288810850240574a26402e9448870161b0d060624c0a22656489b592ae94449b59226d64aba51226d6489b5997cc14daca1001300a5ff4c26980c000803260d4bf297d408004c3698453078102097f52fd8512fb81000082926150536b220987530ca61702081305a6090a260702040100a6d6400841814098480a6d64c815d28910e06c341818840ea48d32b234daccb2a0a6d654814daca1029b59220536b200101818824dac8934b32819f93fcfca020004018c47e4f53f27da4f702000fc9f2003f28484127e80010060c058a42ae944aba510ae9442ba510a6d6429b597e4ed001f7c41278800107e5050824ef001f7c81283a4f30004010060574a26402e9448805d288906070161b0d060421132b244dac9136b3274a4e149b6939d26fa4dd0200010620536b3272a4e30224d949ae1449aa0400020a4100536b284200c029b593218029b590a6d6429b59) else (0xb5d2912ab44c8455288eba52501554a4c852eb494bad2245688914a23452894bad2045a888028b51220305812eb48c090401556a448642365a48d9692365657abcc0406021802aa948974a24ae949176a2b8aaa5280abac25d28a02aef2f5768080c5eae90117abc424ab9c0406020555295d71255c2020317ab9424ab7c045d72255c6ab7404120301080160a05552912e9457ab6c44ab642406020c07032130902aa94901403aa948eaa5235d288eaa5244da894ba5236cb48eaa523aa948eaa5236cb4d54aaa64604000ba5240080c01845d28d536aa4460aa34401ae944400c2974a4755291b6564a5d29aa8d54f84954a8c044400174a240185552aa7480aa4d54788060aaad550aa9718100301b65a6aa7200200c320cba5354581805d289904050040174a20050210e02c360a0d042eb490bad242eb490bad2245ac8916b21552884025d69140c108a4000806aad122a94488b512365246aad122a9448d949a9dc2556888055529221154a3536848b511010bad242eb4d4eaa9cc08061004aa51a9a408a9ac0c1011b29353eaa7b0201825528d4e20654de041000aa5110110a02c0974a42028a9e4155289000aa511006aa52500554a46024300554a200261203552902200e06c34190ad949222b4468a511a29648d949122d4428ad10365245030220516b220161b0d0602b6566a570db2b204600974a2a01ae9446ba511ae9446ba511ae9446ba511ae9446ba512174a6a2b544e30544a20545ea8b55148c080080132b224420c0e00c161b010283410ba5242e9490ba534e5a9c90a01832ea4821480022ab446ba511ae94469b591a65648aad11a6d64899591ae94469b59a7554e38014ee80ba5110190600c2174a69d3539e040804ba51a714080053daa7854ef81040a7454e681020026d64000ca7a54f5a9e7020194eca9db53ae040300ba51081002ba51026d64182002e9440064140974a225d28d3caa78c08140302ba51200174a220221804ba511265641005d289800ba51200900ba51021409080380b0d868421132b234da88d34b234da88d36a234da88932b244d2c883a9224dac8932b2080a6d64014b8809a51220932b228126d6441d49140134b264100936b2000074a41010520134a224261009030381b0d06022656448a590a2d64984012e94484d2912e9454840694901a5240694d1f6a3ac00080318844cac8d75a225d289136b2406948974a284a38d47ba8e700021470a8e951f2a39400a40d47a84008140c01825d28d1fea3bc20a36c000451e6a37c00a405478841483a8fd1028ed0801146e80028062105825d288974a3482809b59200301015d28880c850261204ba51221814840ea48d32b224dac8936b234cac9574a234dac8d36b224dacd17200752400080a6d650804dac990402c1a6d6469959a30545f9080c126564c8282074a68b3517aa2c400140936b345ba8af0005084a2ed45a90800e94800104c02e944c820081b08030240936b2443029049b59126d4460d0922656489b592ae94449b5922656489b59226d6681d5036a0ad40f80010060936b3407849b5942002809504aa05540881000a0bd40ca813504ea05c00165052060a04010a01d410a80b0002014dacd05aa08c20a03400080b029b59062109830521409014dac9908014dac910e06c341818834dac8d36b2206a48200024daca9049b59)))) else (if k ≤ 7235 then (if k ≤ 7204 then (if k ≤ 7203 then (0x2175a4859691aab446aa512175a485d692175a485d691aab4400b51240305800100c16a2305a88d54a24aa9492aa52205a883080205a88805808140d54a2305a886aa52240d54a425d691414025d690402aa52040554a4602c38110d868301906d9491975a4755291d54a46ba511ae94469b591ae94489b515d7225902122eb91080505ec7111170008009b510203085d295ec7f092c7b012c7958ea1210088bd8de2258da000817b1cc20b20d63b880445c6163e8480c0174a42008380b0d82834190c0455688cba92482365246aad11ae94469b511aab446ba512174a46ba51220eaa5236ca48a2c5d09369220126d240024da48306ba511a6d4495529b16c2018032c5958aa0008ba923011752411630ac5f0300d9490458ae10110500aa94890a1631805d29140174a2200554a488100554a40840161309070361a0c064287524819591a2964b552918652450345688816a2545688c32924828752468a51220816a230ea48515a3629890045688908830002d64002c00752410005ac8304014528810e06820130c0641ae9446bad11aeb446ba511ae94489b592134a46ba511ae94489b59affd5fd8c95fb80050026d64880c100d74a235d288c9a535fa8c800105812b01c64b01444afe5601ac01192bfd080a004dac91080026a48001804dac8901004da88110870161b05068300d32b235d688d74a234dac8d32b245d689174a240ea4883a935e5841d4914083a92085200069b591874a46ba5112e946bc30200015d28910c834dacd7baaf655eb8106422e946bdf57b63203001d29040400ba51220c069b59af255eaabc7000195e9abd1032bc50005030107524115e6829b5900579e02e9440030026d641805d28840c804dac910402c02e9444850421309040381b0d0602ae944699591a656469b511a6d4449b49107524aba51126d64aba51126d645800ea48a0204c0075241005d288910830381a04060360c1a1234cac8d75a235d288d36b244cac9175a235d288d36b2306948c1a92306a4bf5ba800107eb73001fadf420addc0008030602c7eb6b3f5b680030160574a2fbe20adc4001604029b597eb79082b6f001fadec20080c01884280536b234dac8d36b35b481000280536b2440ae94409b59060c0c84c240574a224201c0d86830290699591a656469b591a6d64aba511a6d6469b5910352460d491834a460d49ad8d5b080010260d74a235d28d6be0400009b592619009b591621009b59062900ba51220c0e06c141a04060) else (0x955292554a4955292554a4955292554a441d49006d64c80c161a110001010329220ea49174a220da490329220ea49174a245d28803ad2080008369240ea490329215d288804850106d24584c2065243552902e944502002e9440805d288000ba51080c001b4906110807036190c048)) else (if k ≤ 7234 then (0x36ca48cbad22aa948974a225d288936b23aa948d36b235d288d74a36f49b6c1044b78d6ef81005d289108030140974a22412e94440db6d8a0896f39b22021b6c5024b7956f08516ee810ddbb61411009b5912102dd95bae140136b244100305552902e944500412ab440ba5114000a048380b0d868321808d94922ab446ba511a6d4449b591975246ba51197524955291365249046ca49155a36e580ba51121204d9491411049b59100d74a36e7add15b9a22122dc95b8e245b8a220805826ca480bad220140174a224080174a204201904d949040936b245d28db86b704640175a4902c0175a4501002e9448800262106070361a0c042ea490ba936c7865d49140cba9208520008995922ab444ba51126d6449b59126d648995912e946d995b1ab62c48005b3eb65c20b62400126566d95080102812e946d9b5b22105b0e005b3ab64c20060b0c84c200936b244126d644810181c0d8683021049b59) else (0x36ca48cba5235d288eaa5224dac8db2923aa948936b232e948d74a235d28bf72280005d288c05025d2889009b59020808832ea4bf725841723800fdc9e10042e553e28b93420060c049b59b94cf8a2e4908060f84089728809b59060136b228026d644024026d64082c28120807034130c860))) else (if k ≤ 8193 then (if k ≤ 8192 then (0x47e88d17a2245a8811ea245da89176a245da89176a245da89176a244cec92b95245da89176a2db6a06d006258c43100c3d080c010061176a244cecb6da00c49188220181400ae5488020db6a06d006238c3f100c3b080c0db66279006268c0a0311440080301005da88100bb51003118030380b0d828341116a2445a89116a2445a89116a2445a88d32b230e1494385234cac986230bc61681044061836309c6158c29184a04190186118c21183e30740c0421008b5132180c171832305408060116a284022d44c840520116a244401438526098c11020180456ca9008b51420818830e14981e303408060115b2c4022b654800720116a224500c0e02c360a0d0345e88915a2047288d77a2406548d76a245da88d76a245da88d76a245da89533b24065496d22d845af81000060d76a235da896ee2dbc5b384040080306bb512dd45b68b6508080102dcc5b58b63080805bd8b7916e220180200c040176a2006216fa02ed450005da8980c85bf80bb51500176a280220176a224600c0e02c360a0d0e41a6b6469ad91a6b6489ad9226b6489ad9226564af71135b244d6c9535a258b8b0315de000808010061135b244d6c9535a25888afd0808057480010041135b244d6c9535a25868af915ca00080800c04166a2bcc5858af515e2040001834d6c962a2c04200816262bfc202c9458e8b09080801006161e2bec202c8c58d880583840102c8458c8b05080805978b27163e20180200c0415da2bac0c2b9c08026b65480062165a2cac59481808026b44c004d68900c880180b05034cac96662cc408060135a280026b44c004d6890088e4026b4448a0281309070361a0699d91a696469a591a696469a591a696469a5929ec53c88053b84000e848002030060b01028026f44c8601a2f4448b51022b444bb5112e9448ba5122e9448ba5122e9449a5133226844cb8995132606020004d1899f133a266c0c040800ba5100311c805d28a908005d28a10602c140174a264301577a255de89577a255de89577a248e80bbd1420177a264001577a248880bbd1420177a264001577a248580bbd1420177a2640012b224c44948923123e24b44a2892f125604000184a68943128224fc0c04080927124a061242040018830160a1c855de8927a02ef4508202aef449370177a284101577a249980bbd142080955129625244a3818082012ae254c4a8894f030106002ef44808424ec49c81849a81005de8a104030160a091b123206122e24542c244c0c14121e24342c040177a284002900bbd132200a04c240177a244501c0d86822676489ad9226b6489ad9226b6489f0135b2a4026b650800226b6489ad9226404d6ca9009ad9420001044d6c9135b244d6c912a000301045d88a7114622bc45288a1020000c22dc45688ab1152060204044e889b03089702000c422e445a88b31162060208004d6c88148e4026b650860180b050502612009ad932200498591a6f647a70f52026f6400e4026f658804deca9009bd932080c024dec8916a2047e88177a205d688577a245d689175a245d689175a236686c30d961b0435f86bd0301000720d921b1c3628180802eb4400c4100c0582802eb454805d68990c0315861f0c3218fc31d86530c7a18e40800031c832d86510c9e19340c040806370c6a18cc0c140c6218bc2c18b40c040018832e86590cae19540c0410064b0c92191c0c140c8a190c2c19040c040806290c4e060c4a188c2c18840c140c3a186c2c040014850261202bbd1420b0215d42b785950b2216a42c9858f020000c720b62169c2d285a3030102016342c58589030502c385850b05830301000620b6616bc2d685ab030104016842cf859d030502cd85990b0597030102015fc2be8182bd85790b0577030502b985710b010005214098480a6564a9a5916d404d2c99009a59220134b2244028009a593021089ad9115c228844d08d2117c233845d08b611640c04001c8232846308c20602045508a606089e040018820180b05004d6ca9009ad932180299591a6d6469b590ba404dacb9009b59620136b2a4026d64c8001018029bd9026d6408b5109ecf84f27c2770301000723e1409f7c18081004ea09cc138818287c26f0b026d0301000623efbef830104009fcf84fa060a1f7c58f83010135826904ce0612026504c61604c2063ef93025f04ba060b01028000814804d2ca10a9959084c1138211041e08340c04001c81178225044608840c0408020b0412081c0c14040a080c2c08040c0400188118822d045608a40c0410021f043a086c0c140432085c2c08540c0403fe07f40fd8184807e40fb8580fa8180f981f11301ef03da060b01028000800995942290099593218089b59226d640d901ae035406980d103010e4000136b2c4026d654804dac9904060026f640985902616409cd9) else (0x145688954a2145288aaa52245e88514b24ecb4b51e0d54a4082aa94b00555295006aa52607012ba522aa94a1048bd10a3965a172ed0a97684c04060217682cd0797683404062ed04808bb42212340e02030102c14301c0bb3f25d76804040633fe5d9f701010bb3fa022eb8919fb01018bb40a1233ea022eb911a0333e6020901808160a09848500575a215d688575a215d68aeb9919f11119ef33da02090182c040a02bad1300575a24002eb44408066b44aad492ab524aad4b3021556a500ccd8555a9500aab52802556a59950aab52a01556a50008669ccd499ab334a0202018ccc99a1332e0203199f332602334666742466440406020555a96634cc38480c662ccc2848cc7998911198309018080556a408a0600aab522aad4b2fe65f4640602ab5244042005828281c098481556a4c0e02574a4755a91d56a4755a91d56a4755a91d56a4755a91d56a46d969655cca9980ca7940ca6994b1810036cb4b2aa6544a06002ba5280083806070060b0d808141a108345688d15b2345688d15b2345e88d17a2345e88abb52101576a4104aed486ab522aed4b276060210004568980555a92206ab5224320c0e02c360a0d0245e88515b2c8e9919322e646cc8a8080c0438190b320a6424c88990701018c879903011913321a12320202030102c143002bad1500575a260636c45d689175a245d68b19212eb454025d68a008bad1630c25d68a804bad1400218d531ae6364c698080806318e633cc628080c6334c60808c6898cb0918bf01018086031760aeb4448c5c82bad112317a62dc4462d424060200bad1022804bad162cc15d689900bad122021002c14140984812eb44c0e0226764899d96034c059809020080c700d74a235d288d74a235d288d74a245d2892bb52bff86ba51500d74a2801ae944c044cec8d74a2a01ae9446ba515fdcbf4940bef90035d2898018085f7445d28afda1ae94500c0297f32817e5200200c5fac35d28a018032fe25f8c80500418073002122fde5f84805fd4bf3900105003010bed97d92fae060200ba51320174a244302117fb2ff2042ffa080174a2a0020c02ba512576a57d50301005d28a100ba5132100582802e94440a4281309070361a180455289154a2455289154a2455289154a234cac90bb5244cac9154a24552892ab52b5f96af1016a508005da900180200c22a9448aa512556a56b918005da9200401032ed494bb52b4f969d020000c22a9448aa515b24b5a96a71016a1080c00c0410bb52b6396b32d62041001844cacadba5b6cb6c81044062d865b54b6296c1020c00c5b44b6996cf02018b5d96b70216bd040c0645b34b658100aad48400aa513011100b5596a90216ad0400aa51321010842ed4ad460600bb520802a9450820180154a2005206ab521aad4adae0602ab52800409058285002ab520462300a04c241c0d8681a2b4468a591a2b4468a591a2d4468b51222b4449959080932b20858f450e948115a284200115a264122d644024cac883a52b1d9080c0074a48008300c0e02c360a0d0245a88515b2b1282bad1700575a2c00aeb454015d689808b95912eb45c035d288d74a235d288d74a235d288d74a235d288d74a235d289533b2af595e92815e72015e52bc6201818002694880203038030586c040a0d0406d48d75a235d688d75a235d688d75a245d689132b245d689175a2aa880bad1520175a28402eb44c80010101b5235d68a106bad11aeb448bad15574aa9954d00040400602080da95594aad9559020400c1aeb448bad155ccab59563100c010061175a2ab895692ac22018020ab795672abe201815792aea55b460400401808555caaa81005d688400bad14208148406d4aa9e06001b520802eb454800180575a215d68aaee060200bad1400175a260220b05005d68891405026120e06c34310699d91a6f6469ad91a6f6469bd9226b6469bd92074a469bd91a6f64a9ad152e4a53880a4b948d00040600803069bd91a6f6489bd152c4a4e880a479489000406006020699d9531ca6294c3020c80c2074a469ad9528404d6c88010842074a54af2936526408100314bd298252fca5d8108406295652b4a548100c5294a4f810a518188420292a524408524c0c026f65082052103a52a4581804deca90002c1a67654b7296604296a060b009ad1200135a2203218009ad1220c050c4026b44485026120e06c34200699d91a676428a51320917b220300915b21472c8574a225d288c1a5225d28b1060da922eb448bad122eb448bad14bd405d68a900bad14200060da912eb4548306d4a6064be497b810000625e64c049788000c4bfc97780098592fd0812ed00018084c2415d688813070575a2204c3498288097d8400c040175a200523104bad14c3c15d689800bad120021082c14140984812eb44c8e4183624899d92ae944aba51226d64aba5149b405d28a100ba513200089b59496c04daca100ba513200127d252649fc93d810000624c212e945089599273251e49dc938810004a9c948928d0204093c92750a126f020000c1624d24a2c93580010498c940925d0001094292a525424abc951880100425124a0c084a1c0c100b126724be0424ca16000602852253e4a6494a92ab255a4aa40806253a4a5c084a6c0c200c058280ae94409b59160800ba5100210c04c620574a215d288574a295881004dac98009b59200305864281200ba51221c0d8684039060d891836251f123d2479c0800031c824cec8937b224dec8d33b244d6c8c1b128f791eb23ea47b4200802009bd9000b029bd90a6f651f30137b22008021484c200c05014deca1029ad1221818824dec8915b21476c8575a215d68881b5215d68b910d721a6437c86a90d1020000c72219e432486690dd2196000310db218e0021c2436420431400060205828620575a2a4411c81d905b20ae41bc82c9055020000c4134835905120960400105320da413c0041e4834840824800081403058c472208a419c8218000c4104830903900010832903f00107720c610207a0003107520be10206e0020fa41cc4041742040d400060205828521309055d288574a215d288574a215d28a0fe41ec6041c440026d64400c160205015d289900ba51220174a22440210fc11f7a3f3c7df8fbb020000c721f723ebc7da8fcd1f6e00040fc91f62001fae3f2c203ecc00080206028620537b214dec8537b27ea8fc7080fad000207e88fc3080fa9000fd91fa6201f8a3eac001004010301429029bd942081b1214dac8536b276f8edd00020080a6d658814daca9029b593239029bd90a6f6421dd92a6764e511c3e38347278e2b1c4238cc7238e311c5e38b40c04001c87218e291c4a388c2c04000e451c82041c4e00031883014080e4b1c3a38e470c8e131c22260200071e8e37020e171c1e040005828101c9a39240838fc71d85071a81020386c70a8500006290a048200533b214cec8533b214cec9c16026764d804cec930099d916020500010210c004cec990db11b3e36546d78da71b4a368c6d08180872000dab1b3a36646cb85808001b5a36a408366c00063106028100537b2a40a6764299d90a6764cd90533b2e40a67658804ceca90099d93200040600a676409bd9)) else (if k ≤ 8194 then (0x83f44b5d2912a94508107a896ba522aa94a10a5de9102d4448ad10977a4503042041fa246cb491b2d246cecaf0448080c043804bad112eb45712eb454104084bad150410a5e08301018bc0fe022f04384903e8080c040975a2bae2481dc04062f03d84903a808bae4481e50398082406021402c140975a225d68aeb99207111206f40da020901808400975a260261204bad120300755a91d56a4755a91d56a4755a91d56a4755a91d56a465d291a676602b404a50404240403a806c40806420300cba5244cecc05a12404e808c80807c6080a402e94a0020a04200ba524018301485038030586c040a0d052e9494ba5242e9494ba5252e948116b20c5231000201aab446aad11aab446aad123672468bd11a2f446aad1800cfff8400c0410ba5242e94c00e80140806100555a92174a60090301005568900c825568c0020600ba520802ab44c820281c005d29080117a200300b0504c240aab52441556a44884206564a1da9082f245820122944c8107e89532b2ff6869959023804ba51600d75a235d688d75a235d688d75a235d688d75a235d68909b52fd49fa5201fa13f3e20181fad3f567e9c807e8c605004009959122906070060b0d808141a081da91a65644bad112eb4469b591aeb446bad17c5c25d688006bad1420975a2642076a44bad1320d36b245d68be327c34207c24000602081da97cccf919f21021f153e2604080800c7ce4f9e9f3b3e6e041901835d68be5e7c7440043e627c7c407cb4f8d88008063e567ca4f938180802eb442005d68900c8607c44f8781005d688c00bad1320810825d68be1606003b520802eb450800280975a225d68be6a7c9460060200bad1201105828261200bad1121c0d86840290699591a2d4488a591a2d4468b511a2d44699590229444830ea48d16a23452c8d16a2f57808a51320916b220122d6400107ab4f548c8245ac88048b5900003a52101413060345a8bd567a9c64122d644000ea48005800e948c010a4022944884028120e06c3418040bd1083d444bad11836a44bad1520c1a5230694bbfe77d4ef98102077a4ef3850ef281000063104ba5112e9444ba5112e94489bd912e945dfd3be2103bc600031dfb3bde103bc2003c0677e44077b4eef80020060204ba5112e945e053c02303bee77ac20200301084380b05025d28990984812e94488a418342460d29183725da73b2e003b6e76a420766400080c018c4126f6449bd9126764abad11a6f64abad1126f65da53b2a0004009bd9420137b2641608069bd9126f6469bd97674ec880004deca105808100c1a52edc8499d9420c1a5225d68bb5a766c2004211db33b6a76c408063b5e76ac08026f641884768cecf810ed081804deca10402c1834a5d930b00bad142000804c1267640bad120190602836180a04812eb4488a4126f6440b51083f444ba511034a44bad162081a12206d4881b52e5b9ca7394a0400018e599ca1393a04001ca3396a727c0072ece58840e4d8000814031882c720975a225d688975a2e5e84bad142392612eb45caf393200031cad392e00397272ace4a80020060202bad10aeb444bad172a42006021087002eb442040300b050a412eb44c844cec9136b255d28881a1244dac881a12e259c353866040001844dacb84a126d650800226d65c130936b28400383270ace239c2f385204001c55389271140810386270b428709c080003058e109c43384600041c3d383e705c080038a27104e1d810207074e0a810001638b2714ce278104070fce1c81020706c00060a1484c12e9444ba5112e94429b5916386e704400713404dac88058080ae945c570174a240040409828026d641884281218870720974a204dac8b0c86c341804ba51220d33b220684881a1204dec831882012676449bd9126f64499d9126f6440d096f6404dec8009824d6c8137b26c420137b22c040135b264101409040126f6488a4126f64419492a6f64a9bd92aeb44a9bd97c49bd9421537b2db6849bd942000abad17c4bad142001b7d36be7db7b3edbc81808003edc19f7c18081036ee6dd4db9818287db710b1b6f03010007db6b3efb6ca6d8408000b1f7c10db38001014081f7c10dc09b7f0a1f04081b6936c61400018a462141c824dec8937b224decb6ba04000a005d688c1084c24100e004dec990d868300937b244226f6489bd9226f65b4d0937b2a4226f65b390937b2a4001137b2d97849bd952001b4136966cfcd9e9b3b03010006d1cd9b9b3336621602000da49b45021b3500018c46d0cd969b2b3652260200004dec8b148e4180a04024dec8937b2d93809bd9360137b24c0400108502410049bd932041a1224decb1049b59) else (if k ≤ 8195 then (0x751292965a420bc10544a4a0643012ab524552890bad2205e88817a2205e48817a20aad49c088b0240817a21aad48c005d6914141084c3004168236ca490ba523aad48eab523aad48eab523aad48eab5244de8aebaf16f80020202eb9822e545c210100c9173a2ed45d61245d2301c22e31008802e9484009bd102240182c3602050684220081d291865646aad11aab4460bd11d56a46aad11aab446aad18b543aad499000bd1220016b200060b090201aab4481d2918656460bd18b4c00e948022db02ab52203214041dc98b6516884000e94940c8080074a46040160eab5230ca4820555a91556a62d70b010005e8830155a9100155a2002011001d2908130500aad4890e06c341810830cec9115b230cec903a52345688017a24c220417922c201b0c0105e08d75a2306d48975a235d688d75a225d688d75a235d688d36b235d68c4f689e46489dd13a8c82089cc00026f44884048030586c040a0d084300c1b52306d48c1b52306d48c1a9225d28c47288c511781040889511185110c80020240c0182c5231069b591a67644ba5112e94469b5912e94460306d48974a2641a6d6449b59887510d8c8006a4800102022e9448ba5188cc04cec99018081ae94622b443e1002222d4452044442100304ba51889c08026d641805d28880c840885c0002e944885088dd11a81005d289900ba51200405828261200ba5112180e0842aeb444195910656461d491874a46bad1006d440044006d64588410180d820cac8d74a235d28881b5235d288d74a235d288d74a235d288d74a30dfa1bd00009bd932030586c040a0d0841018040d0910342440d291034a46ba5110372617d42f285dc082042e685c40885b50b58500002e944202028120182c5231069bd91ae9446ba511034a46ba511ae94616942de859c00040174a2301408217b0d74a30ba81040026f64400c02e944202c240574a214dec8174a230161900ba51220174a224301c10834cec881a1235d28881a1235d288d74a204dac88098641ae94409b5910110299d9026d64402c026d64486c42180a9ad9106724d820ce48d32b234cac9571a2106848d32b234cac8d32b3083a105420684042c040820fd41f683e42c1441ee83d44c83cc2c040006b8d11ae3460ff41e283bd07689808000171a21014080099591621009959061208050520132b264361a0c034cec8d33b234cec841b1235c688133b26c320004060) else (0x8bad1186524419691077248bad122eb4441bc926043b9205d68910a06c32080c0481065646196922eb4440d0922eb4440dc9086f248805d688c098642418040da9106724d820ca49174a2106849174a204dec930c860))))))) else (if k ≤ 10242 then (if k ≤ 9218 then (if k ≤ 8227 then (if k ≤ 8225 then (if k ≤ 8197 then (0x41949) else (0x46ca491b2921aa94b0008445689114a2345a89114a242eb49116a246ca491b292db6286c100c2210bad24456890bad242eb4cece9d94289d8c08061008d9492974a48995904373b58513b48100c0a2b45b6c10280a2b45b14030882c0a29467614eba140116a208164ebe022d44500c02294488403212028b5910210c0045ac800a01aa94891484c381b0d0802a6564a99590a294488145ac90028b59102006ba511ae9446ba511ae9446ba511ae9446ba5122656485d291ae945b6d01384a705100c0106db404e0e9c0c4030373869013858c010040174a22402e94440a4500c0e00c161b0506822ab446ba511a6d648ba511a6d64699592174a4899591a6d6469b591a6d666dd4d96304d769ac4202000ba9200060205045d288d74a234daccd5e9aa400080300ba513208085d291974a66ad4d561403005d290400085d299afc15d288806ba5132210899599b9d372a6e3020c80c2174a66b74d66040826db4d929b1c08204d729ad428100326d74db29b5408064d869af4089b153608500c200574a204dac83040849b45366811369a6cf0a01805d289000ba5110190c02c0a6d666a700ba522802e9450810002902ba519b8536f8500c0265641005d289800ba51201109030403102ba5112280a04c381b0d044cac8d34b234cac9132b234cac8534a2440a6d6480843012049b5910200899590a2d64c025d28909a5235d288d74a331682ba51520574a2840ae94488400ae944406062101a5240694901a532eca5c5000200c721132b245d288d75a244dac9136b32d6829b59420008ba5196e405d28a100040694cb7a97552e08001096ed2e9a5bf0025e74bae104b8600040600c164b960ae944012f1a5cf4b92040825ef4bca978408204ba2973428971c08100325b74b66144b5e044b6a96c4280600058a412e9465eb0574a24097c52f6a5e9020c12efa5dd0a25db020800c160574a22042120a070340574a264260574a2444031081d491a656449b591a656449b59126d6481d29962414dac8025934b1a962c08104b0e961428000405814daccb22963c080a6d644004dac80020a42612080300a6d650814dac910c0c4126d6449a591834264b54966932525b8001006494e930d256a4a902001255a4c5495e0049a2931c2092c400060b020306239029b590a6d664cb497a92e4081049429274289264080049a6933d26681040930525f85125d811252a4a312249f4936040a00020080c029b59420536b264280536b244520c1a92306a48c1a9322fa45d000200c720536b2c40a6d6429b59)) else (if k ≤ 8226 then (0xb5d291554a4b5d29122d4475d290aa9440050100955a24412ab4448604210bad22aa948aaa523aad48eab5242cb48d16a22aa948d55a222eb48aaa52642803085d691975a6a5d03040445a890bad3532aa61100180aad4880e02aa94d4cea98c60a97c4006110c8045ac80005d691802005d2908241002c260a0902aa948910842eb490bad2145ac8304042cb48915a2245288916a23452890b2d2245a890048ad10975a490301604bad2080d54a44870361a10064236566a230db2b2241b656408c012e9444ba5112e9444ba5122ed448bb51a87d50d84950b809510aa1d112a19090105012e946a155426325422a83c24220210070060a04ba51301309025d289014036ca48cbad22aa948974a235d288d36b23aa948d74a235d288d74a34dda9ab18299f1002030060d74a235d288cba534dfa9b71129a7180c802e949006008a70d4d8a9c1537222537aa6d44404536612140c835d28d346a66440a6a54ce88030285342a65c40a6954cd88050a6b43004535e080136a22430532aa64c0802e944c820060a02ba51020574a200241c0586c342110046ca49155a245d288d36a234da88cba924aa948db292481a6d6465d49240d74a24aa948db29235d28d2de1b65245025d28d2da060db2934b581828220b04d949041909042e9490ba5215d289904042ea48936b34af810640a6d64414b1849b591052cea57405d28990414b4a96519005d29101202022ea4d2c23200bad2201400bad208180b02ba51026d441844200536b205d28840004c420574a224300174a20452140e06c34200899591a29648995912294448ad11a656408b51200a058440a2d64404c300974a2426948d75a225d288974a225d289136b2426a4d1a6a33420a31c00a35d46888146584008280974a346ca8d51828cf5192101001084380305025d28990984812e94488a42074a481d29a22c20ea48a041d49043100034cac8d75a225d288936b224dac8d36b224dac8936b220ea48936b284040a04034cac8d32b3456a8ab2128a919018102074a449b5922e946885512aa20c00140936b344fa88f0805084161208ba51a24d4448000c1874a44ba5142512ea29d44c8400ca28d45085144884084a21c00161202030e94d14a06513aa26c2c42043a53446908200074a40008260574a204dac830c840180574a244280174a224381b0d060520936b224da88c1a12306948c1a9230694bf3fb800107e7f5001fa00c209fe40008030602c621132b245d688974a2306a48936b2841834a42ba51423efcfda000427e73f3f48000c7e7eb001f7c413f8800107e7ff0827ef001f7e801080813f980010060c05825d288974a33f1810000a6d65f9fec209f9400180b02ba51080536b2fd00a204ffa100401884260574a264280536b244361a0c0a41a656460d4918352460d499f853ee8001006081a92086208049959126d6449b5912656449b59126d667df0936b2849f6c24daca1020d299f6484040002004dac8b05024dac99040502410049b592229049b59) else (0x85d49182d2460b4921652460b51182d4460b510556a520081410008241d54a460b51182d64355290806aa52441806aa5224200cb292355288c1692305a88cb29362884005528800a0440d54a44822cb484bad20aad489040280975a4606c3006aa5204241c0c834cac8cba5234dac8d75a225d288d75a225d288cba9232e94d77eaedc40aebc20af055dc88010060c06bad11ae946bb50136b244026d644840026d64400c1974a44ba51225756026d640024dac9106ba51aeb420aeed5d88800812e9440995904110a004dac890595de809b59220136b224126564115d9809b59040136b244026d644040060a00ba51081900ba5102130906c341c1086022e944699592075246aad1126d2469959126d246ba51126d64699591a65640ba51220408ba51aea4155689900020ea48974a204dac8b0c848026d641805d2891001d4914080604c1075241005d28890a040381a10860360d32b234dac9174a2206a48c1a92306948c1a9224cac8c1a935adab5500020106a48a0400c162918834dac8932b2306948c1a935aeab57082b51000204c18352429b59260574a230320932b214dacd6b2ad4c00080136b228100136b264160574a244026d641840280536b224421b0d060))) else (if k ≤ 9216 then (if k ≤ 8258 then (0x6d9491975a45552912e94449b591554a44ba51126d646d9491554a44d9491409065d69b6fd6de85005d288208824dac88045d6912e945b160174a22002e9445044180aaa5205d288a0484012e94409b5916000a04c241c0d8683218065d291b65247552912e9444ba51126d6449b592265648aad17ed77082d6f001fb5ec200812080fdaf2103f6c18816be84010026564100556880018fdae2103ef902d750802025d28911fb5fc40b5cc20126d6488fdb0a225b02200401804cac8200aad1001904ba51026d64182402e9440830380b0d8683021049b59) else (0x245288117a2445689115a2445689115a2445689115a244cac92bb5244cacb6db6082203095da930145f88bef020800c6cc0b36db6d820c80c3024d980e04031b6c10db6286c100c32201082c2fdc6008c0317fe04030bfb17ea0417fa2fe4282fcc08062105804568990c044cacb6d821b6c50d820182c022b450004568980884aed497d62f9c082fb45f48505f28100c160115a284022b44c84052280899596db1436080602a952a0022b450004568980484aed497c62f84282f7c08060115b2a4022b450804568990400aa5481008ad900311805026121208c440d15a2345688d15a2345688d15a2345688d15a2345688933b22456c80385210300c0182c040a1208c440916a2047e88d76a235da88d76a235da88d76a235da88d76a235da88d76a245cacb6db6a02d745ad8c0806016b22038014c2910040600c1602050904622080c291aed446bb511aed448bb5122ed448bb5122676480c292ae45528aa30204054b8a950a0a93020000c1aed446bb5122ed44ac515622a842020180200c2030a46bb511aed44abf1556200400bb51100d76a264042906bb511aed448bb512aec5538a99080806006020ae30d76a25618aaf100205608aad100ad315962adc40300401855e8aa9100ad1159230156a20040acf158e2acc403015ba2b54802b3460080301056d8ad915ae060200bb51400176a26032280a9f153a061536040176a2a4100c0582802ed4400c41a6764ae115be040300bb51500176a28002ed44c04402ed4448c028130909046221c834c6c8d35b234d6c8d35b234d6c8d35b234d6c903a5234d6c8d35b25398a6d180a6514be10100200c1a6b64698d929ac531880600074a4401029c45348c05308a5d0808053a8a6f180a67100200c040135b200720135a264180b05090462210034cec8914b260122f4408f5112ed4460da91aed446bb51264405da8b108005da88800bb51520176a2644039060da912e9444ba5112e9448ba5122e9448ba511836a48f511c2237c080003060da9239c05d288018847888db11ae040008fd11e623bc081011ba2364282354080003090511f623e447b818082011d623940823b44748504718100c100174a200620b09071206240447f81808300174a24002e94440a4242405d28a000ba51300174a24042390a04c240974a26448231110418362489bd9226f6489bd922656489bd9226f6489bd9215c436885910aa040001844dec908e026f654804deca100041d849bd9521137b241a809bd9520137b2840011262134434885110960400088110d6219c081010a6213c28212408000305844dec9137b243c8865080200c226f6489bd921cc42f84010041137b244dec90de216c200602088910fe21f443d81808201122221c4428883030106021dc43a818438810405210c621840c217408026f654820180b0504228843030841107e16107a060a0839106e1602009bd95200188447888d11160602009bd9300137b240026f644084401409848721c0d868026f64c8a048231110418342460d091e843cc8797020000c820933b224d6c8935b224d6c8935b224d6c8935b234cec8d35b23cf809ad96208069ad91e7404d6cb104034d6c8f36100f4a1e8c40080301004d6ca90c004d6c80009ad9420c05828281309004d6c99100e4126d6448a51022f440bad10aeb4440da91ae9442ba510ae9442ba511ae9446bb0174a2e402e9458805d28a900ba51320174a200102411888404108ba5122e9448ba5117e42fa860d0bee17cc08000306150c16182430381808100be217bc2f68182817ac2f48582f381808003920830b86130c22183c0c041006050c0618040c140bfe17f42c17ec0c040800ba5100310a04c240574a2a413f427484e10a4a14842a685230a3e0400018288850509fe145c2a4851b0a2a040005610a96151c08100a3a146428144c0800030582b4855f0aba156c0c041005450a8615040c140a7e14f42c14ec0c0408050f0a1a060a1614242c141c0c140a0614042c04001885026121c90415ac2b385650ac606020c02ac85570aaa060a05530aa2160a9e060208029c85370a6a061205330a62160a5e060a5a14ac4c14a42938182c040a04027d84f90304f709ea1609e6061204f109de2609da13ac0c1609ce13944c138c2c040a000a4381b0d014cac9577a22b680bbd1320177a24402ef4448a0600177a28042082e102c202842b084e10fc2148425020000c111c21e843b087206020402118421083e060a041d08361608320602000e482089211142218441030104010dc21a843303050218842f0b042d03010201054209818208840f0b040d0305020484070b010006214098480a616444b0137b284026f64c804dec98009bd9200137b220026f6488805208191217382e505c60b840c040020814d6cb9029bd902696408bd106940e681a30342067c0c040001e1039607240e38180810033a066c0cc81828065c0ca8580c98180800392080f481df03ba076c0c041001c5038607040c14037e06f42c06ec0c040322063c0c681848062c0c48580c38180c2818313018102fe060b0102800081880f581e703ca078c0c041801d903ae07540c1403a607442c073c0c041001b9036e06d40c24036606c42c06bc0c06b40d58980d481a703058081402fa05ec0bc8186805dc0ba8580b98184805c40b78980b6816b030580b481671b016513016302c2060b01028000814804d2ca100c5019a030c06080bf030100082019e032c06480c7030102002f405d80b90305005b80b50b00b30301000720135b2c4000404c2cc10099d902616409cd9)) else (if k ≤ 9217 then (0x20bd112a94428a591554a495da90d56a5081456c93b2d22aad48aab522aad48aab522aad48eba52ca38355a9020aab52c065141aad4810555a96032821556a580ca4994309193f327a22300600c0406ab52a0320aab5280160a0a04c240aab5260700d55a23aed48c095da91554a4881aa94a01082452c841ea23fcfcb15e62b4c5898ab0101808626cc50989f314e62740406314a62640462a4c51848c4b8080c040a058e06204c3a987f311a61f4040630f6621cc3980808622cc3c808c49988909187701018c489885091871011895311e22310661bc0412030102c1413090c0800575a215d688575a215d68b0da61ac6461a444619cc3280824060b010280aeb450015d689802bad1202808d9d92367648d9d95f4cbe88080c044004bad112eb446bbd122eb448bad12576a57a90975a2a00aeb450046cec8975a2a05df425d68a0177b11b3b2be297cb2f82020217c72f9a5f0c045f3cbe4848bdf80808140305825d689175a2bd397b52f4a020304bad15e3c05d6889018a0180b08bad15e8cbd7979d0101025d68af1202eb444808500c08bad122eb457992efe5003010bd997bb2f62120317b92f5a122f7a5edc445eac240602178d2f2a5e2c44062f265e1c445e5cbc88c8bc28880c042f065e040802eb446024502f3e5e6c085e843002eb454004280b050c00aeb442bad15de4bbb97750301015d688575a2bb981808320b05005d689100bad1122010870261202bad130290d86812eb44809046221c03aad48eab523aad48eab523aad48eab523ae948d32b234cac9132b2b4d9699020080c1d56a4755a95a34b3f940b3a900b369669100c00c0412ba524ae948eba52b3981808300eab52b4196792016952d12502cfa400401844cac92ba52b439681111677200c8a05a4cb42967b20140b4b968b280200c042ce259bc080556a4200aad4990c0845a44b478100aad4840155a95009075d2959ac0c0574a41005568a1080300556a408c0700155a2205214058284823110345688d15a2345e88d17a23456c8d17a244cac90bb5244cac9132b20aad49114042ed490bb5242ed494bb52b16962b020500c2010bb5252ed490bb52b1c81808226564355a958dcb1a810280619085da958ccb18850b178100c022b44c860160515a2045e88b08084022d6440a40556a488045ac801000aad489188c02813090904622048b510a2b646f9591be5646f9595874b0d8080c044002bad1701172b225d688975a225d688975a225d68abc2577c24577405d689118030060b0102812eb454025d68981c035d288d74a235d288d74a235d288d74a244cac909a5235d288d74a2aa495412815392015312a5620180200c1ae9455472a7e502a6e54bc6040009a5240082a8a54f4a054d48054b4a9488060552caa1940a9d900a998c010060200ba51120174a22062300602c1424118881aeb446bad11a6f646995922eb448bad11a6f6481d291aeb446bad11aeb446bad122eb448bad150c40010040600c16103a5235d6899069bd91a6f648bad1515ca21880a19942b0004060060208bad11a6565485290222290e520c6451fc44040305040e94a8d65154a29810a20943f0a143d020404050bca16850000628f251f4a3d9477021080c2074a545d0575a2404228ce513ca258104051a4a32810a28944d2892040a0800c518ca2f945b28b2060214610405015d68a88e51140802eb4460282021058602074a5439286a04287650dc28060175a210160175a284100175a200520d32b2a3a947128de51b40c0428e6080a05805d689800bad1200175a220320175a24440140984802eb4448c4381b0d0a0482311034cec8d15b23456c8d17a23456c8d15b2345e88933b2245ac8916b224cec82061dc90a2d654840122d644024cec803b5240080a0c05026121208c4420048a59083f442ba5112e94460d291aeb442bad10aeb444bad11aeb452eb0575a2a402eb450805d68910c015d689002bad11024118884031060d291834a5245246248bc0810243a486c2848640800031c825d288974a244dac8974a225d289133b245d28a42e0ae9454805d28a1000306948574a28422e9452090174a284000c1a5291b82ba51100174a20052242a48ac908800920922708120d000102848b4909800921922908124f247e20244a1002120f241604000500c48f415d2888123b249a48e44006249648d440495c9248c09198800c042446488490f8180802e9446020140174a200520b04ba5112e9452550574a260494c15d2898125924a240248e30030102c140174a240421c098480ae944c8a0361a04ba51222411888620c1b12306948c1b928e691bf0011dd239e10238200040600c720932b224dac8934b224dac8936b224dac8d32b244d2c8c1a528e5829b59000936b2a4470c14dac80049b59520c1a528ec91c9238a040811e523b6475c0820238e10030588f091e323be040311d523a647442c040136b20c200136b220520c1a5204dac8b009b59520006028260932b204dac83009b59200136b220421b0c014dac990a04802694488904622100c4126d6448b510a3b642bad10ae94440d290ae945c8206c4881b52206d4a046403480581000061ffe1036a501f200e400c0800205a408480e81020402480285080081000060b0ffd20363fec00061ff240547f98000840647fb8008159017080ff5000188149013080ff1001031204e2020223fbc0010030102c1431090e4264108bad10aeb442bad10aeb442bad140cc8178c08128808078fed000400c160205015d68a102bad1320175a2444029040d09226f6489bd9103424f891ed23d9c0800030f4d1ebe3e147b18f5d020007ce8f871f0604080f651ec2141eb604000182c3dec7a98f4b020007ac8f471f323dfc7bc810203d5c7a88507a4810003e947cd8f97020807c08f7d0a0f77020407aa8f4f0a0000c2812058c42639029bd90a6f6429bd93e547ba8407a2800100a6f64f8b1ed6101e7600020f3f1f223dc4203d04003e8c7c98807b98f4300040103e7c7c68807b68f3d000407d38fa11f1e201ede101802008360c0505024290e068820537b28410342429bd9103424edb1db23b5c08100137b200060a1c814decb1029bd90a6f6421d592ae144ab8512ae145f375cf9b7e37dcf9bea7cdf303010007ce073ef830102037c46f78ded03050f9bd6161bd20602000fbefbe0c04100e053e701818287df163e0c041bce37946f18184837846ef8586ee818fbe4c376c6ec8182c040a0002062391f3744f9b927cdc313010007df041b960004050207cdd53e6fd9f04080dcf1b8e141b8204001f37fc200812080fbe083824f8a1f04100e011bfa241bf27c1028374c6e68906e2850001003058a4821c0d868300533b205c28941088c442002b851321132b26c98d611a9e35d46c48d731ae235bc0c04000d911b0e36146c181808101ada35ac6b481828359c6b28586b18180800390d8d1abe35ec6ad8d551aa626020006bf8d79020d591aa2040005828101b1e362c0836046be8506bb8102035746ab8500006312085024100299590a6564299590a6564d4d0132b26c0265649804cac8b010280008148600a656508107848532b2e40a6f6409959) else (0x20f512d76a440b510d56a4a0a4082f4485de91556a4a5d291556a4555a92974a4a5d297fe4207ff4ffd880ffb84084022d6400600602098481556a4c82aad49114842eb490bad242eb490bad2005e8a1058105a4800984012294488107a89133b2fce8699d9120d33b204700d75a225d688975a235d688975a225d688975a225d689176a2fcd9f99111f973f2a02091f933f22323f1e7e342422280e00c160205025d68a000bad1202411888423006ba511ae94469b591ae9446ba511a656485d291ae9446ba51226d45ee13db2203daa7b4c001018018081ae9446ba517bfcf79900f749edf100c0f829ef720005d2930040600c1ae94465d297bf4f78900f738c0f81805d29400410802e9490060f7c9eed201ee3181edb3dae10101eeb3e027bec447bd4f778c8f728c080423dba20141f0700ba5280080301005d288100ba51001c148a0160a1208c44103b5234cec8955a2255688d17a234cec8d55a2355688d17a240ed4903b5240ed48117b20c100d55a240ed4903b52f529ea30a1ea102018f4e9e9f3d3604030155a91819081da97a64f4b850f4a8100c12ab45e9302008bd1061900aad1081005840ed48155a264022f6458202421048bd90077a410055688c0004c0556a48870361a0c00aad4891208c4420148107e48915a244082f444bad11834a46ba5112e9444ba5112e9444ba517774eed8c0eec880eeb9dd5000400c160205025d28a104ba51320974a2444029060da91836a460da91836a460dc97634ebf9d7d02080eb79d6d0a1d613abe240004030060b188e41267644ba5112e94449bd91a6f6449bd9758c106e48001024deca100ba5132081d8f0933b284126764c8306d48974a28412e945d793ad2103b1275d440759420040a1d8b3b0e043af675dceb981028203ad6759c28100304ba51760ceb88800802e9444025d28bb0a760408140137b240026f64400c420974a2eae85004dec8300ba51420005805d28990c050381309025d2891100a412656449bd922696449bd912656449959126f6421dc9026f65080800081208c4420040bd1083f444ba511034a44bad112eb444bad112eb444bad112eb444bad172440c160205025d68a104bad1320004015d6891100a410342440da912eb4440da9103725c0d380a700c082037f66fe4286fdc086facdf4890df385000101401825d68b7ba12eb45c0937be6fccdf1800dff9bef080105002eb442040140975a2dfa840e059c01101c0f380e6ff44030021bf137da0408050df29be10a0000c3812148681631049b5912eb442bad10aeb442bad10a6d642bad1280536b20c160175a23046221007042081b1224cac8936b255d68881b5224cac881b1214cac8136b220420136b22c201b009b59222311080520937b220ca49132b2107848932b224cac9571a2107a4b64a6c8cd909b1f03010406c6cd8c9b1703050d8a9b130b1b1103010d849b07360a06121b0336021635fe0635fa6bec4c6be42c040a000202835e26c34d7a9aef02000d8e9b0f361604081af735e61435da04000986c02656458a41265640b8d1182111805c68990e068621804995922041a1224ceca1049959)))) else (if k ≤ 9250 then (if k ≤ 9220 then (if k ≤ 9219 then (0x20f4118676481dc9102d4440b51102d4401d69280a0d00aa948410880082d04699d91834a469b5912eb444bad11aeb446bad11a6d6449b59881d1028c8006f480010201aeb446bad1885424cec990099d9220301030694c41e884d10688008882420060975a235d68c416200206bad1884408026d64800c320175a23002eb44886002eb44007002eb442004da88905828462212084401175a220cec8c3a5235d688837a220cec8c37a220ee4883ad220da49304bad10877245005d68910a064006d64184802eb442005d68890809044211006c102d44419c9140d74a2206948d37b2206e4881a5214dec8b0c815d289402ba512224108801a676440d891034a46ba5112081a52206948136b22c320136b20c026d64884c42200419c910352440d291aeb4448107e48433b244362110020ca48d33b2107c4841f5235c2889020f89026764884c422006995908342420d291ae3444804cac9b10880) else (0x40d29103524219d942130419c9)) else (if k ≤ 9249 then (0x11b2921ba9489048ad11a294448b512175a437529320516b2204823110801d54a46ba511a6d646ba511ae9446ba511a656465d291ae9446ba516db404d36304d22200401835d288d74a2db73498c13468808006020699596db2236d990100c1974a66a54d3e9a7408300326a3373508100c6db063608324d329a5c0c9a540802e944c860420174a244400cba5334781802e948200ba514210060280ae9444815d2888148a0280b0909046220899591a6d4469a591a6d4469a591a6d4469b512554a4499592410ba5242e9490ba5333f865d491408ba920820290899599a2c34caccd12061208824cac8a0699590a6d64899599a1d3428500c0a6d666834d0224040c804cac820602c0a694488600a6d6480840269444814dac8818880341409890462214044cac8516b28012e94484d291aeb444ba5112e9446bad112e9444ba511ae94659f0574a2a402e9450815d288808035d28cb3602e94548201ae9465970174a2a4104b4e96852ce8104096a52d2a5a3020c005d28901492cc84030144b560ae9450015d289800ba51202101815d288004ba5132140584812e9448890462218840ea4903a932ae841d4914083a92087200069959126d644ba51126d6449b591a656469b5922e94481d2920752429b59000936b2a4958c30e94903a532b3801d49040825754aca104b0695dc4095a42008030592b6a57f4b0295f408064ade95ac0895cd2b885010200b029b5995852af85010102909040e94caae955428956d2ac89010160536b2a4000c09834cac8536b32bda5790a02004dac8205814dac90029b5910210d868300536b264280574a244482311080620936b224d2c8c1a12306948c1a9230694bf241800107e481001f92542092140008030602c721174a244dac8c1a52306a4befc8f2000424733f23a8000c7e477001f7c4123e800107e49108247b001f7c81249a47f0004010060c05850260574a214dacbefbe081048d6919428918408003f231800fc90e1048ce00031f7df0410248d49121448de91a44800081f7c81245a46d00040fbf24b8812478406091c40008030602c281314870363102ba51420c1a92306a48c1a9322da459082457000200c720536b2c40a6d6429b59) else (0x42eb48aaa52255688954a2245a88d16a22556884bad21aa9491050700d54a448904622100841b656465d691554a44ba511a6d645552912e94485d29226d4575d70611298f531a06530ea6140c0209175c894c5a98301048bd322225312120301070320974a2bae44a5f424060aaa52605e98111297b0904ba51302f4bf888bd2ee3252ea2218171852f2120301002e9484009b51022005552912e9457a5cc64060200ba51221002ba51100b050904622108a01975a46d94912ab444ba511a6d44555291ae94469b511a6d6445d69180aaa52641554a48834dac88bad2501175a41036ca486aa52241365241032eb48cbad34ada959020194a9a95102009b590610005d69180b04ba51a55d4aa8100aa949405805d289008805d28890c002e948400ba511019050700d54a4084c242411888402108d94921752448ad112296448b512554a46d949240cbad22452c88065d49122b446d949022d645848022d6418640a2d6440045ac8009840122d443552938091208c442110025d288cba5232e948d75a232e948cba5232ea4d102a1f543d81060a1c543785143384040180305848523106995912eb444ba51126d644ba5112e94449b5912e94449959a1d543488060040974a2641ae94687f0932b264140932b208a1e543688143ba86b1005143981025d288136b2283218009b59100300ba51000574a244280b09015d28891208c442010834cac8936b245d288936b224cac8936b224dac8932b200e9488020282024118884009369224d2881060d4918352460d2918352460d49183524499599f5d3e88413e580040080c0182c6239049959126d644ba5112656460d290a6d6449b59126d6460d291835267d34f9a104f8e000409814daccfaa9f3c209f2400080b02ba510a6d649884340536b20c18140d814dac9908014dac91118884029049b59))) else (if k ≤ 9282 then (if k ≤ 9251 then (0xeaa5236ca488ba9235d2889369235d2888bad225d288905024da48db29222ea48aaa5222ea4920c81aa948174a2282210035529036524502428131208c42200d034cac8d75a235d288c1a92306a48c1a52306948932b235d688d75a35a7820d491012020d49001a020d4914100182c523106ba511ae9446ba511ae94420d6904000406c12656460d2918352460d497eb4d0800bad1000c0a02c0a6d641814dac8574a230320536b244026d6448400ae944204c422311080) else (0xdb29232ea48d55a225d288936b226ca48974a224dac8936b232ea48955a202eb49a0002aa94c76b6840680365249005568800c82aa948174a2682200bad2280554a44810181308090462210880)) else (if k ≤ 10240 then (0x8ed11a2f4468bd11a2f4468bd11a2f44499d91a2b6455da9080abb52080576a480345e88133b2100267641084500c0588c1422048b51023b446bbd11aef446bbd11aef446bbd11aef44898592534a46bbd11aef45b6db50151a2a146040300a7f100200c1aef45b6d405458a8318100106db5015122a04604036d952250151e40300a87180200c1a6165b060177a2c0220e9a5253e81805de8b10800802ef444805de8881c8e018240588c14220699591a6b6469ad91a6b6469ad91a6b6469ad92072a469ad91a6b64a47146a30144a286c20200401840e548d32b2517809ad94218009ad92029069ad91a6b64a3f145630143a285c20200301030e54947a28a451381050c84040060d32b252d8a5914ae042101851c8a4f147628dc0830030a4b149a29240806146628c40c28b40830290a451486061482040135b26042200a23144206143e040135b2a4200135b220620c058281a6564a5514a61414a20403009bd1400137a260026f448064026b6400e4026f4488504813118484428069859083924698591a616408b595218008b592039008b594220048ad10229444bbd11836a44bad112eb444bad112eb444bad112eb444bad112eb446bad12334400803060da912eb458835d6891962011a623444678c080080301005d688804bad1420c0a02c260a09025d68991c845da89176a245da88c185244cec8c185240687f90fee040807d90fae140faa0400018419860c2912ed45483061490121fcc3f7810201f443e68503e48100020844058807020803fa87f10a07ed020403e987cf1207cb0f8e040a0000c161176a23f580bb51520808bb511f6c05da8a904045da89176a240c8805100200c1ffc40980bb51202908bb5122ed4480f0ff6200301040e8829103e206c0830030831104e20944118180840102e20540c204408302908031002060ffa040176a2a4200c058281fa43f38183f287e30b07e1030503ef87dd0b01005da8a904050240176a200621304bb5112ed444bb5120bc416882b0301005da8a000bb51300c0582802ed448084503900bb51323020870361a04bb51220c1b12306948c1a923be876f0007870efe100ee200040600c820d33b224dac8936b224dac8d36b23bd809b596208060d29126d658834dac8ee6026d6588201e543c1878f0f0a1e04082003078d0f161e240c040136b240621807790eee060eea040136b2c4100c058281267647930f220403009b59300136b240520136b200026d6508502612009b5932201c824d2c8914a2047e88174a215da8881b52206d48bca178c2f081020060176a200820576a2e41036248bb5122ed448bb511030a44bf092e1254080003040c291030a44b1090611f408003904bb09221234080009a612f425c81020124c2478502458100006099e12d425781020121c24085023d81000136c26884cd0208025b84b30a04ad02040244848512047f08f2040a0000c720b09826e84d909ae13540c041804cb0992131c0c14098a130c2c13040c041004ab0952129c0c24094a128c2c12840c127c24e89824d84990305808140800bb51003120870361a24845da889be02ed450805da89900bb51402800bb51300176a24452081a1244dac9136b244dac881a121ee83b5076604000181c8837d06ea0e641d583d9075e0ea4080007e20f6c1eb810200ec41d68501d381000060b03cf073e0e5c080007da0f4c1e6810200e8c1ce8501ca810000e4c1fc83ef07d6041003d507a214079604074a0e84480e6c2800080a00c163909820083f707ea0fcc0c041803e907ce0f940c1407c60f842c0f7c0c041003c9078e0f140c2407860f042c0efc0c0ef41dd8981dc83b703058081408038f071a0607160e242c0e1c0c24070a0e0c4c0e041bf8182c0dec1bc8981bb85808140018870361a20820183ff07fa0fec0c0420009b59300136b240522411888920536b28410362440d891033242d905aa0005ba0b6c200b5c00080c019040b7c04d6c90009ad9100535b2c40a6b654804d6c991c814dec8135b20472882727c1373e09a81808003e0ac9f7c180810026604c4097818287c12d0b012b03010007df7df06020800ab9f05540c143ef8b1f06020129024e04940c24024604842c047c0c7df26023a046c0c16020500010391f7df7c18083002be7df060a1f7c58f8301040054c0a8814f03090f829a160296063ef931f7c182c040a0119022e04540c34022604442c043c0c24021a042c4c04240838182c7df36020a26020604040c1602050001031209247df7df0602100fbef83050fbe2c7c18083002ba05240a38145030d02003fc07e80fb0311007c80f70b00f5030d0007df7df360204007980eb01d2360a1f7d18f9b010007c13b3ef830102003b407280e30305007080df0b00dd03010007c15b031f7c58f83050fbe2c04028605042c04fc0c7c13d0b050f8204007880ef0b00e70a000502612080a402e5450804980a70122023c0468180800015e029405180a10301020022c04480870305004280830b0081030100082016202b405580a90301040027c04e809b0305004c80970b00950301003f807d00f60612007900ee1600ea0600e601c44c01bc0368182c040a00020724900995962041d1204cacc100995902636409b59) else (if k ≤ 10241 then (0x83f444aa51083d4455529083d2435529420416a23fcbc92aa524aa948ff2d23fcac8ff2d23fcac8ff2b2baede0203175db4045d77109176b0101808160a175d76501018bb1975d7404042ebb0808bae245d7c04062ebb4848bad808bae445d9cbac808240602058287013090b86aa52a05cec1aa94a8175c8cbaeba58080c5d0cbae72020217492eba3808bae245d1404060b175d04045d75109173701010baeaa122e7e022eb9117532e7a0209018bae445d3cb9a808245d7322eae222e9a5ccc0412030102c14130901aa9486aa521aa94aeb9917222e5a5c9c041203175cc8b98888b95972501048bae645cbcb948484406020582850241086c3430118888006aa52802365648d9592365a48d959599c0c04012003aed48aab522aad48eab523aad491b2d21aad4b00355a9020908d9591556a5802aad48aab52b2a96453001808594c46cac91b2b2b2e81024598cb2f848b32966111165b090100c5944b27964d03010b2596492c8e06020155a908110155a912300c8b2c9657020155a91802ab52c00214075da9590cb208100c0d56a4355a958fc0c04190155a92202ab5224500b0501aad4a00e04c2406ab52604238068b591d76a4a0355288aab52355288aab52345e88d54a23aed48ebb52155288abb52b138180820180755a91167a4604aed486ab523aed4ac5206021001aad4990155a9302810805528880e02aad4891202c460a110a415c7a428b5940041ea237cec8df3b237cecabb6576424575c04060220015d288574a215d288574a2aea95d31115d12b9e02090182c040a02ba51600574a2a00ae944c0e02267644ba5112e9444ba5112e9446bbd112e9444ba51546c25d28b004ba51500301025d288974a2a92951f0915170174a244600c04ba51500315230d33b224545415d289100ba51123004ba51502a3a5444c0549ca90888a8c95131918030543ca8690805d28991400c040174a204280974a225d28aa160ae9454805d28a10180802e944c880380b09828240974a260700d74a235d288d74a235d288d74a234cec90bb5235d288d74a235d288d74a2a11941328140327ea3020005da92003020301ae9446ba511ae944699d90176a50010180206ba511ae94541d28125027f24027da4f9c404f9420300301034ceca84e50844450a4a128c8a0f88808060cbb5242ed4a7ee4fac9f4810400176a42060062822505ca068c808506ca0c941502108a07940b020c80c2176a5407280a040313ff27fa4fec0c042802082113f127e64fbc080600bb521002e945086002e944c88002e94480a402e94488a002e9444805d28880a02c140174a20402e944007062301204c461211034cac903a52345a88d14b2345a88d32b240e948d32b234cac8d32b21aa94a74e4e94284e8c0824190182c122f6481d292074a481d294e849cf8509ce8100c4e6c9cc8509cb810045ec83108045ec90058045a899098483029081d29022f6458045eca104080022f640070361a1881aa9486aa521aa9486aa521aa948516a204cac9c0586c040a0d01452890088a0122d4420f510ae9444bad11836a44ba5112e9444ba5112e9444ba5112e9446ba510ae9451ff0174a2a402e945080c0ae94480601836a44ba51520d74a28fd88090191fd1812052402402906090382ba51500174a280420301005d28880a025d28990e02c360a0d025d2891188306d48c1b52306d48c1b52306e4a35e466c8cc81040460c8c08508b8916f12000201803058e4820d33b224dec8c1b5224dec8d37b28bf829bd9520175a2840a6f6400201836a42bad1420d37b28b9809bd9520137b2840a6f6400201836a51a12316461c08200137b22052237246f48dd91b7021480c46ac8ca9191020808d691a9021197232614231e04100188d2919f0211a7234614233a0403118d231214230a040137b20c20290c08be91790a117502117b22ee1403009bd9520805824ceca36a46cc2846c408060575a204dec8b0c0841836a409bd9160137b2a402eb450800281309070361a02bad1322018824cec841e9214daca9100245a88417a215d688574a2206d48574a2c410362440da91036a440da9103724f2f1e423c7c08201e1a3c2c283c24083bdc77a8907798500010140187788ee11dde3b8c7958f1b1e2e04100f051e02141dfa041dd63b9c2800080a0483c1c77680077d8ee5000f371e5a3ca408301e3a3c64283c5408201e063bfc283ba40010140900c381a1882c0ae9442ba510ae94429b590ae944f351e4e301e26200136b220061e663c94603c4477c840403ce47989007918c07878800c040174a200380b0504852131c815d28a1040d090a6764299d910342409bd9160537b2a40a6f650804dec9108080620537b214dec841fa2106c49132b244cac9132b2107e4841f926a48d411a7e34f40c04100d2f1a5a34ac0c141a52349c2c34940c041a1a342c68481848341c6828586818186808cff130cfd0b0102800080a06888ce919c204000d4b19f6339c6a28d391a6a34cc2c04100d211a3a346c2c141a2e34544c344c2c0419f233d46798584833bc6768986758586728ce3130102800080d86a38d43020d3b1a6e141a6204100d231a3e241a321419ee33c4480008018683014188700a65642995933746878cdf19b6040011804cac9b0502002656498a44822100e40a656508107848536b2a40a676409b59) else (0x20f51102d2465d69280816a21aad49c108105a88cb2d225d288974a225d288974a242ed49137a242ed49137a225d28aeb911ecf3d920209018bae447b34f63808245d7323da2223d967b1404120301025d28aeb99177afc24220137a204060974a2805dec3111ebd3d72020904ba51402eb991ec13d761211177adc647ad4444003005da9080214090420974a225d28aeba11eb33d62221901808302c1482c360a0d025d289018032eb48db392255288aab52255288aab52345e890ba5232eb488bad2045ec83040401b6724555a91d56a5e8b3d0a200aab52640556a48860060cbad22aad4991e913d1e323d127a1c64303d1a223d06200301002e948c100045ec88108045ec80005d290802ab5224480b11828442814830cec841f92107e48915a2005e8930c8a4300915a224083d444ba511834a44ba5112e9444ba5112e94449b591267644ba517564ea88c0ea59d470808004dac8004ba51420974a264060c1a5225d28a1069b59756c24ceca11d573a9e303a92203aaa75346042200e0ea284024cecbaa6400136b2603203000d69000214090161b0506812e94488a412656449959083f244ba51126f6441dc9240137b284362904080083f2420f4912e94440da912e94440da910372440da90ae945485026121c824dec8574a290420d32b2206c48937b225d28881b5214cac8137b240160137b264361a1486012e9444824cec8933b224dac841a92081020020fc922e14420d090834244b851026564d864522004b85112041a1224cec910499d9)))))) else (if k ≤ 11266 then (if k ≤ 10274 then (if k ≤ 10244 then (if k ≤ 10243 then (0x82d04419f91874a46bad11aeb4461bd11aeb446bad11aeb44419e914083a9235d68883ad208006f645864006f4448007e4800804c242c1188802eb442084400833b220cec9155a2105a4a3040801a676440da91a6f6469bd91a6f646bad1003d24d820141a040da902eb44c85042200419691065a461b511034a400fc9461a04080083f2420f09) else (0x20f49)) else (if k ≤ 10273 then (0x6d9491975a465d691975a465d690a6d6548200a6d6400e4200db2922aa948d74a234da88cbad234dac90ba5333e85133da6791226770a0c004cac820a00c0d54a46d9496db1436080606aa5205d288208814dac8174a23030120c815d288136b20c201c098680ae94440800d54a44884501132b21ba94910899590dd4a488145ac98028b59200516b220400974a232e948cba5232e948cba5232ea4caa695152a18106094dd29a851296a52b120404002eb440030060b188e41a65646bad10ae9444ba51126d6449b59953d2a8a54d0201929fa53b0225414a7a144a7204030c015d28ca6694c44894bc28061002ba51952d2a48512a381015d289800ba512003108500ae944c815d28880e02c361a02ba51222014834cac8936b220ea48a029b594220049a5918352460d491834a460d4918352460d499155228881224a44100040101803058e4820932b2306948536b214dac8932b322982995904489e913428912c0820488e911448910c2890fd21e8d121d89000101802030260536b2a40a6d650814dac91100c40a6d6429b59) else (0xcbad2345a88cbad232eb48cbad2145ac93000401a2d24355290975a450700d54a4486448210699591974a44ba5112e9444ba5112e9444ba5112e94449959126d6449b59a1954318c94308c070026d648890400136b240060b118081422108a01a656465d491aab444ba5112e94429b59126d6449b59126d6449959a17c12e949000ba513218005d2910040d024cac84bad205d2899080480ae9448802eb482060902623110a4400d32b234d2c8d32b214dac980d88018352460d491834a460d2918352460d49126565f9f14409f0420300175a200080c0182c623904ba511265644bad10a6d6440f490a6d650815d288932b2fcf7e101000bad1000574a210160536b2fcf86200401815d28a100ba51320c0e068300536b244262904995912656449959126d6421d69040004080))) else (if k ≤ 11264 then (if k ≤ 10306 then (0x1365244d9491175a445d6912e94455529026d65102c122104080) else (0x1ba90811ca235da88d76a235da88d76a235da88d30b23ae148d30b2db6d821080c1d70a4a15365098a1103010a41d70a4a0f141a04030a09140a041416281c28280c0806291002c1a6165b6c10db6286c100c160176a28042280698596db143608060176a2a002ed4500641d70a4a0113fe1413fa040300bb51520176a284300176a240620176a2446014098ac242a0699d9083b2420ec91a6764699d927ec007648a000ec90403008a59420114b2604029008a59203901752932280374a1023f444bb511832a44bb5112ed444bb5112ed444bb5112ed446b9d11aed447af0176a2c402ed4548401832a44bb51520976a225da88d76a23d58800c040c19523dd87b30f62041801825da88976a23e087b9200200c12ed447bf0f6e400407bd0f6a400f8a1f0ca0080301005da898188306548f5a060019520802ed458840180b05005da88800bb51420176a26460141604c5612150e41a6b6469ad91a6b64698591836a449ad91836a449ad91836a460da9083b247550e821cfc08200e661cc4281c8c39089000100c0182c1a6b6472f0135b2c4026b6548201836a449ad952041d9224d6cb1060da91d1c04d6c901883a8873b0e6e041007350e9e1ce4401d9c3a98c039e880101803076d0ec61d943b08100c400e961d14081d343a48503a18100c300135b240620b0498591dac3b48100c12616475d0eb2040ebe1d6c281d5c08060b009ad9300135b2404029060da91cb439485039281039587270a0182c026b658804d6ca9040502612009ad900390e06c3441009ad942281208c440935a224126d6437521022f440bad10aef4440ca91aed444770176a26002ed458805da8a900bb51320176a2405039040c891036a48bbd122ef4440da91036a440dc90d841a6834b02080196832b0a032902030105fe2405fa14000405006081b521a98339066604100313061a14060e040800bbd1003102eb060602ef4400c40bb41ae8347068604100325064214063a0405f20bd4480bc42800080a018d82ef00036906be0d6c083006920d14280d040820064e0c8c480c7c280bec17b8d01798900010140181b8836706ca0d8c0c0420035706a20406b20d54280d3c080618033f067a0cec0c24066e0cd40c0cc4197818081410031706222406160c14081406320c54680c3c18485048060800bbd100310e02c721302bbd10dcc1b7836d06d6060214005de8a000bbd1200b14890441b20815de8a1040c89083a242d305a20b3c16681808300134b24002696440e4820534b2c40a6d6409bd902294420f09083b2420ec901a4030805f00ba0602080027804d0096060a0049008e16008a0602002f005a00ac0c240052009c2c00940c008c01089800f8580814000405000c400580030200000480370022001c080000aa00f401a81020005c007850002810002600ca016402981040010401d85001981000d801512000d0a0002001ac0338063020c002d80570a005102080021803f1200390a001d003234002624000400c161b0a0e438410099d96204181204decb100985902616409d59)) else (if k ≤ 11265 then (0x28a5912ab4428ad91556a420f490d56a548105e88df3b237cb48df3b22fc2c8bf0b2a8495071115052a0602090182c040a02bad117e1642bad153fca7c888a7994ed010480c53f4a7b888a7894eb01048a8094fb1914f529de121114e90101808160a1c1000aeb458034cec8d33b22f8f48d33b234ceca7c24f74444f649ea808244f8c9ef8c89ed8889eb93d30104808060b050e0800eba5215d688975a215d688975a235da88d76a29e482bad1220575a22412eb454034cec8975a2a01aeb4475d294edc9e893b5280100c4f1c15d689113cd278632277a220213cf279604278a4f040832277e4eec08220313b327624ebc0c040575a215d68a75a06020c805d688400bad12228108700aeb442bad14ee40c040175a2a0120b05015d688eba529d5818080aeb450805d689900bad1222012005d688102bad1300175a2405813158485429180355288d54a2345a88d32b232eb48d54a235528841f9234cac8cbad2107e48cbad232eb48d32b232eb4841f9232ed4a71e300c01822ed4840355294e4c9c88100aa948c0500aa9498108800554a4802c520154a22028130355290d54a449959126565395030580aa94a0015529300205064500154a200381b0d0c40d54a488c0582b150107e88514b215d688974a2306d48d33b225d688975a2306d4841e9225d68a2b20aeb448025d68a9020f49454c05d6890148306d4a2da45548b1916102115718060800622d245ac8b38100c457c8ae915b0301005d688410005d689814815d68a2a206001b520802eb454840280a09005d68880e02c0aeb442bad10aeb442bad1459415d68a002bad1300305808140575a240421b0d015d6899140c412656420f4912656429bd92021140107e48514b215d288574a2206948575a2c4083c2429b5952041e9214deca9029b59083f2420f090ae34508106848537b2a40a6d6409bd9) else (0x417a232cf4841f92107e0841f920aa9491060a450041ea225d28841e9224cac8932b224dec8174a2702028108107e4841ea225d28841f1224dec8574a2b0320932b224cac881a52007aca3040800ae94408107a4841f1204cec81020fc9)))) else (if k ≤ 12288 then (if k ≤ 11297 then (if k ≤ 11267 then (0x833d220cf48d75a2007b4a2080a0083d2420d89) else (0xcbad21aa9499028b59300d32b232e948574a2a4500d32b224dac88ba9248126d64499590a6d64c0480a6d6480a4500d32b214daca8060d291036a440f491834a440da9103d244995912eb4440da9103d25f7cc121c881219a4290004010060932b225d68bef821f7c504090bd2158912138002034181f90d44090b4207df90dc403048621004009959040175a200063111080180b1c8502641029b5952081e9214daca9029b59)) else (if k ≤ 11298 then (0x26ca489b29222eb48936b222eb48574a2442829080a01b65246ba511b652465d4912e9444aad113652455529136524d014dac90029b5910181506c5220118a01265644995912656440f4912e94429b59362904010eb482080a0) else (0x2e2423456887e2d21076482aa5284401b0375a105d4844ba510fc3c420f0902ed4588600fc3c4499593207e1e205da8a100bb51400176a26002ed448805da890140a4126d641f0210606ea420ba508177a215d68841e1215d68b1020e090a6b6548107248135b2a40a6964175210834240b8d152041d1204ceca9009a5902656409fd9))) else (if k ≤ 12290 then (if k ≤ 12289 then (0x83d4420f490d56a548107e887e0f21f83c87e1e215d688575a215d6887e17215d68a752060175a24402eb444870260209064604002bad15007e1f23aed486aa52a450041fa21456c87e0f215d28a8069959083c242bad15230049959083d242ba513228020f51082d442ba511036a42bad152041f1215d68a9020f490a6d654814dec8433b2107c48533b2a4083f2429959) else (0x83d444d9491556a44d949003fa4c00850041e92105a88974a20f808820499d9126d6400f692428020f4908362420d49)) else (if k ≤ 12291 then (0x20f49) else (if k ≤ 12321 then (0x13652445d690ae94508a01a656429b5950041f1214daca9029b59) else (0x9b2922aa9489b29212eb490090a0))))))))
def tapes (n a b : ℕ) := tapesAux ((n*32+a)*32+b)
end PentagonCover

-- Band2

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_2 : ∀ a≤18, checkedBand tapes 2 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band3

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_3 : ∀ a≤17, checkedBand tapes 3 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band4

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_4 : ∀ a≤16, checkedBand tapes 4 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band5

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_5 : ∀ a≤15, checkedBand tapes 5 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band6

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_6 : ∀ a≤14, checkedBand tapes 6 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band7

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_7 : ∀ a≤13, checkedBand tapes 7 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band8

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_8 : ∀ a≤12, checkedBand tapes 8 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band9

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_9 : ∀ a≤11, checkedBand tapes 9 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band10

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_10 : ∀ a≤10, checkedBand tapes 10 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band11

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_11 : ∀ a≤9, checkedBand tapes 11 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Band12

namespace PentagonCover
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_12 : ∀ a≤8, checkedBand tapes 12 a=true := by
  intro a ha
  interval_cases a <;> decide +kernel
end PentagonCover

-- Exhaustive

namespace PentagonCover
theorem exhaustive (c t : V) (total : c.total+t.total=20) (low : 2≤t.total) (high : t.total≤12)
    (canon : ∀ k<10, c.pack t ≤ (c.relabel k).pack (t.relabel k)) : Outcome hardKey c t := by
  apply checkedBand_sound (tapes:=tapes) c t total (regCanon_of_full (by omega) canon)
  have ha : c.a ≤ 20-t.total := by change c.a+c.b+c.c+c.d+c.e+t.total=20 at total;omega
  generalize hn : t.total = n at *
  interval_cases n <;> first
    | exact certified_2 c.a ha
    | exact certified_3 c.a ha
    | exact certified_4 c.a ha
    | exact certified_5 c.a ha
    | exact certified_6 c.a ha
    | exact certified_7 c.a ha
    | exact certified_8 c.a ha
    | exact certified_9 c.a ha
    | exact certified_10 c.a ha
    | exact certified_11 c.a ha
    | exact certified_12 c.a ha
end PentagonCover

-- Finite

namespace PentagonIndependent
open Finset

def testCoarse (s : Cell → ℕ) (L : Certificate) : Bool := decide (budget L s < ∑ e, edgeLower s L e)
def testStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  decide (budget L s < (∑ e, edgeLower s L e) + ∑ c, (s c : ℤ)*lo c) && checkLocal s L lo

theorem testCoarse_sound {s : Cell → ℕ} (M : MassData s) (L : Certificate)
    (rv : admissible L=true) (coarse : L.all (fun wr => coarseRow wr.2)=true)
    (h : testCoarse s L=true) : False := by
  refine reject_local M L (fun _ => 0) rv ?_ ?_
  · intro x; simp [coarse_zero L coarse]
  · simpa using (of_decide_eq_true h : budget L s < ∑ e, edgeLower s L e)

theorem testStrong_sound {s : Cell → ℕ} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (rv : admissible L=true) (h : testStrong s L lo=true) : False := by
  simp only [testStrong,Bool.and_eq_true] at h
  obtain ⟨gap,point⟩ := h
  exact reject_local M L lo rv (fun x => checkLocal_sound point (M.active x) (M.possible x))
    (of_decide_eq_true gap)

end PentagonIndependent

-- Fast

namespace PentagonIndependent
open Finset

def cix (n : ℕ) : Cell := ⟨n%15,Nat.mod_lt _ (by decide)⟩
def eix (n : ℕ) : EIx := ⟨n%40,Nat.mod_lt _ (by decide)⟩
@[simp] theorem cix_val (c : Cell) : cix c.val = c := by ext; simp [cix,Nat.mod_eq_of_lt c.isLt]
@[simp] theorem eix_val (c : EIx) : eix c.val = c := by ext; simp [eix,Nat.mod_eq_of_lt c.isLt]

def fastPair (e : EIx) : Cell × Cell :=
  (cix ((0x43210443322110043210eeedddcccbbbaaa98765 >>> (4*e.val)) % 16),
   cix ((0xedcba85796857960432176965859798687559876 >>> (4*e.val)) % 16))

theorem fastPair_eq : fastPair = edgePair := by funext e; exact (by decide +kernel : ∀ j, fastPair j = edgePair j) e

def quickFixed (a b : Cell) := (0x400040004000400040048014001400140094129452845284528652 : Nat).testBit (15*a.val+b.val)
def quickVar (a b : Cell) := (0xb000b002a006800682c902e80aa81a281b200000000000000000000 : Nat).testBit (15*a.val+b.val)

theorem quickFixed_eq : quickFixed = fixedEdge := by funext a b; exact (by decide +kernel : ∀ i j, quickFixed i j=fixedEdge i j) a b
theorem quickVar_eq : quickVar = variableEdge := by funext a b; exact (by decide +kernel : ∀ i j, quickVar i j=variableEdge i j) a b

def fsum {A : Type} [AddCommMonoid A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | k+1 => fsum f k + f k

private theorem fsum_spec {A : Type} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    fsum f k = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp [fsum]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simpa [fsum,ih]

def sumE (f : EIx → ℤ) := fsum (fun k => f (eix k)) 40
def sumC {A : Type} [AddCommMonoid A] (f : Cell → A) := fsum (fun k => f (cix k)) 15
@[simp] theorem sumE_spec (f : EIx → ℤ) : sumE f=∑ e, f e := by simp [sumE,fsum_spec]
@[simp] theorem sumC_spec {A : Type} [AddCommMonoid A] (f : Cell → A) : sumC f=∑ c, f c := by simp [sumC,fsum_spec]

def qSource (rev : Bool) (e : EIx) : Cell := if rev then (fastPair e).2 else (fastPair e).1
def qTarget (rev : Bool) (e : EIx) : Cell := if rev then (fastPair e).1 else (fastPair e).2

def qec (r : ProofRow) (s : Cell → ℕ) (e : EIx) : ℤ := match r with
  | .low => -1
  | .high => 1
  | .cut p | .flex p _ => if maskColor p (fastPair e).1 = maskColor p (fastPair e).2 then -1 else 0
  | .bip k _ => if maskColor k (fastPair e).1 ∧ maskColor k (fastPair e).2 then 0 else -1
  | .tri i => (if e=tri0 i then (s (excCell i) : ℤ) else 0) +
      (if e=tri1 i then (s (coreCell (i+3)) : ℤ) else 0) +
      (if e=tri2 i then (s (coreCell (i+2)) : ℤ) else 0)
  | .rooted a => -(s a : ℤ)
  | .hall _ _ _ _ => 0
  | .link j _ neg => if e=j then sided neg (-1) else 0

@[simp] theorem qec_eq (r : ProofRow) (s : Cell → ℕ) (e : EIx) : qec r s e=r.ec s e := by
  cases r <;> simp [qec,ProofRow.ec,fastPair_eq]

def qvc (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : ℤ := match r with
  | .rooted a => (sumC n * n a : ℕ)
  | .flex p k => if maskColor k c then
      ((2*(sumC (fun d => if maskColor p c = maskColor p d then n d else 0)) - sumC n : ℕ) : ℤ) else 0
  | .hall a b d t => (if c=a ∧ t ≤ n d then (n b : ℤ) else 0) -
      (if c=b ∧ n d ≤ s d - t then (n a : ℤ) else 0)
  | .link e rev neg => if c=qSource rev e then sided neg (n (qTarget rev e) : ℤ) else 0
  | _ => 0

@[simp] theorem qvc_eq (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : qvc r s c n=r.vc s c n := by
  cases r <;> simp [qvc,ProofRow.vc,qSource,qTarget,fastPair_eq,sourceCell,targetCell]
  case link e rev neg => cases rev <;> simp

def qEdge (s : Cell → ℕ) (L : Certificate) (e : EIx) :=
  let z := wsum L fun r => qec r s e
  if 20 ≤ e.val ∨ z < 0 then z*((s (fastPair e).1*s (fastPair e).2 : ℕ) : ℤ) else 0
@[simp] theorem qEdge_eq (s L e) : qEdge s L e=edgeLower s L e := by simp [qEdge,edgeLower,eWeight,edgeCap,fastPair_eq]

def qLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c = 0) ||
    (possibilities s ((List.finRange 15).filter fun d => quickVar c d && decide (0 < s d))
      (fun d => if quickFixed c d then s d else 0)).all fun n =>
        decide (lo c ≤ wsum L (fun r => qvc r s c n))
@[simp] theorem qLocal_eq (s L lo) : qLocal s L lo=checkLocal s L lo := by
  simp [qLocal,checkLocal,variableAxes,quickVar_eq,quickFixed_eq,vWeight]
  rfl

def qCoarse (s : Cell → ℕ) (L : Certificate) := decide (budget L s < sumE (qEdge s L))
def qStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) :=
  decide (budget L s < sumE (qEdge s L) + sumC (fun c => (s c : ℤ)*lo c)) && qLocal s L lo
@[simp] theorem qCoarse_eq (s L) : qCoarse s L=testCoarse s L := by simp [qCoarse,testCoarse,qEdge_eq]
@[simp] theorem qStrong_eq (s L lo) : qStrong s L lo=testStrong s L lo := by simp [qStrong,testStrong,qEdge_eq]

end PentagonIndependent

-- Data

namespace PentagonIndependent
open Finset
def packedSize (p : ℕ) (c : Cell) : ℕ := if c.val < 5 then 1 else (p / 32^(14-c.val)) % 32
def cert0 : Certificate := [(5,.cut 11924),(5,.cut 834),(6,.cut 9942),(1,.tri 1)]
def cert1 : Certificate := [(4,.cut 11924),(3,.cut 5962),(4,.cut 9814),(1,.tri 0),(1,.tri 1)]
def cert2 : Certificate := [(8,.cut 11924),(14,.cut 1858),(10,.cut 9942),(2,.tri 1),(5,.tri 4)]
def cert3 : Certificate := [(4,.cut 10933),(5,.cut 11924),(6,.cut 13910),(1,.tri 0)]
def cert4 : Certificate := [(25,.cut 10932),(56,.cut 11924),(24,.cut 11956),(140,.cut 5962),(55,.cut 9814),(85,.cut 9942),(55,.tri 0),(35,.tri 1),(49,.tri 2),(35,.tri 4)]
def cert5 : Certificate := [(6,.cut 11924),(7,.cut 866),(4,.cut 9942),(1,.tri 1)]
def cert6 : Certificate := [(4,.cut 11924),(7,.cut 866),(7,.cut 9942),(1,.tri 1)]
def cert7 : Certificate := [(6,.cut 11924),(4,.cut 866),(7,.cut 9942),(1,.tri 1)]
def cert8 : Certificate := [(5,.cut 10933),(5,.cut 11924),(6,.cut 417),(1,.tri 0)]
def cert9 : Certificate := [(36,.cut 11924),(39,.cut 1866),(20,.cut 9814),(16,.cut 9942),(6,.cut 994),(13,.tri 0),(9,.tri 1)]
def cert10 : Certificate := [(21,.cut 10933),(23,.cut 11924),(30,.cut 13910),(22,.cut 1748),(39,.cut 5962),(15,.tri 0),(13,.tri 1),(11,.tri 4)]
def cert11 : Certificate := [(6,.cut 11924),(6,.cut 866),(5,.cut 9942),(1,.tri 1)]
def cert12 : Certificate := [(4,.cut 11924),(5,.cut 13910),(5,.cut 5962),(1,.tri 0),(1,.tri 1),(2,.tri 3)]
def cert13 : Certificate := [(6,.cut 10933),(6,.cut 11924),(4,.cut 13918),(1,.tri 0),(2,.tri 4)]
def cert14 : Certificate := [(6,.cut 11924),(5,.cut 866),(7,.cut 9942),(1,.tri 1)]
def cert15 : Certificate := [(5,.cut 11453),(8,.cut 11924),(5,.cut 9942),(1,.tri 1)]
def cert16 : Certificate := [(5,.cut 10932),(7,.cut 1858),(6,.cut 8918),(1,.tri 1)]
def cert17 : Certificate := [(4,.cut 10933),(6,.cut 11924),(6,.cut 417),(1,.tri 0)]
def cert18 : Certificate := [(15,.cut 10901),(12,.cut 11924),(6,.cut 13910),(6,.cut 929),(3,.tri 0),(2,.tri 1)]
def cert19 : Certificate := [(8,.cut 11924),(4,.cut 1750),(10,.cut 1858),(6,.cut 9814),(3,.tri 0),(2,.tri 1)]
def cert20 : Certificate := [(5,.cut 11924),(3,.cut 13910),(4,.cut 5962),(1,.tri 0),(1,.tri 1)]
def cert21 : Certificate := [(3,.cut 10933),(3,.cut 13914),(3,.cut 9940),(1,.tri 0),(1,.tri 1),(1,.tri 2),(1,.tri 4)]
def cert22 : Certificate := [(5,.cut 11796),(5,.cut 1858),(9,.cut 9942),(1,.tri 1)]
def cert23 : Certificate := [(4,.cut 11988),(9,.cut 866),(6,.cut 9942),(1,.tri 1)]
def cert24 : Certificate := [(55,.cut 11924),(12,.cut 15420),(28,.cut 1858),(44,.cut 6569),(15,.cut 866),(14,.tri 0),(11,.tri 1)]
def cert25 : Certificate := [(6,.cut 10933),(4,.cut 11924),(6,.cut 2465),(1,.tri 0)]
def cert26 : Certificate := [(4,.cut 10932),(7,.cut 834),(8,.cut 8918),(1,.tri 1)]
def cert27 : Certificate := [(5,.cut 11988),(6,.cut 866),(7,.cut 9942),(1,.tri 1)]
def cert28 : Certificate := [(5,.cut 10900),(8,.cut 866),(5,.cut 9942),(1,.tri 1)]
def cert29 : Certificate := [(7,.cut 11421),(8,.cut 16020),(4,.cut 1750),(1,.tri 1)]
def cert30 : Certificate := [(12,.cut 11924),(8,.cut 14154),(15,.cut 9878),(4,.cut 994),(2,.tri 0),(3,.tri 1)]
def cert31 : Certificate := [(36,.cut 10421),(16,.cut 10900),(39,.cut 1622),(21,.cut 1716),(44,.cut 363),(13,.tri 0),(12,.tri 1)]
def cert32 : Certificate := [(4,.cut 10933),(12,.cut 11924),(15,.cut 13910),(8,.cut 6325),(3,.tri 0),(4,.tri 1),(6,.tri 4)]
def cert33 : Certificate := [(5,.cut 10933),(6,.cut 11924),(5,.cut 15966),(1,.tri 0)]
def cert34 : Certificate := [(7,.cut 14038),(4,.cut 16020),(8,.cut 4930),(1,.tri 1)]
def cert35 : Certificate := [(5,.cut 11988),(9,.cut 1750),(5,.cut 866),(1,.tri 1)]
def cert36 : Certificate := [(20,.cut 11924),(21,.cut 5962),(8,.cut 874),(1,.cut 9122),(20,.cut 9814),(7,.tri 0),(5,.tri 1)]
def cert37 : Certificate := [(5,.cut 16020),(3,.cut 5962),(5,.cut 9814),(1,.tri 0),(1,.tri 1)]
def cert38 : Certificate := [(7,.cut 10932),(4,.cut 1890),(8,.cut 9942),(1,.tri 1)]
def cert39 : Certificate := [(5,.cut 11924),(8,.cut 834),(4,.cut 9942),(1,.tri 1)]
def cert40 : Certificate := [(32,.cut 11924),(3,.cut 13910),(32,.cut 756),(21,.cut 994),(8,.tri 0),(7,.tri 1)]
def cert41 : Certificate := [(16,.cut 10932),(12,.cut 5970),(20,.cut 9942),(4,.tri 1),(3,.tri 4)]
def cert42 : Certificate := [(4,.cut 10932),(40,.cut 11924),(36,.cut 13910),(8,.cut 1748),(44,.cut 5962),(12,.tri 0),(11,.tri 1)]
def cert43 : Certificate := [(5,.cut 11924),(7,.cut 4930),(5,.cut 9942),(1,.tri 1)]
def cert44 : Certificate := [(5,.cut 11924),(6,.cut 4930),(6,.cut 9942),(1,.tri 1)]
def cert45 : Certificate := [(7,.cut 11924),(4,.cut 866),(6,.cut 9942),(1,.tri 1)]
def cert46 : Certificate := [(12,.cut 1858),(10,.cut 2409),(8,.cut 2473),(15,.cut 4459),(4,.tri 0),(3,.tri 1)]
def cert47 : Certificate := [(5,.cut 11924),(6,.cut 834),(5,.cut 9942),(1,.tri 1)]
def cert48 : Certificate := [(44,.cut 11924),(44,.cut 13910),(4,.cut 4938),(36,.cut 5962),(4,.cut 994),(12,.tri 0),(11,.tri 1)]
def cert49 : Certificate := [(5,.cut 10933),(6,.cut 11924),(6,.cut 2465),(1,.tri 0)]
def cert50 : Certificate := [(5,.cut 11924),(6,.cut 9942),(7,.cut 994),(1,.tri 1)]
def cert51 : Certificate := [(6,.cut 11924),(5,.cut 4930),(6,.cut 9942),(1,.tri 1)]
def cert52 : Certificate := [(4,.cut 11924),(4,.cut 13910),(4,.cut 2237),(2,.cut 866),(2,.cut 9942),(2,.tri 0),(1,.tri 1)]
def cert53 : Certificate := [(10,.cut 11924),(10,.cut 4938),(8,.cut 9942),(2,.tri 1),(5,.tri 4)]
def cert54 : Certificate := [(4,.cut 10933),(5,.cut 11924),(7,.cut 417),(1,.tri 0)]
def cert55 : Certificate := [(16,.cut 10933),(20,.cut 11924),(10,.cut 13910),(10,.cut 929),(4,.tri 0),(5,.tri 1)]
def cert56 : Certificate := [(6,.cut 10933),(7,.cut 16020),(4,.cut 2465),(1,.tri 0)]
def cert57 : Certificate := [(5,.cut 11924),(5,.cut 4930),(7,.cut 9942),(1,.tri 1)]
def cert58 : Certificate := [(4,.cut 11956),(6,.cut 14146),(9,.cut 9942),(1,.tri 1)]
def cert59 : Certificate := [(7,.cut 11924),(7,.cut 4938),(4,.cut 9878),(1,.tri 1)]
def cert60 : Certificate := [(44,.cut 10058),(8,.cut 10932),(36,.cut 11924),(39,.cut 2473),(16,.cut 6475),(13,.tri 0),(11,.tri 1)]
def cert61 : Certificate := [(35,.cut 11956),(15,.cut 4930),(20,.cut 5954),(35,.cut 9814),(10,.tri 0),(7,.tri 1)]
def cert62 : Certificate := [(28,.cut 11924),(28,.cut 2741),(9,.cut 929),(12,.cut 9814),(7,.tri 0),(3,.tri 1)]
def cert63 : Certificate := [(5,.cut 10933),(4,.cut 15966),(6,.cut 16020),(1,.tri 0)]
def cert64 : Certificate := [(30,.cut 10933),(25,.cut 11924),(25,.cut 13918),(5,.tri 0),(11,.tri 1)]
def cert65 : Certificate := [(6,.cut 10932),(15,.cut 11924),(3,.cut 11956),(18,.cut 5962),(16,.cut 9814),(14,.cut 9942),(8,.tri 0),(6,.tri 1),(9,.tri 2)]
def cert66 : Certificate := [(3,.low),(6,.cut 5954),(5,.cut 9878),(1,.tri 1)]
def cert67 : Certificate := [(5,.cut 11924),(8,.cut 14038),(5,.cut 5954),(1,.tri 1)]
def cert68 : Certificate := [(6,.cut 10932),(9,.cut 14038),(4,.cut 1890),(1,.tri 1)]
def cert69 : Certificate := [(20,.cut 11956),(12,.cut 5962),(12,.cut 9814),(4,.tri 0),(3,.tri 1)]
def cert70 : Certificate := [(4,.cut 16020),(4,.cut 2473),(4,.cut 5962),(1,.tri 0),(1,.tri 1)]
def cert71 : Certificate := [(8,.low),(12,.cut 10932),(17,.cut 11988),(12,.cut 1622),(5,.tri 0),(4,.tri 1)]
def cert72 : Certificate := [(28,.cut 11924),(27,.cut 1622),(35,.cut 1858),(8,.cut 9942),(9,.tri 0),(7,.tri 1)]
def cert73 : Certificate := [(6,.cut 11924),(4,.cut 4930),(5,.cut 9942),(1,.tri 1)]
def cert74 : Certificate := [(6,.cut 16020),(8,.cut 5726),(4,.cut 8885),(1,.tri 0)]
def cert75 : Certificate := [(4,.cut 11924),(6,.cut 758),(9,.cut 994),(1,.tri 1)]
def cert76 : Certificate := [(4,.cut 11924),(7,.cut 1890),(6,.cut 9942),(1,.tri 1)]
def cert77 : Certificate := [(8,.cut 1858),(4,.cut 5451),(7,.cut 9942),(1,.tri 1)]
def cert78 : Certificate := [(8,.cut 13974),(7,.cut 15453),(4,.cut 15956),(1,.tri 1)]
def cert79 : Certificate := [(5,.cut 11924),(8,.cut 930),(5,.cut 9942),(1,.tri 1)]
def cert80 : Certificate := [(4,.cut 11421),(7,.cut 11988),(7,.cut 1750),(1,.tri 1)]
def cert81 : Certificate := [(7,.cut 16020),(4,.cut 930),(8,.cut 9942),(1,.tri 1)]
def cert82 : Certificate := [(4,.cut 11924),(7,.cut 866),(5,.cut 9942),(1,.tri 1)]
def cert83 : Certificate := [(5,.cut 11924),(7,.cut 866),(5,.cut 9942),(1,.tri 1)]
def cert84 : Certificate := [(5,.cut 11924),(6,.cut 866),(6,.cut 9942),(1,.tri 1)]
def cert85 : Certificate := [(6,.cut 11924),(9,.cut 866),(4,.cut 8886),(1,.tri 1)]
def cert86 : Certificate := [(6,.cut 11924),(6,.cut 4930),(4,.cut 9942),(1,.tri 1)]
def cert87 : Certificate := [(4,.cut 13974),(6,.cut 4459),(8,.cut 4930),(1,.tri 1)]
def cert88 : Certificate := [(7,.cut 11924),(7,.cut 14146),(4,.cut 694),(1,.tri 1)]
def cert89 : Certificate := [(7,.cut 11924),(5,.cut 14525),(5,.cut 8918),(1,.tri 1)]
def cert90 : Certificate := [(7,.cut 11988),(6,.cut 15581),(5,.cut 6505),(1,.tri 1)]
def cert91 : Certificate := [(7,.cut 10932),(6,.cut 13974),(5,.cut 866),(1,.tri 1)]
def cert92 : Certificate := [(8,.cut 10900),(4,.cut 11453),(7,.cut 9942),(1,.tri 1)]
def cert93 : Certificate := [(9,.cut 13643),(5,.cut 1782),(5,.cut 5954),(1,.tri 1)]
def cert94 : Certificate := [(8,.cut 11924),(6,.cut 13910),(4,.cut 1750),(12,.cut 5954),(3,.tri 0),(2,.tri 1)]
def cert95 : Certificate := [(8,.cut 11924),(6,.cut 1858),(10,.cut 9942),(6,.cut 994),(3,.tri 0),(2,.tri 1)]
def cert96 : Certificate := [(2,.cut 10429),(4,.cut 11956),(3,.cut 9154),(6,.cut 9942),(1,.tri 0),(1,.tri 1)]
def cert97 : Certificate := [(4,.cut 3764),(5,.cut 866),(7,.cut 9942),(1,.tri 1)]
def cert98 : Certificate := [(12,.cut 10429),(20,.cut 14038),(25,.cut 4459),(18,.cut 994),(6,.tri 0),(5,.tri 1)]
def cert99 : Certificate := [(23,.cut 11924),(10,.cut 5954),(2,.cut 866),(15,.cut 9814),(5,.tri 0),(3,.tri 1)]
def cert100 : Certificate := [(5,.cut 11924),(6,.cut 1750),(4,.cut 866),(1,.tri 1)]
def cert101 : Certificate := [(30,.cut 10421),(66,.cut 16020),(24,.cut 1782),(20,.cut 2473),(25,.cut 930),(15,.tri 0),(11,.tri 1)]
def cert102 : Certificate := [(1,.bip 14814 10388),(11,.cut 10900),(15,.cut 9942),(11,.cut 994),(4,.tri 0),(3,.tri 1)]
def cert103 : Certificate := [(12,.cut 11956),(8,.cut 15517),(7,.cut 5954),(8,.cut 758),(10,.cut 9814),(5,.tri 0),(3,.tri 1)]
def cert104 : Certificate := [(12,.cut 10050),(12,.cut 13910),(12,.cut 16020),(6,.cut 9942),(4,.tri 0),(3,.tri 1)]
def cert105 : Certificate := [(3,.cut 1866),(5,.cut 4459),(3,.cut 898),(3,.cut 9942),(1,.tri 0),(1,.tri 1)]
def cert106 : Certificate := [(39,.cut 10421),(60,.cut 11924),(16,.cut 15420),(36,.cut 2537),(5,.cut 875),(13,.tri 0),(12,.tri 1)]
def cert107 : Certificate := [(10,.cut 11924),(2,.cut 14038),(9,.cut 2229),(3,.cut 874),(6,.cut 9814),(3,.tri 0),(2,.tri 1)]
def cert108 : Certificate := [(40,.cut 11988),(28,.cut 5718),(24,.cut 5962),(4,.cut 995),(8,.tri 0),(7,.tri 1)]
def cert109 : Certificate := [(3,.low),(2,.cut 11924),(3,.cut 13974),(1,.tri 0),(1,.tri 1)]
def cert110 : Certificate := [(66,.cut 11924),(14,.cut 1750),(45,.cut 2229),(30,.cut 2473),(10,.cut 4938),(15,.tri 0),(11,.tri 1)]
def cert111 : Certificate := [(24,.cut 11924),(12,.cut 13910),(12,.cut 5962),(4,.tri 0),(3,.tri 1)]
def cert112 : Certificate := [(1,.bip 29597 8852),(3,.cut 11924),(3,.cut 14154),(4,.cut 5718),(1,.tri 0),(1,.tri 1)]
def cert113 : Certificate := [(20,.cut 1866),(30,.cut 4459),(24,.cut 9942),(10,.cut 994),(5,.tri 0),(6,.tri 1)]
def cert114 : Certificate := [(24,.cut 1622),(40,.cut 3764),(28,.cut 5962),(4,.cut 758),(8,.tri 0),(7,.tri 1)]
def cert115 : Certificate := [(12,.cut 10932),(28,.cut 13910),(27,.cut 13974),(43,.cut 16020),(44,.cut 5962),(14,.tri 0),(11,.tri 1)]
def cert116 : Certificate := [(5,.cut 11956),(1,.cut 13910),(5,.cut 14036),(4,.cut 5954),(1,.tri 0),(1,.tri 1)]
def cert117 : Certificate := [(4,.cut 13910),(3,.cut 1866),(5,.cut 3764),(1,.tri 0),(1,.tri 1)]
def cert118 : Certificate := [(4,.cut 10933),(7,.cut 16020),(6,.cut 2465),(1,.tri 0)]
def cert119 : Certificate := [(7,.cut 11924),(4,.cut 14997),(7,.cut 2465),(1,.tri 0)]
def cert120 : Certificate := [(5,.cut 10933),(5,.cut 11924),(5,.cut 4513),(1,.tri 0)]
def cert121 : Certificate := [(5,.cut 10901),(5,.cut 11924),(7,.cut 2465),(1,.tri 0)]
def cert122 : Certificate := [(5,.cut 11956),(5,.cut 13642),(8,.cut 13918),(1,.tri 0)]
def cert123 : Certificate := [(5,.cut 10933),(6,.cut 11956),(6,.cut 15966),(1,.tri 0)]
def cert124 : Certificate := [(25,.cut 10933),(35,.cut 11924),(25,.cut 13918),(5,.tri 0),(12,.tri 4)]
def cert125 : Certificate := [(7,.cut 11924),(5,.cut 15966),(5,.cut 5450),(1,.tri 0)]
def cert126 : Certificate := [(5,.cut 1662),(5,.cut 7498),(8,.cut 9876),(1,.tri 0)]
def cert127 : Certificate := [(6,.cut 10901),(6,.cut 13918),(5,.cut 16020),(1,.tri 0)]
def cert128 : Certificate := [(6,.cut 11924),(5,.cut 2465),(6,.cut 8885),(1,.tri 0)]
def cert129 : Certificate := [(14,.cut 10932),(4,.cut 11924),(36,.cut 5970),(24,.cut 9942),(6,.tri 1),(7,.tri 2),(9,.tri 4)]
def cert130 : Certificate := [(23,.bip 20091 1618),(8,.rooted 8),(1,.rooted 9),(7,.flex 779 512),(2,.flex 532 2048),(8,.flex 778 512),(7,.flex 265 2048),(45,.flex 786 256),(12,.link 3 false true),(2,.link 9 true true),(105,.link 3 true true),(16,.link 10 true true),(58,.link 9 false true),(25,.link 10 false true)]
def lo130 : Cell → ℤ := ![48,0,192,48,192,0,0,0,(-20),(-161),0,(-70),0,0,0]
def cert131 : Certificate := [(90,.bip 20091 1618),(23,.rooted 8),(8,.rooted 9),(6,.hall 9 8 11 1),(30,.flex 779 512),(143,.flex 258 512),(122,.link 3 false true),(41,.link 9 true true),(142,.link 3 true true),(181,.link 10 true true),(192,.link 9 false true),(105,.link 10 false true)]
def lo131 : Cell → ℤ := ![504,0,552,504,552,0,0,0,(-405),(-59),0,(-308),0,0,0]
def cert132 : Certificate := [(46,.bip 20091 1618),(9,.rooted 8),(1,.rooted 9),(1,.hall 8 9 11 8),(10,.flex 267 512),(1,.flex 778 512),(22,.flex 770 512),(11,.flex 532 2048),(12,.link 3 false true),(4,.link 9 true true),(98,.link 3 true true),(26,.link 10 true true),(93,.link 9 false true),(25,.link 10 false true)]
def lo132 : Cell → ℤ := ![80,0,216,80,216,0,0,0,(-32),(-157),0,(-137),0,0,0]
def cert133 : Certificate := [(36,.rooted 0),(6,.rooted 8),(6,.flex 267 512),(9,.flex 532 2048),(42,.flex 770 512),(103,.link 3 true true),(55,.link 10 true true),(70,.link 9 false true),(12,.link 10 false true)]
def lo133 : Cell → ℤ := ![0,324,144,0,360,0,0,0,0,(-45),0,(-115),0,0,0]
def cert134 : Certificate := [(14,.low),(5,.rooted 8),(5,.rooted 9),(5,.flex 514 16640),(68,.flex 258 512),(4,.flex 530 16640),(59,.link 3 false true),(23,.link 9 true true),(1,.link 3 true true),(83,.link 10 true true),(83,.link 17 true true),(46,.link 9 false true),(46,.link 10 false true),(46,.link 17 false true)]
def lo134 : Cell → ℤ := ![175,0,175,175,200,0,0,0,(-124),(-18),0,(-84),0,0,(-84)]
def cert135 : Certificate := [(12,.low),(3,.bip 24155 1618),(5,.rooted 8),(5,.rooted 9),(62,.flex 258 512),(7,.flex 514 4352),(5,.flex 2581 512),(2,.flex 2580 512),(58,.link 3 false true),(22,.link 9 true true),(3,.link 3 true true),(80,.link 10 true true),(80,.link 12 true true),(47,.link 9 false true),(47,.link 10 false true),(40,.link 12 false true)]
def lo135 : Cell → ℤ := ![175,0,200,175,175,0,0,0,(-126),(-12),0,(-88),(-60),0,0]
def cert136 : Certificate := [(11,.low),(5,.rooted 8),(5,.rooted 9),(4,.flex 790 256),(64,.flex 530 256),(4,.flex 267 512),(6,.flex 778 512),(6,.link 3 false true),(75,.link 9 true true),(66,.link 3 true true),(15,.link 10 true true),(51,.link 9 false true),(51,.link 10 false true)]
def lo136 : Cell → ℤ := ![175,0,175,175,175,0,0,0,(-116),(-125),0,(-105),0,0,0]
def cert137 : Certificate := [(35,.bip 25533 8852),(8,.rooted 0),(13,.rooted 8),(9,.rooted 9),(12,.hall 9 8 11 7),(20,.hall 9 8 11 8),(134,.flex 258 512),(63,.flex 514 16640),(6,.flex 530 16640),(62,.link 3 false true),(99,.link 9 true true),(67,.link 3 true true),(190,.link 10 true true),(190,.link 17 true true),(134,.link 9 false true),(107,.link 10 false true),(72,.link 17 false true)]
def lo137 : Cell → ℤ := ![432,80,455,432,584,0,0,0,(-160),(-175),0,(-280),0,0,(-108)]
def cert138 : Certificate := [(10,.bip 25533 8852),(1,.rooted 3),(4,.rooted 8),(5,.rooted 9),(3,.hall 9 8 11 1),(1,.hall 9 8 11 8),(49,.flex 258 8704),(10,.flex 770 256),(12,.flex 2077 8704),(5,.flex 778 8704),(68,.link 3 false true),(17,.link 9 true true),(17,.link 14 true true),(10,.link 3 true true),(61,.link 10 true true),(44,.link 9 false true),(49,.link 10 false true),(46,.link 14 false true)]
def lo138 : Cell → ℤ := ![240,0,147,270,147,0,0,0,(-161),(-4),0,(-100),0,(-63),0]
def cert139 : Certificate := [(35,.bip 29597 8852),(13,.rooted 8),(9,.rooted 9),(19,.hall 8 9 11 1),(12,.hall 9 8 11 7),(135,.flex 770 512),(63,.flex 2077 4352),(13,.flex 530 4352),(147,.link 3 false true),(36,.link 9 true true),(172,.link 3 true true),(48,.link 10 true true),(48,.link 12 true true),(133,.link 9 false true),(108,.link 10 false true),(136,.link 12 false true)]
def lo139 : Cell → ℤ := ![432,0,520,432,455,0,0,0,(-298),(-449),0,(-275),(-175),0,0]
def cert140 : Certificate := [(8,.low),(6,.rooted 8),(4,.rooted 9),(4,.flex 514 256),(15,.flex 534 256),(63,.flex 258 512),(53,.link 3 false true),(20,.link 9 true true),(10,.link 3 true true),(77,.link 10 true true),(61,.link 9 false true),(49,.link 10 false true)]
def lo140 : Cell → ℤ := ![192,0,210,192,210,0,0,0,(-126),(-2),0,(-126),0,0,0]
def cert141 : Certificate := [(26,.bip 26429 9748),(25,.rooted 0),(15,.rooted 8),(10,.rooted 9),(6,.hall 9 8 11 1),(181,.flex 258 1536),(16,.flex 514 256),(21,.flex 266 1536),(129,.link 3 false true),(52,.link 7 true true),(52,.link 9 true true),(36,.link 3 true true),(268,.link 10 true true),(129,.link 7 false true),(155,.link 9 false true),(124,.link 10 false true)]
def lo141 : Cell → ℤ := ![540,250,525,480,700,0,0,0,(-331),20,(-107),(-325),0,0,0]
def cert142 : Certificate := [(1,.rooted 8),(1,.hall 9 8 11 6),(2,.hall 9 8 11 7),(1,.hall 8 11 9 4),(1,.hall 8 11 9 5),(1,.hall 9 11 8 4),(8,.flex 514 16640),(3,.flex 258 512),(1,.flex 786 16640),(4,.flex 532 18432),(5,.flex 2582 18432),(5,.link 3 false false),(9,.link 9 true true),(11,.link 3 true true),(7,.link 10 true true),(5,.link 17 true true),(8,.link 9 false true),(6,.link 10 false true)]
def lo142 : Cell → ℤ := ![0,0,35,0,40,0,0,0,0,(-26),0,(-16),0,0,0]
def cert143 : Certificate := [(380,.rooted 2),(132,.rooted 8),(28,.rooted 9),(1,.rooted 11),(122,.hall 8 9 11 1),(173,.hall 8 11 9 1),(101,.hall 8 11 9 2),(22,.hall 8 11 9 3),(635,.flex 2313 256),(318,.flex 2057 256),(1066,.flex 770 256),(22,.flex 790 256),(1319,.link 3 false true),(496,.link 9 true true),(817,.link 14 true true),(1331,.link 3 true true),(390,.link 10 true true),(1383,.link 9 false true),(855,.link 10 false true),(745,.link 14 false true)]
def lo143 : Cell → ℤ := ![1764,3483,4620,5760,4620,0,0,0,(-19),(-2671),0,(-4435),0,(-698),0]
def cert144 : Certificate := [(14,.rooted 8),(1,.rooted 9),(4,.hall 8 9 11 1),(4,.hall 8 9 11 2),(2,.hall 8 11 9 4),(3,.hall 8 11 9 5),(2,.hall 11 9 8 2),(7,.hall 11 9 8 3),(2,.hall 11 9 8 4),(18,.flex 514 4352),(105,.flex 258 512),(13,.flex 2069 512),(17,.flex 266 512),(88,.flex 534 6144),(19,.flex 2580 6144),(3,.flex 790 4352),(21,.link 3 false true),(22,.link 9 true true),(76,.link 3 true true),(150,.link 10 true true),(177,.link 12 true true),(165,.link 9 false true),(72,.link 10 false true),(20,.link 12 false true)]
def lo144 : Cell → ℤ := ![63,0,560,63,490,0,0,0,(-66),(-167),0,(-394),(-84),0,0]
def cert145 : Certificate := [(210,.rooted 2),(685,.rooted 8),(34,.rooted 9),(128,.hall 9 8 11 7),(283,.hall 9 8 11 8),(27,.hall 11 8 9 4),(171,.hall 8 11 9 1),(171,.hall 8 11 9 2),(75,.hall 8 11 9 3),(2973,.flex 770 256),(792,.flex 514 256),(1095,.flex 258 512),(3355,.flex 534 256),(1591,.link 9 true true),(6846,.link 3 true true),(2738,.link 10 true true),(6428,.link 9 false true),(2230,.link 10 false true)]
def lo145 : Cell → ℤ := ![2142,2100,23975,4032,23975,0,0,0,270,(-10954),0,(-13706),0,0,0]
def cert146 : Certificate := [(380,.rooted 4),(132,.rooted 8),(28,.rooted 9),(1,.rooted 11),(31,.hall 8 9 11 2),(1,.hall 8 9 11 3),(90,.hall 9 8 11 7),(173,.hall 8 11 9 1),(81,.hall 8 11 9 2),(42,.hall 8 11 9 3),(953,.flex 1558 256),(1066,.flex 770 256),(22,.flex 534 256),(889,.link 3 false true),(521,.link 7 true true),(836,.link 9 true true),(1421,.link 3 true true),(390,.link 10 true true),(745,.link 7 false true),(1383,.link 9 false true),(855,.link 10 false true)]
def lo146 : Cell → ℤ := ![5760,63,4620,5184,4620,0,0,0,(-699),(-2671),(-698),(-4435),0,0,0]
def cert147 : Certificate := [(1,.rooted 8),(7,.hall 8 9 11 5),(4,.hall 8 9 11 6),(4,.hall 9 8 11 3),(2,.hall 9 8 11 4),(1,.hall 9 8 11 5),(1,.hall 11 8 9 6),(1,.hall 8 11 9 2),(2,.hall 8 11 9 6),(2,.hall 8 11 9 7),(1,.hall 8 11 9 8),(3,.hall 11 9 8 4),(2,.hall 11 9 8 5),(1,.hall 9 11 8 3),(11,.flex 778 512),(14,.flex 2581 512),(30,.flex 2313 16640),(12,.flex 2582 18432),(1,.link 3 false true),(24,.link 9 true true),(15,.link 3 true true),(14,.link 10 true true),(1,.link 17 true false),(11,.link 9 false true),(17,.link 10 false true),(34,.link 17 false true)]
def lo147 : Cell → ℤ := ![0,0,35,0,40,0,0,0,(-98),(-48),0,(-58),0,0,(-2)]
def cert148 : Certificate := [(44,.rooted 4),(11,.rooted 8),(6,.rooted 11),(12,.hall 8 11 9 1),(6,.hall 8 11 9 2),(2,.flex 2061 256),(162,.flex 2313 256),(56,.flex 514 256),(18,.link 3 false true),(220,.link 9 true true),(128,.link 14 true true),(118,.link 3 true true),(83,.link 10 true true),(132,.link 9 false true),(50,.link 10 false true),(64,.link 14 false true)]
def lo148 : Cell → ℤ := ![440,288,385,484,385,0,0,0,(-102),(-210),0,(-422),0,(-62),0]
def cert149 : Certificate := [(15,.rooted 8),(1,.rooted 11),(14,.hall 8 9 11 1),(6,.hall 8 9 11 2),(2,.hall 9 8 11 4),(1,.hall 11 8 9 3),(39,.flex 2580 6144),(104,.flex 770 4352),(117,.flex 2582 6144),(27,.link 3 false true),(19,.link 9 true true),(159,.link 3 true true),(61,.link 10 true true),(82,.link 12 true true),(63,.link 9 false true),(177,.link 10 false true)]
def lo149 : Cell → ℤ := ![0,48,600,0,525,0,0,0,(-77),(-395),0,(-300),0,0,0]
def cert150 : Certificate := [(6,.rooted 8),(1,.hall 9 8 11 2),(1,.hall 9 8 11 3),(3,.hall 11 8 9 8),(1,.flex 266 512),(5,.flex 532 2048),(36,.flex 265 2048),(5,.flex 534 256),(6,.flex 779 512),(35,.flex 770 512),(2,.link 9 true true),(70,.link 3 true true),(13,.link 10 true true),(37,.link 9 false true),(53,.link 10 false true)]
def lo150 : Cell → ℤ := ![0,0,210,0,210,0,0,0,(-24),(-93),0,(-110),0,0,0]
def cert151 : Certificate := [(15,.rooted 8),(8,.rooted 11),(4,.flex 1558 256),(65,.flex 1810 256),(169,.flex 265 3072),(40,.flex 1556 3072),(39,.link 3 false true),(39,.link 7 true true),(117,.link 9 true true),(146,.link 3 true true),(101,.link 10 true true),(146,.link 7 false true),(47,.link 9 false true),(187,.link 10 false true)]
def lo151 : Cell → ℤ := ![0,384,525,0,525,0,0,0,(-304),(-225),(-284),(-191),0,0,0]
def cert152 : Certificate := [(4,.rooted 8),(3,.rooted 11),(3,.flex 530 256),(20,.flex 514 256),(37,.flex 790 256),(17,.flex 534 256),(17,.flex 267 2048),(28,.link 3 false true),(28,.link 9 true true),(46,.link 3 true true),(37,.link 10 true true),(49,.link 9 false true),(18,.link 10 false true)]
def lo152 : Cell → ℤ := ![0,144,140,0,140,0,0,0,10,(-90),0,(-126),0,0,0]
def cert153 : Certificate := [(2,.rooted 8),(5,.rooted 11),(3,.hall 8 9 11 2),(3,.hall 8 9 11 3),(8,.hall 8 9 11 4),(1,.hall 9 8 11 1),(4,.hall 9 8 11 5),(22,.hall 11 9 8 3),(12,.hall 11 9 8 4),(6,.hall 9 11 8 1),(4,.hall 9 11 8 4),(35,.flex 258 512),(24,.flex 266 512),(61,.flex 530 256),(2,.flex 514 256),(110,.flex 267 2048),(16,.link 3 false true),(97,.link 9 true true),(18,.link 3 true true),(95,.link 10 true true),(108,.link 10 false true)]
def lo153 : Cell → ℤ := ![0,175,70,0,70,0,0,0,(-210),(-120),0,(-324),0,0,0]
def cert154 : Certificate := [(200,.rooted 0),(13,.rooted 8),(36,.rooted 9),(7,.rooted 11),(23,.hall 8 9 11 6),(3,.hall 9 8 11 2),(3,.hall 9 8 11 3),(3,.hall 11 9 8 4),(24,.hall 11 9 8 6),(12,.hall 9 11 8 2),(2,.hall 9 11 8 4),(359,.flex 770 512),(308,.flex 2580 512),(7,.flex 267 512),(461,.link 3 false true),(224,.link 9 true true),(432,.link 3 true true),(376,.link 10 true true),(275,.link 17 true true),(310,.link 9 false true),(473,.link 10 false true),(266,.link 17 false true)]
def lo154 : Cell → ℤ := ![1728,1936,624,1728,2780,0,0,0,(-1080),(-363),0,(-1410),0,0,(-366)]
def cert155 : Certificate := [(185,.rooted 4),(32,.rooted 8),(7,.rooted 9),(5,.rooted 11),(47,.hall 8 9 11 1),(18,.hall 8 9 11 2),(2,.hall 8 9 11 4),(7,.hall 9 8 11 4),(49,.hall 8 11 9 1),(24,.hall 8 11 9 2),(9,.hall 8 11 9 3),(6,.hall 8 11 9 4),(4,.hall 8 11 9 5),(264,.flex 8726 16640),(83,.flex 514 16640),(243,.flex 770 16640),(16,.flex 8978 16640),(321,.link 3 false true),(452,.link 9 true true),(309,.link 14 true true),(385,.link 3 true true),(198,.link 10 true true),(194,.link 17 true true),(341,.link 9 false true),(249,.link 10 false true),(237,.link 14 false true),(254,.link 17 false true)]
def lo155 : Cell → ℤ := ![1816,240,1536,2043,1728,0,0,0,7,(-1178),0,(-1255),0,(-327),49]
def cert156 : Certificate := [(37,.rooted 3),(1,.rooted 8),(9,.rooted 9),(13,.hall 8 9 11 2),(7,.hall 8 9 11 3),(11,.hall 8 9 11 4),(4,.hall 8 9 11 5),(7,.hall 9 8 11 1),(5,.hall 9 8 11 6),(9,.hall 11 9 8 6),(4,.hall 9 11 8 2),(67,.flex 258 512),(92,.flex 2068 512),(35,.flex 530 20736),(122,.link 3 false true),(85,.link 9 true true),(67,.link 3 true true),(55,.link 10 true true),(181,.link 12 true true),(181,.link 17 true true),(47,.link 9 false true),(109,.link 10 false true),(75,.link 12 false true),(75,.link 17 false true)]
def lo156 : Cell → ℤ := ![432,0,387,432,387,0,0,0,(-373),214,0,(-300),(-120),0,(-120)]
def cert157 : Certificate := [(185,.rooted 3),(7,.rooted 8),(32,.rooted 9),(5,.rooted 11),(7,.hall 8 9 11 4),(47,.hall 9 8 11 1),(18,.hall 9 8 11 2),(2,.hall 9 8 11 4),(9,.hall 11 9 8 4),(49,.hall 11 9 8 6),(24,.hall 9 11 8 2),(6,.hall 9 11 8 4),(4,.hall 9 11 8 5),(264,.flex 4363 8704),(325,.flex 770 8704),(16,.flex 4362 8704),(385,.link 3 false true),(198,.link 9 true true),(194,.link 14 true true),(388,.link 3 true true),(327,.link 10 true true),(210,.link 12 true true),(249,.link 9 false true),(399,.link 10 false true),(237,.link 12 false true),(254,.link 14 false true)]
def lo157 : Cell → ℤ := ![1536,240,2043,1728,1816,0,0,0,(-1178),(-159),0,(-1255),(-327),49,0]
def cert158 : Certificate := [(200,.rooted 3),(13,.rooted 8),(36,.rooted 9),(7,.rooted 11),(23,.hall 8 9 11 6),(3,.hall 9 8 11 2),(3,.hall 9 8 11 3),(3,.hall 11 9 8 4),(24,.hall 11 9 8 6),(12,.hall 9 11 8 2),(2,.hall 9 11 8 4),(359,.flex 770 512),(308,.flex 2580 512),(7,.flex 267 512),(461,.link 3 false true),(224,.link 9 true true),(432,.link 3 true true),(376,.link 10 true true),(275,.link 12 true true),(310,.link 9 false true),(473,.link 10 false true),(266,.link 12 false true)]
def lo158 : Cell → ℤ := ![1728,336,2780,1728,2224,0,0,0,(-1080),(-363),0,(-1410),(-366),0,0]
def cert159 : Certificate := [(5,.rooted 8),(5,.rooted 9),(12,.hall 8 9 11 3),(31,.hall 9 8 11 1),(8,.hall 9 8 11 2),(12,.hall 9 8 11 6),(95,.hall 11 8 9 3),(3,.hall 11 8 9 5),(33,.hall 8 11 9 3),(24,.hall 8 11 9 5),(19,.hall 8 11 9 6),(14,.hall 11 9 8 1),(16,.hall 11 9 8 5),(17,.hall 11 9 8 6),(16,.hall 9 11 8 3),(23,.hall 9 11 8 4),(31,.hall 9 11 8 5),(45,.flex 2068 512),(188,.flex 258 512),(179,.flex 514 16640),(223,.flex 532 18432),(66,.link 3 false true),(157,.link 9 true true),(42,.link 3 true true),(196,.link 10 true true),(249,.link 17 true true),(308,.link 9 false true),(54,.link 10 false true),(47,.link 17 false true)]
def lo159 : Cell → ℤ := ![240,0,240,240,270,0,0,0,(-522),(-87),0,(-590),0,0,(-88)]
def cert160 : Certificate := [(5,.rooted 8),(5,.rooted 9),(12,.hall 8 9 11 3),(31,.hall 9 8 11 1),(8,.hall 9 8 11 2),(12,.hall 9 8 11 6),(95,.hall 11 8 9 3),(3,.hall 11 8 9 5),(33,.hall 8 11 9 3),(24,.hall 8 11 9 5),(19,.hall 8 11 9 6),(14,.hall 11 9 8 1),(16,.hall 11 9 8 5),(17,.hall 11 9 8 6),(16,.hall 9 11 8 3),(23,.hall 9 11 8 4),(31,.hall 9 11 8 5),(45,.flex 2068 512),(188,.flex 258 512),(179,.flex 514 4352),(223,.flex 532 6144),(66,.link 3 false true),(157,.link 9 true true),(42,.link 3 true true),(196,.link 10 true true),(249,.link 12 true true),(308,.link 9 false true),(54,.link 10 false true),(47,.link 12 false true)]
def lo160 : Cell → ℤ := ![240,0,270,240,240,0,0,0,(-522),(-87),0,(-590),(-88),0,0]
def cert161 : Certificate := [(24,.rooted 8),(24,.rooted 9),(24,.hall 11 8 9 4),(12,.hall 11 8 9 5),(36,.hall 8 11 9 1),(24,.hall 11 9 8 4),(48,.hall 9 11 8 2),(357,.flex 514 256),(24,.flex 258 512),(214,.flex 267 512),(214,.flex 534 256),(24,.link 3 false false),(488,.link 9 true true),(310,.link 3 true true),(167,.link 10 true true),(369,.link 9 false true),(357,.link 10 false true)]
def lo161 : Cell → ℤ := ![1152,0,1152,1152,1152,0,0,0,(-44),(-712),0,(-1422),0,0,0]
def cert162 : Certificate := [(209,.bip 30493 9748),(38,.rooted 8),(14,.rooted 9),(52,.hall 8 9 11 1),(20,.hall 8 9 11 2),(6,.hall 8 9 11 4),(11,.hall 8 9 11 5),(20,.hall 8 9 11 6),(12,.hall 9 8 11 4),(30,.hall 11 8 9 5),(25,.hall 8 11 9 1),(4,.hall 8 11 9 3),(1,.hall 8 11 9 4),(5,.hall 11 9 8 3),(2,.hall 9 11 8 3),(240,.flex 514 4352),(206,.flex 258 1536),(105,.flex 1814 4352),(151,.link 3 false true),(384,.link 7 true true),(265,.link 9 true true),(264,.link 3 true true),(388,.link 10 true true),(354,.link 12 true true),(271,.link 7 false true),(494,.link 9 false true),(337,.link 10 false true),(162,.link 12 false true)]
def lo162 : Cell → ℤ := ![756,0,2052,672,1824,0,0,0,6,(-938),(-357),(-1548),(-390),0,0]
def cert163 : Certificate := [(1,.hall 8 9 11 5),(1,.hall 8 9 11 6),(1,.hall 9 8 11 3),(7,.hall 9 8 11 4),(10,.hall 9 8 11 5),(5,.hall 9 8 11 6),(7,.hall 11 8 9 2),(11,.hall 11 8 9 3),(8,.hall 11 8 9 6),(4,.hall 11 8 9 7),(9,.hall 8 11 9 3),(14,.hall 8 11 9 4),(16,.hall 11 9 8 3),(8,.hall 11 9 8 4),(3,.hall 11 9 8 5),(3,.hall 9 11 8 1),(10,.hall 9 11 8 5),(2,.hall 9 11 8 6),(6,.flex 770 16640),(30,.flex 514 16640),(27,.flex 530 16640),(25,.flex 258 512),(55,.flex 532 18432),(27,.flex 2582 18432),(10,.flex 2068 512),(51,.link 9 true true),(18,.link 3 true true),(14,.link 10 true true),(35,.link 17 true true),(63,.link 9 false true),(41,.link 10 false true),(2,.link 17 false true)]
def lo163 : Cell → ℤ := ![0,0,0,0,0,0,0,0,(-133),(-74),0,(-242),0,0,(-14)]
def cert164 : Certificate := [(1,.rooted 8),(2,.hall 8 9 11 1),(5,.hall 8 9 11 2),(8,.hall 8 9 11 5),(8,.hall 8 9 11 6),(14,.hall 9 8 11 3),(10,.hall 9 8 11 4),(8,.hall 11 8 9 3),(4,.hall 11 8 9 7),(4,.hall 8 11 9 2),(7,.hall 11 9 8 6),(13,.hall 9 11 8 2),(10,.hall 9 11 8 3),(6,.hall 9 11 8 4),(6,.hall 9 11 8 5),(17,.flex 770 256),(34,.flex 2057 256),(5,.flex 786 256),(61,.flex 265 10240),(34,.flex 779 8704),(41,.flex 778 8704),(39,.link 3 false true),(4,.link 9 true false),(29,.link 14 true true),(100,.link 3 true true),(15,.link 10 true true),(12,.link 9 false true),(54,.link 10 false true),(13,.link 14 false true)]
def lo164 : Cell → ℤ := ![0,0,48,0,48,0,0,0,(-79),(-184),0,(-211),0,(-36),0]
def cert165 : Certificate := [(1,.rooted 8),(17,.hall 8 9 11 2),(12,.hall 8 9 11 3),(10,.hall 8 9 11 4),(5,.hall 9 8 11 6),(9,.hall 11 8 9 2),(10,.hall 11 8 9 5),(3,.hall 8 11 9 1),(6,.hall 8 11 9 2),(10,.hall 8 11 9 4),(12,.hall 8 11 9 5),(1,.hall 8 11 9 7),(1,.hall 9 11 8 3),(9,.hall 9 11 8 4),(13,.hall 9 11 8 5),(5,.hall 9 11 8 6),(41,.flex 514 4352),(44,.flex 786 4352),(50,.flex 532 6144),(18,.flex 534 6144),(23,.flex 2068 512),(57,.link 3 false true),(51,.link 9 true true),(15,.link 3 true true),(12,.link 10 true true),(28,.link 12 true true),(63,.link 9 false true),(7,.link 10 false false)]
def lo165 : Cell → ℤ := ![0,0,54,0,48,0,0,0,(-156),(-100),0,(-147),0,0,0]
def cert166 : Certificate := [(17,.hall 8 9 11 6),(22,.hall 9 8 11 1),(2,.hall 9 8 11 3),(2,.hall 9 8 11 5),(18,.hall 11 8 9 2),(21,.hall 11 8 9 6),(21,.hall 8 11 9 1),(36,.hall 8 11 9 3),(91,.hall 8 11 9 4),(33,.hall 8 11 9 5),(8,.hall 8 11 9 7),(14,.hall 11 9 8 1),(30,.hall 11 9 8 3),(26,.hall 11 9 8 4),(34,.hall 11 9 8 5),(23,.hall 11 9 8 6),(23,.hall 9 11 8 5),(56,.flex 779 512),(21,.flex 778 512),(170,.flex 514 256),(230,.flex 532 2048),(102,.flex 258 512),(4,.link 3 false false),(217,.link 9 true true),(81,.link 3 true true),(8,.link 10 true true),(184,.link 9 false true),(94,.link 10 false true)]
def lo166 : Cell → ℤ := ![0,0,0,0,0,0,0,0,(-266),(-27),0,(-869),0,0,0]
def cert167 : Certificate := [(1,.rooted 8),(2,.hall 8 9 11 1),(14,.hall 8 9 11 4),(8,.hall 8 9 11 5),(8,.hall 9 8 11 1),(10,.hall 9 8 11 4),(5,.hall 9 8 11 5),(8,.hall 11 8 9 3),(4,.hall 11 8 9 6),(4,.hall 8 11 9 1),(6,.hall 11 9 8 2),(10,.hall 11 9 8 4),(7,.hall 9 11 8 1),(13,.hall 9 11 8 2),(6,.hall 9 11 8 4),(17,.flex 514 256),(34,.flex 1814 256),(5,.flex 786 256),(61,.flex 265 3072),(34,.flex 267 1536),(41,.flex 266 1536),(24,.link 3 false true),(45,.link 7 true true),(12,.link 9 true true),(23,.link 3 true true),(81,.link 10 true true),(13,.link 7 false true),(12,.link 9 false true),(64,.link 10 false true)]
def lo167 : Cell → ℤ := ![0,0,48,0,48,0,0,0,(-49),(-246),(-36),(-216),0,0,0]
def cert168 : Certificate := [(635,.rooted 4),(80,.rooted 8),(52,.rooted 11),(61,.hall 8 9 11 2),(68,.hall 8 9 11 3),(11,.hall 8 9 11 4),(11,.hall 11 8 9 5),(16,.hall 11 8 9 6),(40,.hall 11 8 9 7),(67,.hall 11 8 9 8),(7,.hall 11 9 8 3),(21,.hall 9 11 8 5),(53,.flex 530 16640),(587,.flex 514 16640),(1292,.flex 534 16640),(395,.link 3 false true),(2002,.link 9 true true),(978,.link 3 true true),(888,.link 10 true true),(479,.link 17 true true),(1304,.link 9 false true),(486,.link 10 false true),(635,.link 17 false true)]
def lo168 : Cell → ℤ := ![6350,1820,3840,6350,4320,0,0,0,572,(-2874),0,(-4468),0,0,635]
def cert169 : Certificate := [(1,.rooted 11),(1,.hall 8 9 11 3),(13,.hall 9 8 11 1),(8,.hall 9 8 11 2),(1,.hall 8 11 9 3),(4,.hall 8 11 9 4),(8,.hall 8 11 9 5),(15,.hall 8 11 9 6),(11,.hall 8 11 9 8),(4,.hall 11 9 8 1),(9,.hall 11 9 8 2),(9,.hall 11 9 8 3),(13,.hall 11 9 8 4),(7,.hall 9 11 8 1),(9,.hall 9 11 8 2),(20,.flex 778 8704),(116,.flex 2315 10240),(51,.flex 258 8704),(6,.link 3 false true),(51,.link 9 true true),(5,.link 14 true true),(20,.link 3 true true),(48,.link 10 true true),(70,.link 9 false true),(9,.link 10 false true)]
def lo169 : Cell → ℤ := ![0,35,0,0,0,0,0,0,(-221),(-34),0,(-238),0,0,0]
def cert170 : Certificate := [(1,.rooted 8),(3,.rooted 11),(7,.hall 8 9 11 4),(6,.hall 9 8 11 1),(3,.hall 9 8 11 3),(2,.hall 9 8 11 4),(1,.hall 11 8 9 3),(1,.hall 8 11 9 7),(12,.hall 11 9 8 6),(21,.hall 9 11 8 2),(10,.hall 9 11 8 3),(11,.hall 9 11 8 4),(3,.hall 9 11 8 5),(37,.flex 2582 6144),(97,.flex 790 4352),(8,.flex 530 4352),(21,.flex 266 512),(35,.flex 2581 512),(21,.flex 770 512),(101,.link 3 false true),(33,.link 9 true false),(35,.link 3 true true),(93,.link 10 true true),(31,.link 12 true true),(59,.link 9 false true),(19,.link 10 false true)]
def lo170 : Cell → ℤ := ![0,105,54,0,48,0,0,0,36,(-170),0,(-323),0,0,0]
def cert171 : Certificate := [(2,.rooted 8),(3,.hall 8 9 11 1),(3,.hall 8 9 11 2),(9,.hall 8 9 11 3),(11,.hall 8 9 11 4),(16,.hall 8 9 11 5),(10,.hall 8 9 11 6),(8,.hall 11 8 9 3),(2,.hall 8 11 9 1),(3,.hall 8 11 9 2),(2,.hall 8 11 9 3),(23,.hall 8 11 9 7),(8,.hall 11 9 8 5),(4,.hall 9 11 8 1),(8,.hall 9 11 8 3),(3,.hall 9 11 8 4),(1,.hall 9 11 8 5),(25,.flex 266 512),(68,.flex 265 2048),(35,.flex 534 256),(29,.flex 770 512),(26,.flex 779 512),(29,.link 3 false true),(54,.link 9 true true),(36,.link 3 true true),(33,.link 10 true true),(9,.link 9 false false),(69,.link 10 false true)]
def lo171 : Cell → ℤ := ![0,0,96,0,96,0,0,0,(-238),(-118),0,(-120),0,0,0]
def cert172 : Certificate := [(14,.bip 26429 9748),(5,.rooted 8),(3,.rooted 11),(1,.hall 8 11 9 6),(2,.flex 1810 256),(54,.flex 1558 3072),(21,.flex 514 256),(7,.link 3 false false),(35,.link 7 true true),(63,.link 9 true true),(54,.link 3 true true),(40,.link 10 true true),(32,.link 7 false true),(70,.link 9 false true),(18,.link 10 false true)]
def lo172 : Cell → ℤ := ![0,105,240,0,240,0,0,0,(-63),(-96),(-36),(-174),0,0,0]
def cert173 : Certificate := [(2,.rooted 8),(5,.rooted 11),(3,.hall 8 9 11 3),(7,.hall 9 8 11 2),(16,.hall 11 9 8 4),(11,.hall 11 9 8 5),(8,.hall 11 9 8 6),(14,.hall 9 11 8 4),(34,.flex 267 2048),(27,.flex 778 512),(17,.flex 530 256),(34,.flex 770 512),(4,.flex 514 256),(118,.flex 534 2048),(8,.link 3 false true),(96,.link 9 true true),(88,.link 3 true true),(39,.link 10 true true),(78,.link 9 false true),(31,.link 10 false true)]
def lo173 : Cell → ℤ := ![0,175,96,0,96,0,0,0,(-198),(-195),0,(-310),0,0,0]
def cert174 : Certificate := [(2,.rooted 11),(7,.hall 8 9 11 1),(2,.hall 8 9 11 5),(1,.hall 9 8 11 2),(8,.hall 9 8 11 3),(20,.hall 9 8 11 4),(17,.hall 11 8 9 5),(7,.hall 11 8 9 7),(10,.hall 8 11 9 2),(10,.hall 8 11 9 4),(4,.hall 8 11 9 5),(8,.hall 9 11 8 5),(12,.hall 9 11 8 6),(4,.hall 9 11 8 7),(62,.flex 532 18432),(53,.flex 2068 512),(74,.flex 786 16640),(69,.link 3 false true),(18,.link 9 true true),(66,.link 3 true true),(1,.link 10 true true),(61,.link 17 true true),(51,.link 9 false true),(8,.link 10 false true)]
def lo174 : Cell → ℤ := ![0,70,0,0,0,0,0,0,(-168),(-56),0,(-224),0,0,0]
def cert175 : Certificate := [(1,.rooted 11),(3,.hall 8 9 11 1),(2,.hall 8 9 11 2),(1,.hall 8 9 11 5),(9,.hall 11 8 9 4),(2,.hall 8 11 9 1),(3,.hall 8 11 9 2),(4,.hall 8 11 9 3),(4,.hall 8 11 9 5),(1,.hall 11 9 8 7),(1,.hall 9 11 8 4),(1,.hall 9 11 8 5),(2,.hall 9 11 8 6),(9,.flex 2580 6144),(27,.flex 532 6144),(5,.flex 2068 512),(23,.flex 514 4352),(4,.link 3 false true),(36,.link 9 true true),(6,.link 3 true true),(14,.link 10 true true),(9,.link 12 true true),(20,.link 9 false true)]
def lo175 : Cell → ℤ := ![0,35,0,0,0,0,0,0,(-38),(-44),0,(-67),0,0,0]
def cert176 : Certificate := [(8,.rooted 8),(11,.rooted 9),(48,.hall 8 9 11 1),(79,.hall 8 9 11 2),(107,.hall 8 9 11 3),(106,.hall 8 9 11 4),(81,.hall 8 9 11 5),(41,.hall 8 9 11 6),(162,.hall 11 8 9 6),(40,.hall 8 11 9 1),(62,.hall 8 11 9 3),(37,.hall 8 11 9 4),(38,.hall 11 9 8 4),(114,.hall 9 11 8 1),(98,.hall 9 11 8 2),(64,.hall 9 11 8 3),(2,.hall 9 11 8 5),(600,.flex 779 512),(593,.flex 534 256),(113,.flex 514 256),(116,.flex 258 512),(238,.flex 530 256),(242,.flex 778 512),(316,.link 3 false true),(764,.link 9 true true),(660,.link 3 true true),(57,.link 10 true true),(312,.link 9 false true),(192,.link 10 false true)]
def lo176 : Cell → ℤ := ![693,0,504,693,504,0,0,0,(-1746),(-534),0,(-2709),0,0,0]
def cert177 : Certificate := [(1,.rooted 11),(1,.hall 8 9 11 2),(2,.hall 8 9 11 3),(2,.hall 9 8 11 1),(2,.hall 9 8 11 2),(1,.hall 8 11 9 5),(2,.hall 8 11 9 6),(1,.hall 8 11 9 8),(3,.hall 11 9 8 3),(2,.hall 11 9 8 7),(4,.hall 9 11 8 2),(4,.hall 9 11 8 3),(5,.hall 9 11 8 4),(31,.flex 265 2048),(3,.flex 534 256),(5,.flex 770 256),(6,.flex 778 512),(12,.flex 258 512),(5,.flex 267 512),(9,.flex 532 2048),(6,.link 3 false true),(22,.link 9 true true),(10,.link 3 true true),(33,.link 10 true true),(4,.link 9 false false),(21,.link 10 false true)]
def lo177 : Cell → ℤ := ![0,35,0,0,0,0,0,0,(-69),(-64),0,(-52),0,0,0]
def cert178 : Certificate := [(50,.bip 25533 8852),(10,.rooted 3),(8,.rooted 11),(8,.flex 258 512),(8,.flex 514 256),(6,.flex 530 256),(8,.flex 779 512),(17,.link 3 false true),(108,.link 9 true true),(35,.link 3 true true),(102,.link 10 true true)]
def lo178 : Cell → ℤ := ![0,192,90,0,90,0,0,0,(-169),(-110),0,0,0,0,0]
def cert179 : Certificate := [(578,.bip 25533 8852),(1,.rooted 8),(5,.rooted 9),(88,.rooted 11),(6,.hall 8 9 11 1),(1,.hall 11 9 8 7),(2,.hall 11 9 8 8),(97,.flex 258 512),(84,.flex 514 256),(43,.flex 530 256),(97,.flex 267 512),(227,.link 3 false true),(1054,.link 9 true true),(173,.link 3 true true),(1079,.link 10 true true),(50,.link 9 false true),(92,.link 10 false true)]
def lo179 : Cell → ℤ := ![400,2112,80,400,80,0,0,0,(-1428),(-1455),0,(-392),0,0,0]
def cert180 : Certificate := [(22,.rooted 0),(6,.rooted 8),(2,.rooted 9),(1,.hall 8 9 11 8),(7,.flex 779 640),(61,.flex 258 640),(47,.link 2 false true),(13,.link 2 true true),(32,.link 3 false true),(10,.link 9 true true),(36,.link 3 true true),(94,.link 10 true true),(50,.link 9 false true),(27,.link 10 false true)]
def lo180 : Cell → ℤ := ![126,242,144,140,276,0,0,(-51),(-103),64,0,(-80),0,0,0]
def cert181 : Certificate := [(61,.bip 20091 1618),(10,.rooted 8),(7,.flex 778 640),(8,.flex 779 640),(14,.flex 660 2176),(92,.link 2 false true),(10,.link 2 true true),(117,.link 3 true true),(19,.link 10 true true),(115,.link 9 false true),(22,.link 10 false true)]
def lo181 : Cell → ℤ := ![0,0,240,0,240,0,0,(-128),(-10),(-152),0,(-193),0,0,0]
def cert182 : Certificate := [(1,.rooted 8),(1,.rooted 9),(19,.flex 778 640),(5,.flex 662 256),(4,.flex 779 640),(8,.link 2 false true),(3,.link 2 true true),(15,.link 3 false true),(5,.link 9 true true),(19,.link 3 true true),(11,.link 9 false true),(11,.link 10 false true)]
def lo182 : Cell → ℤ := ![35,0,35,40,35,0,0,(-9),(-42),(-28),0,(-25),0,0,0]
def cert183 : Certificate := [(17,.low),(5,.rooted 8),(4,.rooted 9),(54,.flex 770 256),(20,.flex 386 640),(70,.link 2 false true),(14,.link 2 true true),(65,.link 3 false true),(14,.link 7 true true),(14,.link 9 true true),(52,.link 3 true true),(37,.link 10 true true),(20,.link 6 false true),(50,.link 7 false true),(50,.link 9 false true),(46,.link 10 false true)]
def lo183 : Cell → ℤ := ![160,0,175,160,175,0,0,(-80),(-167),(-122),(-100),(-110),0,0,0]
def cert184 : Certificate := [(185,.bip 25533 8852),(35,.rooted 8),(37,.rooted 9),(46,.hall 8 9 11 1),(11,.hall 8 9 11 6),(40,.hall 9 8 11 1),(3,.hall 9 8 11 5),(9,.hall 9 8 11 6),(1,.hall 11 8 9 2),(7,.hall 9 11 8 1),(463,.flex 770 16640),(162,.flex 258 640),(284,.link 2 false true),(106,.link 19 true true),(114,.link 2 true true),(532,.link 3 false true),(149,.link 9 true true),(329,.link 3 true true),(310,.link 10 true true),(259,.link 17 true true),(434,.link 9 false true),(435,.link 10 false true),(301,.link 17 false true),(147,.link 19 false true)]
def lo184 : Cell → ℤ := ![1776,0,1225,1998,1400,0,0,(-328),(-1232),(-834),0,(-1121),0,0,(-495)]
def cert185 : Certificate := [(53,.bip 25533 8852),(1,.rooted 3),(10,.rooted 8),(11,.rooted 9),(11,.hall 8 9 11 6),(6,.hall 9 8 11 7),(1,.hall 11 8 9 3),(2,.hall 9 11 8 1),(2,.hall 9 11 8 2),(145,.flex 514 256),(12,.flex 786 256),(46,.flex 258 8832),(77,.link 2 false true),(189,.link 2 true true),(36,.link 3 false true),(189,.link 9 true true),(189,.link 14 true true),(97,.link 3 true true),(89,.link 10 true true),(130,.link 9 false true),(131,.link 10 false true),(77,.link 14 false true)]
def lo185 : Cell → ℤ := ![528,0,357,660,357,0,0,(-76),(-175),(-230),0,(-354),0,(-107),0]
def cert186 : Certificate := [(185,.bip 29597 8852),(35,.rooted 8),(37,.rooted 9),(46,.hall 8 9 11 1),(11,.hall 8 9 11 6),(40,.hall 8 9 11 7),(12,.hall 9 8 11 6),(1,.hall 11 8 9 2),(7,.hall 9 11 8 1),(463,.flex 514 4352),(162,.flex 258 640),(284,.link 2 false true),(106,.link 11 true true),(578,.link 2 true true),(109,.link 3 false true),(613,.link 9 true true),(289,.link 3 true true),(310,.link 10 true true),(259,.link 12 true true),(434,.link 9 false true),(435,.link 10 false true),(117,.link 11 false true),(301,.link 12 false true)]
def lo186 : Cell → ℤ := ![1776,0,1400,1998,1225,0,0,(-328),(-314),(-834),0,(-1121),(-465),0,0]
def cert187 : Certificate := [(15,.rooted 2),(3,.rooted 8),(3,.rooted 9),(2,.hall 9 8 11 7),(6,.hall 9 8 11 8),(53,.flex 514 256),(15,.flex 662 256),(3,.flex 530 256),(21,.link 2 false true),(83,.link 2 true true),(8,.link 3 false true),(83,.link 9 true true),(41,.link 3 true true),(12,.link 10 true true),(36,.link 9 false true),(36,.link 10 false true)]
def lo187 : Cell → ℤ := ![144,165,105,297,105,0,0,(-18),10,(-100),0,(-90),0,0,0]
def cert188 : Certificate := [(2,.rooted 8),(2,.rooted 9),(7,.hall 7 8 10 1),(18,.hall 8 7 10 1),(4,.hall 8 10 7 1),(9,.hall 8 11 9 3),(22,.hall 8 11 9 4),(10,.hall 8 11 9 5),(11,.hall 8 11 9 6),(4,.hall 11 9 8 4),(6,.hall 9 11 8 3),(12,.hall 9 11 8 4),(1,.hall 9 11 8 5),(13,.flex 770 256),(37,.flex 786 256),(17,.flex 258 640),(52,.flex 157 3072),(64,.flex 1684 2176),(8,.flex 779 640),(24,.link 2 false true),(123,.link 6 true true),(96,.link 3 false true),(7,.link 7 true true),(16,.link 9 true true),(38,.link 3 true true),(22,.link 10 true true),(30,.link 6 false false),(69,.link 7 false true),(125,.link 9 false true),(72,.link 10 false true)]
def lo188 : Cell → ℤ := ![108,0,70,108,70,0,0,(-140),(-271),(-67),(-97),(-145),0,0,0]
def cert189 : Certificate := [(150,.rooted 4),(39,.rooted 8),(8,.rooted 9),(6,.rooted 11),(35,.hall 8 9 11 1),(5,.hall 8 9 11 3),(61,.hall 8 10 7 1),(3,.hall 11 8 9 3),(31,.hall 8 11 9 1),(11,.hall 8 11 9 2),(3,.hall 8 11 9 3),(138,.flex 770 256),(169,.flex 514 256),(285,.flex 1686 256),(58,.flex 1558 256),(272,.link 2 false true),(78,.link 6 true true),(383,.link 2 true true),(179,.link 3 false true),(367,.link 7 true true),(502,.link 9 true true),(388,.link 3 true true),(180,.link 10 true true),(257,.link 6 false true),(230,.link 7 false true),(439,.link 9 false true),(249,.link 10 false true)]
def lo189 : Cell → ℤ := ![1980,324,1365,1782,1365,0,0,(-233),(-14),(-793),(-405),(-1250),0,0,0]
def cert190 : Certificate := [(2,.rooted 8),(6,.hall 8 9 11 4),(1,.hall 9 8 11 1),(1,.hall 9 8 11 2),(14,.hall 9 8 11 4),(14,.hall 9 8 11 5),(9,.hall 11 8 9 2),(16,.hall 11 8 9 4),(9,.hall 8 11 9 3),(12,.hall 8 11 9 5),(5,.hall 8 11 9 7),(4,.hall 11 9 8 5),(4,.hall 9 11 8 3),(8,.hall 9 11 8 4),(5,.hall 9 11 8 5),(24,.flex 786 16640),(20,.flex 2445 16640),(36,.flex 514 16640),(27,.flex 2317 16640),(54,.flex 660 2176),(28,.flex 2196 640),(20,.link 2 false true),(8,.link 19 true true),(45,.link 2 true true),(71,.link 9 true true),(60,.link 3 true true),(3,.link 10 true true),(36,.link 17 true true),(75,.link 9 false true),(5,.link 10 false true),(47,.link 17 false true),(54,.link 19 false true)]
def lo190 : Cell → ℤ := ![0,0,70,0,80,0,0,(-32),(-201),(-78),0,(-154),0,0,0]
def cert191 : Certificate := [(712,.bip 25533 8852),(300,.rooted 3),(118,.rooted 8),(59,.rooted 9),(21,.rooted 11),(107,.hall 8 9 11 1),(9,.hall 8 9 11 4),(19,.hall 9 8 11 4),(28,.hall 9 8 11 5),(47,.hall 11 8 9 7),(28,.hall 8 11 9 2),(8,.hall 8 11 9 3),(37,.hall 11 9 8 5),(11,.flex 530 256),(1408,.flex 514 256),(49,.flex 2461 256),(12,.flex 534 256),(27,.flex 658 256),(1126,.link 2 false true),(1781,.link 2 true true),(335,.link 3 false false),(2128,.link 9 true true),(1737,.link 14 true true),(1762,.link 3 true true),(1061,.link 10 true true),(1518,.link 9 false true),(1079,.link 10 false true),(1148,.link 14 false true)]
def lo191 : Cell → ℤ := ![3717,1134,6230,4543,6230,0,0,(-108),(-514),(-3185),0,(-4269),0,(-828),0]
def cert192 : Certificate := [(2,.hall 9 8 11 5),(4,.hall 11 8 9 2),(1,.hall 8 11 9 2),(4,.hall 8 11 9 3),(8,.hall 8 11 9 4),(5,.hall 8 11 9 5),(2,.hall 8 11 9 7),(2,.hall 11 9 8 3),(3,.hall 9 11 8 1),(2,.hall 9 11 8 2),(2,.hall 9 11 8 3),(2,.hall 9 11 8 5),(20,.flex 514 4352),(12,.flex 786 4352),(24,.flex 660 2176),(7,.flex 2196 640),(2,.flex 2069 640),(2,.link 2 false true),(2,.link 11 true true),(20,.link 2 true true),(5,.link 3 false true),(20,.link 9 true true),(15,.link 3 true true),(9,.link 12 true true),(23,.link 9 false true)]
def lo192 : Cell → ℤ := ![0,0,0,0,0,0,0,4,(-35),(-21),0,(-87),0,0,0]
def cert193 : Certificate := [(12,.rooted 8),(2,.rooted 9),(3,.hall 8 9 11 3),(3,.hall 8 9 11 4),(3,.hall 9 8 11 3),(5,.hall 9 8 11 6),(4,.hall 11 8 9 5),(4,.hall 8 11 9 4),(8,.hall 11 9 8 3),(2,.hall 9 11 8 4),(102,.flex 770 256),(77,.flex 918 256),(11,.flex 786 256),(25,.flex 660 2176),(22,.flex 779 640),(17,.flex 778 640),(74,.link 2 false true),(74,.link 2 true true),(115,.link 3 false true),(63,.link 9 true false),(186,.link 3 true true),(21,.link 10 true true),(159,.link 9 false true),(50,.link 10 false true)]
def lo193 : Cell → ℤ := ![126,0,420,140,420,0,0,(-52),43,(-301),0,(-305),0,0,0]
def cert194 : Certificate := [(3,.rooted 8),(1,.hall 8 9 11 3),(2,.hall 8 9 11 4),(2,.hall 8 9 11 5),(3,.hall 8 9 11 6),(1,.hall 9 8 11 5),(1,.hall 9 8 11 6),(1,.hall 11 8 9 2),(2,.hall 8 11 9 1),(1,.hall 8 11 9 2),(2,.hall 8 11 9 5),(1,.hall 8 11 9 7),(1,.hall 11 9 8 2),(2,.hall 9 11 8 2),(4,.hall 9 11 8 3),(24,.flex 1686 256),(15,.flex 265 2176),(23,.flex 258 640),(11,.flex 778 640),(18,.link 2 false true),(6,.link 6 true true),(3,.link 2 true false),(5,.link 3 false true),(11,.link 9 true true),(21,.link 3 true true),(31,.link 10 true true),(6,.link 6 false true),(15,.link 7 false true),(29,.link 9 false true),(21,.link 10 false true)]
def lo194 : Cell → ℤ := ![0,0,105,0,105,0,0,(-12),(-49),(-28),(-12),(-89),0,0,0]
def cert195 : Certificate := [(4,.rooted 8),(3,.rooted 11),(11,.flex 662 256),(42,.flex 918 256),(3,.flex 914 256),(20,.flex 786 256),(17,.flex 267 2176),(27,.link 2 false true),(56,.link 2 true true),(56,.link 3 false true),(46,.link 3 true true),(37,.link 10 true true),(49,.link 9 false true),(18,.link 10 false true)]
def lo195 : Cell → ℤ := ![0,162,140,0,140,0,0,(-22),(-20),(-90),0,(-126),0,0,0]
def cert196 : Certificate := [(56,.bip 25533 8852),(11,.rooted 8),(11,.rooted 9),(3,.hall 8 9 11 6),(12,.hall 8 9 11 7),(3,.hall 9 8 11 6),(11,.hall 9 8 11 7),(1,.hall 11 8 9 5),(143,.flex 770 16640),(35,.flex 386 640),(14,.flex 258 640),(126,.link 2 false true),(31,.link 2 true true),(154,.link 3 false true),(43,.link 9 true true),(111,.link 3 true true),(93,.link 10 true true),(86,.link 17 true true),(134,.link 9 false true),(133,.link 10 false true),(85,.link 17 false true),(33,.link 19 false true)]
def lo196 : Cell → ℤ := ![385,0,528,440,594,0,0,(-110),(-350),(-284),0,(-342),0,0,(-123)]
def cert197 : Certificate := [(53,.bip 25533 8852),(13,.rooted 2),(8,.rooted 8),(12,.rooted 9),(18,.hall 8 9 11 7),(11,.hall 9 8 11 2),(124,.flex 770 256),(61,.flex 898 8832),(127,.link 2 false true),(58,.link 2 true true),(178,.link 3 false true),(58,.link 9 true true),(58,.link 14 true true),(131,.link 3 true true),(31,.link 10 true true),(120,.link 9 false true),(147,.link 10 false true),(67,.link 14 false true)]
def lo197 : Cell → ℤ := ![420,130,384,657,384,0,0,(-78),(-389),(-293),0,(-387),0,(-108),0]
def cert198 : Certificate := [(188,.bip 29597 8852),(50,.rooted 2),(27,.rooted 8),(41,.rooted 9),(8,.hall 8 9 11 2),(3,.hall 8 9 11 5),(44,.hall 9 8 11 1),(8,.hall 9 8 11 2),(29,.hall 9 8 11 7),(121,.flex 514 4352),(481,.flex 898 640),(721,.link 2 false true),(368,.link 11 true true),(301,.link 2 true true),(463,.link 3 false true),(331,.link 9 true true),(437,.link 3 true true),(114,.link 10 true true),(82,.link 12 true true),(397,.link 9 false true),(493,.link 10 false true),(173,.link 11 false true),(337,.link 12 false true)]
def lo198 : Cell → ℤ := ![1435,500,1458,2040,1296,0,0,(-1083),(-981),(-957),0,(-1251),(-319),0,0]
def cert199 : Certificate := [(9,.rooted 3),(3,.rooted 8),(5,.rooted 9),(7,.flex 514 256),(58,.flex 258 640),(17,.flex 267 640),(37,.link 2 false true),(21,.link 2 true true),(57,.link 3 false true),(21,.link 9 true true),(5,.link 3 true false),(80,.link 10 true true),(37,.link 9 false true),(47,.link 10 false true)]
def lo199 : Cell → ℤ := ![175,0,216,200,216,0,0,(-22),(-116),24,0,(-96),0,0,0]
def cert200 : Certificate := [(7,.rooted 9),(22,.hall 8 7 10 1),(10,.hall 8 9 11 6),(10,.hall 8 9 11 7),(1,.hall 9 8 11 7),(12,.hall 11 8 9 2),(5,.hall 11 8 9 3),(4,.hall 8 11 9 5),(12,.hall 11 9 8 2),(5,.hall 11 9 8 4),(5,.hall 9 11 8 4),(6,.hall 9 11 8 6),(27,.flex 514 256),(91,.flex 1794 1536),(49,.flex 1684 2176),(35,.flex 1686 2176),(147,.link 6 true true),(63,.link 2 true true),(93,.link 3 false true),(63,.link 7 true true),(44,.link 9 true true),(35,.link 3 true true),(6,.link 10 true false),(91,.link 7 false true),(103,.link 9 false true),(42,.link 10 false true)]
def lo200 : Cell → ℤ := ![280,0,0,280,0,0,0,(-147),(-259),(-146),(-182),(-154),0,0,0]
def cert201 : Certificate := [(1,.tri 0),(1,.rooted 8),(1,.rooted 9),(2,.hall 8 9 11 5),(2,.hall 8 9 11 6),(1,.hall 10 8 7 1),(1,.hall 11 8 9 2),(4,.hall 11 8 9 3),(4,.hall 11 9 8 2),(6,.hall 11 9 8 3),(2,.hall 9 11 8 2),(3,.hall 9 11 8 3),(1,.hall 9 11 8 6),(18,.flex 770 256),(18,.flex 1282 1536),(20,.flex 1289 3072),(2,.flex 395 2176),(12,.flex 1684 2176),(7,.link 2 false true),(3,.link 2 true true),(22,.link 3 false true),(2,.link 7 true true),(3,.link 9 true true),(6,.link 3 true true),(17,.link 10 true true),(32,.link 6 false false),(45,.link 7 false true),(20,.link 9 false true),(33,.link 10 false true)]
def lo201 : Cell → ℤ := ![45,0,48,40,48,0,0,0,(-69),(-34),(-8),(-62),0,0,0]
def cert202 : Certificate := [(8,.rooted 8),(36,.hall 8 9 11 3),(28,.hall 8 9 11 4),(20,.hall 8 9 11 5),(20,.hall 8 9 11 6),(56,.hall 9 8 11 5),(28,.hall 9 8 11 6),(13,.hall 11 8 9 3),(35,.hall 8 11 9 1),(23,.hall 8 11 9 2),(21,.hall 8 11 9 3),(5,.hall 8 11 9 5),(5,.hall 8 11 9 6),(15,.hall 11 9 8 5),(30,.hall 11 9 8 6),(3,.hall 9 11 8 6),(239,.flex 918 16640),(98,.flex 2708 640),(148,.flex 2068 640),(170,.flex 2205 16640),(263,.link 2 false true),(197,.link 19 true true),(174,.link 2 true true),(358,.link 3 false true),(46,.link 9 true false),(248,.link 3 true true),(23,.link 10 true true),(197,.link 17 true true),(96,.link 9 false true),(124,.link 10 false true),(170,.link 17 false true)]
def lo202 : Cell → ℤ := ![0,0,384,0,432,0,0,(-11),(-271),(-545),0,(-777),0,0,(-340)]
def cert203 : Certificate := [(5,.rooted 8),(2,.rooted 9),(13,.hall 8 9 11 3),(16,.hall 8 9 11 4),(18,.hall 8 9 11 5),(10,.hall 8 9 11 6),(13,.hall 9 8 11 5),(3,.hall 9 8 11 6),(3,.hall 8 11 9 1),(3,.hall 8 11 9 2),(1,.hall 9 11 8 3),(15,.flex 786 256),(7,.flex 2189 256),(18,.flex 770 256),(2,.flex 2461 256),(80,.flex 2057 256),(33,.flex 394 8832),(59,.flex 2196 8832),(87,.link 2 false true),(67,.link 2 true true),(132,.link 3 false true),(24,.link 9 true false),(76,.link 14 true true),(86,.link 3 true true),(30,.link 10 true true),(66,.link 9 false true),(43,.link 10 false true),(109,.link 14 false true)]
def lo203 : Cell → ℤ := ![96,0,240,120,240,0,0,(-30),(-61),(-148),0,(-222),0,(-41),0]
def cert204 : Certificate := [(8,.rooted 8),(28,.hall 8 9 11 1),(36,.hall 8 9 11 3),(28,.hall 8 9 11 4),(20,.hall 8 9 11 5),(20,.hall 8 9 11 6),(56,.hall 9 8 11 5),(35,.hall 11 8 9 6),(23,.hall 8 11 9 2),(21,.hall 8 11 9 3),(13,.hall 8 11 9 4),(5,.hall 8 11 9 5),(5,.hall 8 11 9 6),(3,.hall 11 9 8 1),(15,.hall 11 9 8 5),(30,.hall 9 11 8 1),(239,.flex 918 4352),(246,.flex 2708 640),(170,.flex 2461 4352),(115,.link 2 false true),(49,.link 11 true true),(343,.link 2 true true),(216,.link 3 false true),(102,.link 9 true true),(72,.link 3 true true),(198,.link 10 true true),(49,.link 12 true true),(117,.link 9 false true),(97,.link 10 false true),(170,.link 12 false true)]
def lo204 : Cell → ℤ := ![0,0,432,0,384,0,0,(-307),70,(-841),0,(-772),(-340),0,0]
def cert205 : Certificate := [(2,.rooted 8),(3,.hall 8 9 11 1),(2,.hall 8 9 11 5),(2,.hall 9 8 11 5),(4,.hall 9 8 11 6),(4,.hall 11 8 9 2),(4,.hall 11 8 9 3),(8,.hall 8 11 9 2),(5,.hall 8 11 9 3),(4,.hall 8 11 9 6),(13,.hall 11 9 8 2),(7,.hall 11 9 8 5),(3,.hall 11 9 8 6),(7,.hall 9 11 8 3),(21,.hall 9 11 8 4),(7,.hall 9 11 8 6),(53,.flex 770 256),(47,.flex 918 256),(40,.flex 898 640),(61,.flex 267 2176),(60,.link 2 false true),(39,.link 2 true true),(76,.link 3 false true),(32,.link 9 true false),(77,.link 3 true true),(10,.link 10 true true),(44,.link 9 false true),(63,.link 10 false true)]
def lo205 : Cell → ℤ := ![0,0,96,0,96,0,0,(-32),(-54),(-261),0,(-322),0,0,0]
def cert206 : Certificate := [(4,.tri 0),(1,.rooted 8),(1,.rooted 9),(4,.hall 7 8 10 1),(5,.hall 8 9 11 1),(12,.hall 8 9 11 2),(9,.hall 8 9 11 4),(8,.hall 8 9 11 6),(9,.hall 9 8 11 2),(14,.hall 9 8 11 4),(21,.hall 8 10 7 1),(9,.hall 8 11 9 1),(5,.hall 8 11 9 2),(4,.hall 11 9 8 5),(5,.hall 9 11 8 1),(5,.hall 9 11 8 3),(3,.hall 9 11 8 4),(23,.flex 786 256),(3,.flex 530 256),(9,.flex 770 256),(60,.flex 1686 256),(62,.flex 779 640),(24,.flex 778 640),(18,.link 2 false true),(25,.link 6 true true),(4,.link 2 true false),(32,.link 3 false true),(51,.link 9 true true),(100,.link 3 true true),(8,.link 10 true false),(129,.link 6 false true),(14,.link 7 false true),(26,.link 9 false true),(23,.link 10 false true)]
def lo206 : Cell → ℤ := ![54,0,48,54,48,0,0,(-60),(-168),(-137),(-168),(-207),0,0,0]
def cert207 : Certificate := [(3,.tri 0),(1,.rooted 11),(3,.hall 8 9 11 3),(3,.hall 8 9 11 5),(6,.hall 9 8 11 2),(3,.hall 8 10 7 1),(4,.hall 8 11 9 4),(6,.hall 8 11 9 5),(2,.hall 11 9 8 3),(3,.hall 11 9 8 4),(5,.hall 11 9 8 5),(3,.hall 11 9 8 6),(1,.hall 9 11 8 5),(8,.flex 1686 256),(23,.flex 265 2176),(2,.flex 1558 640),(16,.flex 266 640),(2,.flex 394 640),(8,.flex 267 640),(4,.link 6 true true),(2,.link 2 true true),(2,.link 3 false true),(2,.link 7 true true),(20,.link 9 true true),(2,.link 3 true true),(25,.link 10 true true),(17,.link 6 false true),(5,.link 9 false false),(29,.link 10 false true)]
def lo207 : Cell → ℤ := ![0,40,0,0,0,0,0,(-4),(-52),(-48),(-18),(-55),0,0,0]
def cert208 : Certificate := [(1,.rooted 8),(8,.rooted 11),(4,.hall 8 9 11 2),(14,.hall 9 8 11 1),(11,.hall 9 8 11 2),(2,.hall 9 8 11 3),(5,.hall 11 8 9 3),(5,.hall 8 11 9 6),(5,.hall 8 11 9 7),(2,.hall 9 11 8 2),(1,.hall 9 11 8 3),(1,.hall 9 11 8 4),(1,.hall 9 11 8 5),(33,.flex 2710 2176),(89,.flex 918 16640),(8,.flex 2197 640),(70,.flex 2196 640),(40,.flex 898 640),(61,.link 2 false true),(31,.link 19 true false),(115,.link 2 true true),(105,.link 3 false true),(47,.link 9 true true),(149,.link 3 true true),(42,.link 10 true true),(108,.link 17 true true),(38,.link 10 false true)]
def lo208 : Cell → ℤ := ![0,320,48,0,54,0,0,(-81),(-187),(-166),0,(-88),0,0,0]
def cert209 : Certificate := [(1,.rooted 11),(2,.hall 8 9 11 4),(3,.hall 9 8 11 1),(1,.hall 9 8 11 5),(1,.hall 11 8 9 7),(1,.hall 8 11 9 4),(1,.hall 8 11 9 5),(1,.hall 8 11 9 6),(1,.hall 8 11 9 7),(4,.hall 11 9 8 5),(3,.hall 11 9 8 6),(9,.hall 9 11 8 3),(4,.hall 9 11 8 4),(1,.hall 9 11 8 5),(1,.hall 9 11 8 6),(29,.flex 2710 2176),(13,.flex 918 4352),(9,.flex 258 640),(16,.flex 778 640),(2,.link 2 false true),(1,.link 11 true true),(17,.link 2 true true),(17,.link 3 false true),(6,.link 9 true true),(18,.link 3 true true),(21,.link 10 true true),(14,.link 12 true true),(22,.link 10 false true)]
def lo209 : Cell → ℤ := ![0,40,0,0,0,0,0,(-13),(-34),(-54),0,(-75),0,0,0]
def cert210 : Certificate := [(5,.rooted 8),(16,.hall 8 9 11 4),(13,.hall 8 9 11 5),(8,.hall 8 9 11 6),(13,.hall 9 8 11 4),(11,.hall 9 8 11 5),(2,.hall 9 8 11 6),(3,.hall 11 8 9 5),(8,.hall 11 8 9 7),(6,.hall 8 11 9 2),(1,.hall 8 11 9 4),(2,.hall 11 9 8 4),(2,.hall 11 9 8 5),(1,.hall 9 11 8 5),(13,.flex 770 256),(22,.flex 786 256),(90,.flex 662 256),(1,.flex 898 256),(21,.flex 266 640),(12,.flex 267 640),(43,.flex 395 640),(8,.flex 258 640),(96,.link 2 false true),(20,.link 2 true false),(23,.link 3 false true),(49,.link 9 true true),(44,.link 3 true true),(81,.link 10 true true),(72,.link 9 false true),(34,.link 10 false true)]
def lo210 : Cell → ℤ := ![0,0,240,0,240,0,0,(-6),(-198),(-248),0,(-264),0,0,0]
def cert211 : Certificate := [(3,.tri 0),(1,.rooted 11),(3,.hall 8 9 11 3),(5,.hall 8 9 11 4),(3,.hall 9 8 11 1),(5,.hall 10 8 7 1),(3,.hall 11 8 9 2),(1,.hall 8 11 9 1),(3,.hall 8 11 9 5),(3,.hall 8 11 9 7),(2,.hall 9 11 8 1),(4,.hall 9 11 8 2),(2,.hall 9 11 8 3),(2,.hall 9 11 8 4),(18,.flex 265 2176),(17,.flex 1942 256),(9,.flex 779 640),(16,.flex 1802 1536),(19,.link 2 true true),(23,.link 3 false true),(15,.link 7 true true),(6,.link 9 true true),(24,.link 3 true true),(12,.link 10 true true),(12,.link 6 false true),(20,.link 7 false true),(12,.link 10 false true)]
def lo211 : Cell → ℤ := ![0,40,0,0,0,0,0,0,(-40),(-37),(-42),(-48),0,0,0]
def cert212 : Certificate := [(25,.rooted 8),(37,.rooted 11),(7,.hall 11 8 9 4),(9,.hall 8 11 9 4),(172,.flex 530 256),(220,.flex 267 2176),(178,.flex 534 2176),(353,.flex 265 2176),(371,.link 2 false true),(311,.link 2 true true),(12,.link 3 false true),(682,.link 9 true true),(320,.link 3 true true),(406,.link 10 true true),(499,.link 10 false true)]
def lo212 : Cell → ℤ := ![0,1480,1200,0,1200,0,0,(-204),(-1290),(-736),0,(-761),0,0,0]
def cert213 : Certificate := [(55,.bip 14814 10388),(2,.rooted 8),(8,.rooted 9),(1,.hall 9 8 11 6),(1,.hall 9 8 11 7),(2,.hall 9 8 11 8),(1,.hall 11 8 9 4),(1,.hall 9 11 8 1),(1,.hall 9 11 8 2),(15,.flex 662 256),(12,.flex 786 256),(31,.link 2 false true),(15,.link 2 true true),(76,.link 3 false true),(17,.link 9 true true),(36,.link 3 true true),(15,.link 10 true true),(44,.link 9 false true),(85,.link 10 false true)]
def lo213 : Cell → ℤ := ![192,0,126,224,126,0,0,(-91),(-95),(-126),0,(-196),0,0,0]
def cert214 : Certificate := [(15,.rooted 9),(1,.rooted 11),(8,.hall 8 9 11 5),(14,.hall 9 8 11 1),(1,.hall 9 11 8 5),(76,.flex 258 640),(28,.flex 2205 640),(39,.flex 662 2176),(117,.flex 2708 2176),(82,.link 2 true true),(165,.link 3 false true),(61,.link 9 true true),(55,.link 3 true false),(96,.link 10 true true),(82,.link 17 true true),(60,.link 9 false true),(179,.link 10 false true),(105,.link 17 false true),(45,.link 19 false true)]
def lo214 : Cell → ℤ := ![525,54,0,600,0,0,0,0,(-395),76,0,(-417),0,0,(-135)]
def cert215 : Certificate := [(1,.hall 8 9 11 1),(1,.hall 8 9 11 2),(1,.hall 8 9 11 3),(3,.hall 8 9 11 4),(5,.hall 8 9 11 5),(1,.hall 11 8 9 3),(2,.hall 8 11 9 1),(1,.hall 8 11 9 4),(1,.hall 8 11 9 5),(1,.hall 11 9 8 1),(4,.hall 11 9 8 5),(7,.hall 9 11 8 4),(5,.hall 9 11 8 5),(2,.hall 9 11 8 6),(14,.flex 258 640),(18,.flex 778 640),(22,.flex 2710 2176),(10,.flex 918 4352),(10,.link 2 true true),(18,.link 3 false true),(1,.link 9 true true),(10,.link 3 true true),(18,.link 10 true true),(13,.link 12 true true),(18,.link 10 false true),(1,.link 12 false true)]
def lo215 : Cell → ℤ := ![0,0,0,0,0,0,0,0,(-26),(-79),0,(-59),(-5),0,0]
def cert216 : Certificate := [(1,.rooted 8),(14,.rooted 9),(4,.hall 8 9 11 6),(4,.hall 8 9 11 7),(1,.hall 9 8 11 7),(3,.hall 11 8 9 2),(7,.hall 11 8 9 3),(2,.hall 11 8 9 4),(3,.hall 11 9 8 3),(1,.hall 11 9 8 4),(104,.flex 514 256),(18,.flex 258 640),(17,.flex 786 256),(13,.flex 658 256),(92,.flex 267 2176),(18,.flex 662 2176),(20,.link 2 false true),(147,.link 2 true true),(88,.link 3 false true),(145,.link 9 true true),(9,.link 3 true true),(20,.link 10 true true),(71,.link 9 false true),(169,.link 10 false true)]
def lo216 : Cell → ℤ := ![490,0,63,560,63,0,0,(-77),(-172),(-65),0,(-384),0,0,0]
def cert217 : Certificate := [(1,.rooted 9),(3,.hall 8 7 10 1),(1,.hall 8 9 11 6),(1,.hall 9 8 11 2),(1,.hall 8 10 7 1),(1,.hall 9 11 8 5),(3,.flex 258 640),(7,.flex 770 640),(4,.flex 1686 2176),(7,.flex 660 3072),(19,.link 6 true true),(5,.link 2 true true),(12,.link 3 false true),(5,.link 7 true true),(4,.link 9 true true),(4,.link 10 true true),(7,.link 7 false true),(12,.link 9 false true),(4,.link 10 false true)]
def lo217 : Cell → ℤ := ![40,0,0,40,0,0,0,(-21),(-30),(-8),0,(-22),0,0,0]
def cert218 : Certificate := [(2,.rooted 9),(3,.rooted 11),(2,.hall 8 11 9 6),(1,.hall 11 9 8 5),(1,.hall 9 11 8 4),(3,.hall 9 11 8 5),(2,.flex 2709 640),(19,.flex 770 640),(29,.flex 662 2176),(39,.flex 2708 2176),(17,.link 2 true true),(31,.link 3 false true),(44,.link 9 true true),(14,.link 3 true true),(42,.link 10 true true),(11,.link 17 true true),(11,.link 9 false true),(24,.link 10 false true),(15,.link 17 false true),(7,.link 19 false true)]
def lo218 : Cell → ℤ := ![96,120,0,108,0,0,0,0,(-117),(-102),0,(-70),0,0,(-22)]
def cert219 : Certificate := [(2,.rooted 9),(3,.rooted 11),(2,.hall 8 11 9 6),(1,.hall 11 9 8 2),(1,.hall 11 9 8 5),(1,.hall 9 11 8 4),(2,.hall 9 11 8 5),(2,.flex 2197 640),(19,.flex 258 640),(29,.flex 2710 2176),(39,.flex 660 2176),(9,.link 2 false true),(17,.link 2 true true),(31,.link 3 false true),(44,.link 9 true true),(3,.link 3 true false),(58,.link 10 true true),(31,.link 12 true true),(21,.link 9 false true),(15,.link 10 false true),(7,.link 11 false true),(15,.link 12 false true)]
def lo219 : Cell → ℤ := ![96,120,0,108,0,0,0,(-63),(-117),(-64),0,(-1),(-22),0,0]
def cert220 : Certificate := [(1,.rooted 8),(2,.rooted 9),(11,.hall 8 9 11 3),(30,.hall 8 9 11 5),(13,.hall 9 8 11 3),(14,.hall 9 8 11 5),(35,.hall 11 8 9 3),(25,.hall 11 8 9 4),(23,.hall 8 11 9 1),(24,.hall 8 11 9 2),(28,.hall 8 11 9 5),(4,.hall 8 11 9 6),(15,.hall 11 9 8 2),(38,.hall 11 9 8 3),(38,.hall 11 9 8 5),(12,.hall 11 9 8 6),(38,.hall 9 11 8 4),(126,.flex 258 640),(45,.flex 266 640),(60,.flex 514 256),(53,.flex 786 256),(146,.flex 534 2176),(85,.flex 267 2176),(70,.flex 918 256),(65,.flex 779 640),(154,.link 2 false true),(134,.link 2 true true),(134,.link 3 false true),(39,.link 9 true true),(68,.link 3 true true),(96,.link 10 true true),(179,.link 9 false true),(174,.link 10 false true)]
def lo220 : Cell → ℤ := ![96,0,63,108,63,0,0,(-9),(-188),(-248),0,(-1047),0,0,0]
def cert221 : Certificate := [(20,.tri 0),(1,.rooted 9),(6,.rooted 11),(12,.hall 8 7 10 1),(4,.hall 8 9 11 2),(1,.hall 8 9 11 5),(21,.hall 9 8 11 2),(8,.hall 9 8 11 3),(10,.hall 11 8 9 2),(1,.hall 11 8 9 4),(3,.hall 8 11 9 4),(28,.hall 8 11 9 6),(47,.flex 265 2176),(32,.flex 1686 256),(66,.flex 779 640),(39,.flex 1290 1536),(81,.link 6 true true),(18,.link 2 true true),(22,.link 3 false true),(18,.link 7 true true),(99,.link 9 true true),(82,.link 3 true true),(62,.link 10 true true),(39,.link 6 false false),(39,.link 7 false true),(30,.link 9 false false),(62,.link 10 false true)]
def lo221 : Cell → ℤ := ![54,240,0,54,0,0,0,(-84),(-282),(-91),(-39),(-7),0,0,0]
def cert222 : Certificate := [(2,.rooted 11),(2,.hall 8 9 11 1),(1,.hall 8 9 11 2),(8,.hall 8 9 11 3),(20,.hall 8 9 11 4),(7,.hall 8 9 11 5),(8,.hall 8 11 9 5),(15,.hall 8 11 9 6),(7,.hall 9 11 8 1),(10,.hall 9 11 8 2),(17,.hall 9 11 8 3),(10,.hall 9 11 8 4),(4,.hall 9 11 8 5),(35,.flex 265 2176),(55,.flex 662 2176),(25,.flex 918 256),(60,.flex 266 640),(14,.flex 778 640),(30,.link 2 true true),(47,.link 3 false true),(28,.link 9 true true),(103,.link 10 true true),(35,.link 9 false true)]
def lo222 : Cell → ℤ := ![0,80,0,0,0,0,0,0,(-109),(-170),0,(-245),0,0,0]
def cert223 : Certificate := [(1,.rooted 9),(7,.hall 8 9 11 2),(3,.hall 8 9 11 3),(4,.hall 8 9 11 5),(2,.hall 9 8 11 3),(4,.hall 9 8 11 6),(2,.hall 11 8 9 2),(2,.hall 11 8 9 5),(2,.hall 8 11 9 2),(5,.hall 8 11 9 3),(11,.flex 907 640),(26,.flex 660 2176),(23,.flex 786 256),(9,.flex 393 2176),(23,.link 2 false true),(1,.link 2 true true),(34,.link 3 false true),(8,.link 9 true true),(5,.link 3 true true),(11,.link 10 true true),(23,.link 9 false true),(2,.link 10 false true)]
def lo223 : Cell → ℤ := ![35,0,0,40,0,0,0,(-2),(-73),(-66),0,(-24),0,0,0]
def cert224 : Certificate := [(50,.rooted 9),(1388,.rooted 11),(2139,.hall 11 8 9 1),(240,.hall 11 8 9 2),(99,.hall 11 8 9 4),(50,.flex 660 2176),(4774,.flex 779 640),(11597,.flex 11 256),(2775,.flex 265 2176),(6889,.flex 662 2176),(18535,.link 2 true true),(16669,.link 3 false true),(25771,.link 9 true true),(6938,.link 3 true true),(18040,.link 10 true true),(3568,.link 10 false true)]
def lo224 : Cell → ℤ := ![2400,55520,0,2700,0,0,0,0,(-11488),(-41620),0,100,0,0,0]
def cert225 : Certificate := [(60,.low),(32,.tri 0),(11,.rooted 8),(11,.rooted 9),(14,.hall 8 7 10 1),(1,.hall 8 9 11 1),(14,.hall 8 9 11 7),(5,.hall 9 8 11 2),(10,.hall 10 7 8 3),(6,.flex 786 256),(93,.flex 514 256),(2,.flex 258 640),(42,.flex 1282 1536),(98,.link 2 false true),(87,.link 6 true true),(131,.link 2 true true),(60,.link 3 false true),(131,.link 7 true true),(131,.link 9 true true),(115,.link 3 true true),(85,.link 10 true true),(22,.link 6 false true),(108,.link 7 false true),(130,.link 9 false true),(128,.link 10 false true)]
def lo225 : Cell → ℤ := ![440,0,385,495,385,0,0,(-184),(-166),(-265),(-150),(-320),0,0,0]
def cert226 : Certificate := [(1,.tri 0),(1,.rooted 8),(3,.rooted 9),(4,.hall 8 7 10 1),(3,.hall 8 9 11 1),(16,.hall 8 9 11 6),(7,.hall 9 8 11 2),(4,.hall 8 10 7 1),(4,.hall 11 8 9 3),(2,.hall 8 11 9 2),(8,.hall 8 11 9 4),(10,.hall 11 9 8 3),(1,.hall 9 11 8 1),(9,.hall 9 11 8 2),(22,.hall 9 11 8 4),(13,.hall 9 11 8 5),(86,.flex 1282 1536),(19,.flex 514 256),(14,.flex 267 2176),(24,.flex 395 2176),(49,.flex 265 2176),(33,.link 2 false true),(3,.link 6 true false),(28,.link 2 true true),(32,.link 3 false true),(28,.link 7 true true),(38,.link 9 true true),(12,.link 3 true false),(104,.link 10 true true),(63,.link 6 false false),(95,.link 7 false true),(1,.link 9 false true),(89,.link 10 false true)]
def lo226 : Cell → ℤ := ![135,0,35,135,35,0,0,0,(-120),(-50),(-141),(-134),0,0,0]
def cert227 : Certificate := [(95,.low),(249,.rooted 8),(11,.rooted 11),(12,.hall 8 7 10 1),(21,.hall 8 7 10 2),(5,.hall 8 9 11 2),(24,.hall 9 8 11 5),(120,.hall 7 10 8 3),(19,.hall 11 8 9 2),(8,.hall 8 11 9 3),(295,.flex 265 2176),(1218,.flex 1174 640),(902,.flex 1538 256),(21,.flex 1814 256),(1341,.link 2 false true),(2035,.link 6 true true),(957,.link 2 true true),(823,.link 3 false false),(828,.link 7 true false),(1032,.link 9 true true),(3458,.link 3 true true),(1858,.link 10 true true),(873,.link 6 false true),(2245,.link 7 false true),(2484,.link 9 false true),(1051,.link 10 false true)]
def lo227 : Cell → ℤ := ![0,495,8715,0,8715,0,0,(-3792),1366,(-568),(-4000),(-5045),0,0,0]
def cert228 : Certificate := [(162,.rooted 2),(39,.rooted 8),(26,.rooted 9),(13,.hall 8 9 11 1),(26,.flex 786 256),(13,.flex 790 256),(206,.flex 662 256),(516,.flex 770 256),(258,.link 2 false true),(252,.link 2 true true),(600,.link 3 false true),(252,.link 9 true true),(464,.link 3 true true),(136,.link 10 true true),(464,.link 9 false true),(374,.link 10 false true)]
def lo228 : Cell → ℤ := ![1248,1782,1365,3180,1365,0,0,(-204),(-672),(-1026),0,(-1152),0,0,0]
def cert229 : Certificate := [(7,.rooted 8),(14,.hall 8 7 10 1),(7,.hall 8 9 11 1),(2,.hall 9 8 11 5),(3,.hall 11 8 9 5),(12,.hall 8 11 9 3),(13,.hall 8 11 9 4),(19,.hall 8 11 9 5),(9,.hall 8 11 9 6),(17,.flex 1554 256),(8,.flex 530 256),(12,.flex 1558 256),(45,.flex 1794 256),(42,.flex 1538 256),(53,.flex 267 2176),(35,.flex 265 3072),(43,.link 2 false true),(50,.link 6 true true),(72,.link 2 true true),(4,.link 7 true true),(81,.link 9 true true),(82,.link 3 true true),(31,.link 10 true true),(36,.link 6 false true),(86,.link 7 false true),(35,.link 9 false true),(95,.link 10 false true)]
def lo229 : Cell → ℤ := ![0,0,245,0,245,0,0,(-66),(-163),(-206),(-222),(-253),0,0,0]
def cert230 : Certificate := [(1,.rooted 8),(2,.rooted 11),(8,.hall 8 7 10 1),(7,.hall 8 9 11 3),(10,.hall 8 9 11 4),(23,.hall 8 9 11 5),(8,.hall 10 8 7 2),(7,.hall 8 11 9 4),(10,.hall 8 11 9 5),(10,.hall 8 11 9 6),(7,.hall 11 9 8 2),(11,.hall 9 11 8 1),(13,.hall 9 11 8 2),(9,.hall 9 11 8 3),(53,.flex 1289 3072),(46,.flex 1686 256),(11,.flex 907 640),(10,.flex 267 640),(55,.flex 266 640),(17,.link 2 false true),(27,.link 6 true true),(5,.link 2 true true),(23,.link 3 false true),(3,.link 7 true false),(49,.link 9 true true),(87,.link 10 true true),(14,.link 6 false false),(66,.link 7 false true),(9,.link 9 false true),(43,.link 10 false true)]
def lo230 : Cell → ℤ := ![0,90,35,0,35,0,0,(-55),(-148),(-97),(-26),(-150),0,0,0]
def cert231 : Certificate := [(1,.rooted 8),(2,.hall 8 9 11 4),(1,.hall 8 9 11 5),(1,.hall 8 9 11 6),(1,.hall 9 8 11 4),(4,.hall 11 8 9 4),(2,.hall 11 8 9 5),(2,.hall 8 11 9 2),(9,.hall 8 11 9 5),(4,.hall 8 11 9 6),(2,.hall 11 9 8 4),(4,.hall 9 11 8 3),(2,.hall 9 11 8 4),(1,.hall 9 11 8 5),(19,.flex 770 256),(2,.flex 790 256),(2,.flex 658 256),(4,.flex 395 2176),(22,.flex 660 2176),(11,.flex 266 640),(3,.flex 779 640),(9,.link 2 false true),(2,.link 2 true false),(16,.link 3 false true),(3,.link 9 true true),(12,.link 3 true true),(12,.link 10 true true),(25,.link 9 false true),(6,.link 10 false true)]
def lo231 : Cell → ℤ := ![0,0,35,0,35,0,0,6,(-66),(-34),0,(-74),0,0,0]
def cert232 : Certificate := [(42,.bip 25533 8852),(22,.rooted 2),(12,.rooted 8),(13,.rooted 9),(16,.flex 786 256),(9,.flex 790 256),(167,.flex 258 640),(19,.flex 770 640),(105,.link 2 false true),(53,.link 2 true true),(201,.link 3 false true),(53,.link 9 true true),(210,.link 10 true true),(147,.link 9 false true),(157,.link 10 false true)]
def lo232 : Cell → ℤ := ![455,242,576,783,576,0,0,(-135),(-258),(-37),0,(-395),0,0,0]
def cert233 : Certificate := [(14,.tri 0),(5,.rooted 9),(2,.hall 8 7 10 1),(8,.hall 8 9 11 5),(14,.hall 8 9 11 6),(1,.hall 9 8 11 6),(1,.hall 8 11 9 2),(7,.hall 8 11 9 3),(10,.hall 8 11 9 4),(13,.hall 11 9 8 2),(13,.hall 11 9 8 3),(5,.hall 11 9 8 5),(7,.hall 9 11 8 3),(6,.hall 9 11 8 6),(28,.flex 1282 1536),(54,.flex 258 640),(19,.flex 770 256),(47,.flex 1686 2176),(45,.flex 1684 2176),(14,.link 6 true true),(9,.link 2 true true),(79,.link 3 false true),(9,.link 7 true true),(27,.link 9 true true),(37,.link 3 true false),(70,.link 10 true true),(14,.link 7 false true),(88,.link 9 false true),(36,.link 10 false true)]
def lo233 : Cell → ℤ := ![200,0,0,225,0,0,0,(-14),(-185),(-10),(-42),(-178),0,0,0]
def cert234 : Certificate := [(2,.tri 0),(1,.rooted 11),(7,.hall 8 7 10 1),(14,.hall 8 9 11 3),(9,.hall 8 9 11 4),(22,.hall 8 9 11 5),(7,.hall 8 10 7 1),(16,.hall 11 8 9 2),(6,.hall 11 8 9 3),(5,.hall 8 11 9 5),(8,.hall 11 9 8 6),(13,.hall 9 11 8 2),(10,.hall 9 11 8 3),(10,.hall 9 11 8 4),(6,.hall 9 11 8 5),(30,.flex 1942 256),(54,.flex 393 2176),(64,.flex 778 640),(18,.flex 907 640),(71,.link 2 false true),(28,.link 6 true false),(30,.link 2 true true),(53,.link 3 false true),(30,.link 7 true true),(16,.link 9 true false),(62,.link 3 true true),(17,.link 10 true true),(43,.link 6 false true),(20,.link 9 false true),(41,.link 10 false true)]
def lo234 : Cell → ℤ := ![0,45,0,0,0,0,0,(-50),(-56),(-114),(-86),(-154),0,0,0]
def cert235 : Certificate := [(4,.rooted 8),(3,.rooted 9),(3,.hall 8 9 11 1),(11,.hall 8 9 11 2),(11,.hall 8 9 11 3),(15,.hall 8 9 11 4),(20,.hall 8 9 11 5),(14,.hall 8 9 11 6),(3,.hall 11 8 9 6),(1,.hall 8 11 9 2),(1,.hall 8 11 9 6),(1,.hall 11 9 8 4),(1,.hall 9 11 8 4),(4,.flex 786 256),(16,.flex 770 256),(13,.flex 790 256),(72,.flex 662 256),(17,.flex 266 640),(7,.flex 778 640),(56,.flex 267 640),(29,.flex 258 640),(48,.link 2 false true),(4,.link 2 true false),(84,.link 3 false true),(50,.link 9 true true),(90,.link 10 true true),(65,.link 9 false true),(55,.link 10 false true)]
def lo235 : Cell → ℤ := ![144,0,192,180,192,0,0,(-100),(-236),(-210),0,(-234),0,0,0]
def cert236 : Certificate := [(6,.tri 0),(2,.rooted 11),(7,.hall 8 7 10 1),(5,.hall 8 9 11 3),(13,.hall 8 9 11 4),(7,.hall 8 9 11 5),(4,.hall 11 8 9 1),(1,.hall 11 8 9 4),(4,.hall 8 11 9 4),(10,.hall 8 11 9 5),(20,.hall 11 9 8 4),(8,.hall 9 11 8 1),(12,.hall 9 11 8 2),(11,.hall 9 11 8 4),(6,.hall 9 11 8 5),(6,.hall 9 11 8 6),(8,.flex 1289 3072),(51,.flex 393 2176),(41,.flex 1686 256),(39,.flex 778 1536),(39,.flex 258 1536),(51,.link 2 false true),(11,.link 6 true false),(4,.link 2 true true),(17,.link 3 false true),(6,.link 7 true true),(37,.link 9 true true),(31,.link 3 true true),(65,.link 10 true true),(8,.link 6 false true),(14,.link 9 false true),(43,.link 10 false true)]
def lo236 : Cell → ℤ := ![0,90,0,0,0,0,0,(-42),(-112),(-103),0,(-169),0,0,0]
def cert237 : Certificate := [(2,.rooted 8),(10,.rooted 11),(3,.hall 11 8 9 5),(7,.hall 8 11 9 4),(7,.hall 8 11 9 5),(5,.hall 11 9 8 1),(3,.hall 9 11 8 4),(17,.hall 9 11 8 5),(95,.flex 267 2176),(22,.flex 265 2176),(74,.flex 662 2176),(55,.flex 530 256),(21,.link 2 false true),(99,.link 2 true true),(4,.link 3 false false),(194,.link 9 true true),(69,.link 3 true true),(126,.link 10 true true),(55,.link 10 false true)]
def lo237 : Cell → ℤ := ![0,450,96,0,96,0,0,(-36),(-362),(-322),0,(-121),0,0,0]
def cert238 : Certificate := [(1,.rooted 8),(5,.rooted 9),(22,.hall 9 8 11 2),(9,.hall 9 8 11 3),(9,.hall 9 8 11 4),(1,.hall 8 11 9 2),(10,.hall 8 11 9 3),(5,.hall 8 11 9 4),(7,.hall 11 9 8 5),(7,.hall 9 11 8 4),(8,.hall 9 11 8 5),(5,.hall 9 11 8 6),(59,.flex 258 640),(35,.flex 778 640),(9,.flex 786 256),(39,.flex 265 2176),(49,.flex 267 2176),(21,.flex 918 256),(20,.link 2 false true),(36,.link 2 true true),(54,.link 3 false true),(9,.link 9 true true),(45,.link 3 true true),(75,.link 10 true true),(25,.link 9 false true),(105,.link 10 false true)]
def lo238 : Cell → ℤ := ![175,0,63,225,63,0,0,(-77),(-126),(-166),0,(-278),0,0,0]
def cert239 : Certificate := [(2,.rooted 11),(1,.hall 8 9 11 3),(1,.hall 8 9 11 5),(3,.hall 9 8 11 2),(16,.hall 8 11 9 4),(8,.hall 11 9 8 7),(13,.hall 9 11 8 2),(21,.hall 9 11 8 3),(14,.hall 9 11 8 4),(14,.hall 9 11 8 5),(6,.hall 9 11 8 6),(2,.hall 9 11 8 7),(3,.flex 778 640),(29,.flex 266 640),(54,.flex 258 640),(113,.flex 265 2176),(11,.link 2 true true),(14,.link 3 false true),(40,.link 9 true true),(128,.link 10 true true),(29,.link 9 false false),(79,.link 10 false true)]
def lo239 : Cell → ℤ := ![0,90,0,0,0,0,0,0,(-138),(-123),0,(-223),0,0,0]
def cert240 : Certificate := [(158,.low),(51,.rooted 8),(59,.hall 8 7 10 1),(49,.hall 8 7 10 2),(29,.hall 8 7 10 3),(38,.hall 8 9 11 1),(13,.hall 8 9 11 2),(17,.hall 10 7 8 3),(3,.hall 10 8 7 2),(1,.hall 8 10 7 1),(25,.hall 8 11 9 1),(25,.hall 8 11 9 2),(50,.hall 8 11 9 3),(26,.hall 8 11 9 4),(166,.flex 1546 256),(51,.flex 1814 256),(35,.flex 914 256),(12,.flex 662 256),(127,.flex 265 2176),(66,.flex 898 256),(437,.link 2 false true),(331,.link 6 true true),(244,.link 2 true true),(52,.link 3 false true),(38,.link 7 true false),(177,.link 9 true true),(514,.link 3 true true),(185,.link 10 true true),(211,.link 6 false true),(515,.link 7 false true),(415,.link 9 false true),(356,.link 10 false true)]
def lo240 : Cell → ℤ := ![0,0,1785,0,1785,0,0,(-1085),(-51),(-1040),(-1050),(-1196),0,0,0]
def cert241 : Certificate := [(1,.tri 0),(1,.hall 8 9 11 3),(1,.hall 8 9 11 4),(1,.hall 8 9 11 5),(2,.hall 10 7 8 4),(2,.hall 8 11 9 4),(1,.hall 8 11 9 5),(1,.hall 9 11 8 1),(1,.hall 9 11 8 2),(1,.hall 9 11 8 3),(1,.hall 9 11 8 4),(1,.hall 9 11 8 5),(6,.flex 393 2176),(2,.flex 1942 256),(8,.flex 1802 1536),(5,.link 2 false true),(2,.link 6 true false),(2,.link 2 true true),(5,.link 3 false true),(2,.link 7 true true),(1,.link 9 true true),(5,.link 3 true true),(2,.link 10 true true),(6,.link 7 false true),(1,.link 9 false false),(4,.link 10 false true)]
def lo241 : Cell → ℤ := ![0,0,0,0,0,0,0,(-6),(-11),(-12),(-18),(-11),0,0,0]
def cert242 : Certificate := [(5,.hall 7 8 10 2),(1,.hall 8 7 10 1),(3,.hall 8 7 10 3),(2,.hall 8 9 11 2),(5,.hall 8 9 11 3),(3,.hall 8 9 11 4),(2,.hall 9 8 11 4),(6,.hall 10 7 8 4),(6,.hall 7 10 8 3),(6,.hall 11 9 8 4),(3,.hall 11 9 8 5),(4,.hall 9 11 8 3),(1,.hall 9 11 8 4),(10,.flex 1558 640),(9,.flex 265 2176),(6,.flex 1814 256),(3,.flex 1942 256),(19,.flex 778 1536),(1,.flex 1930 640),(4,.flex 918 256),(17,.link 2 false true),(14,.link 6 true true),(2,.link 2 true true),(15,.link 3 false true),(8,.link 7 true true),(2,.link 9 true false),(18,.link 3 true true),(19,.link 6 false true),(2,.link 7 false true),(12,.link 9 false true),(10,.link 10 false true)]
def lo242 : Cell → ℤ := ![0,0,0,0,0,0,0,(-54),(-14),(-44),(-49),(-64),0,0,0]
def cert243 : Certificate := [(188,.bip 20091 1618),(28,.rooted 8),(1,.rooted 9),(1,.hall 9 8 11 3),(32,.flex 331 576),(15,.flex 330 576),(36,.flex 532 2048),(2,.link 8 true true),(9,.link 3 false true),(5,.link 9 true true),(295,.link 3 true true),(100,.link 10 true true),(147,.link 8 false true),(334,.link 9 false true),(62,.link 10 false true)]
def lo243 : Cell → ℤ := ![70,0,784,63,672,0,(-16),0,(-40),(-521),0,(-596),0,0,0]
def cert244 : Certificate := [(4,.rooted 0),(1,.rooted 8),(1,.rooted 9),(1,.flex 322 576),(18,.flex 578 320),(5,.flex 331 576),(4,.link 8 true true),(3,.link 3 false false),(21,.link 9 true true),(17,.link 3 true true),(9,.link 10 true true),(5,.link 8 false true),(11,.link 9 false true),(11,.link 10 false true)]
def lo244 : Cell → ℤ := ![40,44,40,35,63,0,8,0,2,(-22),0,(-25),0,0,0]
def cert245 : Certificate := [(3,.rooted 8),(1,.rooted 9),(8,.hall 8 9 11 2),(1,.hall 8 9 11 3),(2,.hall 8 9 11 7),(15,.hall 11 8 9 2),(6,.hall 8 11 9 2),(9,.hall 8 11 9 3),(24,.hall 8 11 9 4),(7,.hall 8 11 9 6),(1,.hall 11 9 8 4),(3,.hall 9 11 8 3),(13,.hall 9 11 8 4),(57,.flex 834 576),(62,.flex 578 320),(41,.flex 2379 18432),(45,.flex 2644 18432),(12,.link 8 true true),(32,.link 3 false true),(73,.link 9 true true),(48,.link 3 true true),(16,.link 10 true true),(10,.link 17 true true),(97,.link 8 false true),(54,.link 9 false true),(53,.link 10 false true),(55,.link 17 false true)]
def lo245 : Cell → ℤ := ![54,0,120,48,120,0,(-84),0,(-174),(-146),0,(-259),0,0,(-36)]
def cert246 : Certificate := [(2,.rooted 8),(3,.flex 322 576),(11,.flex 578 320),(12,.flex 265 10240),(1,.flex 329 10240),(4,.link 8 true true),(11,.link 3 false false),(11,.link 9 true true),(11,.link 14 true true),(21,.link 3 true true),(9,.link 10 true true),(18,.link 8 false true),(10,.link 9 false true),(18,.link 10 false true),(10,.link 14 false true),(4,.link 16 false true)]
def lo246 : Cell → ℤ := ![0,0,80,0,70,0,(-28),0,22,(-40),0,(-30),0,(-8),0]
def cert247 : Certificate := [(180,.rooted 0),(128,.rooted 2),(36,.rooted 8),(22,.rooted 9),(9,.hall 8 9 11 3),(11,.hall 8 9 11 7),(2,.hall 9 8 11 2),(45,.hall 9 8 11 6),(45,.hall 9 8 11 7),(349,.flex 322 576),(174,.flex 578 4416),(308,.link 8 true true),(296,.link 3 false true),(402,.link 9 true true),(323,.link 3 true true),(671,.link 10 true true),(662,.link 12 true true),(312,.link 8 false true),(392,.link 9 false true),(297,.link 10 false true),(306,.link 12 false true)]
def lo247 : Cell → ℤ := ![1188,2772,1620,2080,2520,0,616,0,(-274),(-73),0,(-1038),(-144),0,0]
def cert248 : Certificate := [(33,.rooted 2),(14,.rooted 8),(2,.rooted 9),(12,.hall 8 9 11 1),(4,.hall 8 9 11 2),(3,.hall 11 8 9 4),(3,.hall 8 11 9 1),(8,.hall 8 11 9 2),(128,.flex 578 320),(16,.flex 322 576),(77,.flex 598 320),(33,.link 8 true true),(45,.link 3 false false),(181,.link 9 true true),(160,.link 3 true true),(68,.link 10 true true),(68,.link 8 false true),(138,.link 9 false true),(63,.link 10 false true)]
def lo248 : Cell → ℤ := ![108,330,560,360,490,0,66,0,225,(-406),0,(-350),0,0,0]
def cert249 : Certificate := [(187,.rooted 0),(131,.rooted 2),(37,.rooted 8),(25,.rooted 9),(35,.hall 8 9 11 1),(11,.hall 8 9 11 2),(36,.hall 9 8 11 2),(3,.hall 9 8 11 5),(151,.flex 834 1600),(385,.flex 578 320),(318,.link 8 true true),(128,.link 3 false true),(616,.link 7 true true),(629,.link 9 true true),(675,.link 3 true true),(330,.link 10 true true),(422,.link 7 false true),(186,.link 8 false true),(409,.link 9 false true),(322,.link 10 false true)]
def lo249 : Cell → ℤ := ![1500,2862,1480,2248,2604,0,636,0,69,(-720),(-74),(-936),0,0,0]
def cert250 : Certificate := [(2,.rooted 8),(11,.hall 8 9 11 4),(6,.hall 8 9 11 5),(3,.hall 8 9 11 6),(3,.hall 9 8 11 4),(1,.hall 11 8 9 5),(1,.hall 11 8 9 6),(2,.hall 11 8 9 7),(46,.flex 598 320),(26,.flex 2581 576),(2,.link 3 false true),(28,.link 9 true true),(8,.link 3 true true),(26,.link 10 true true),(9,.link 17 true true),(9,.link 8 false true),(27,.link 9 false true),(9,.link 10 false true)]
def lo250 : Cell → ℤ := ![0,0,80,0,80,0,0,0,(-98),(-71),0,(-75),0,0,0]
def cert251 : Certificate := [(1,.rooted 8),(1,.hall 8 9 11 6),(1,.hall 11 8 9 7),(1,.hall 11 9 8 3),(1,.hall 9 11 8 2),(9,.flex 2313 320),(4,.flex 265 10240),(4,.flex 842 576),(7,.flex 322 576),(2,.link 9 true true),(8,.link 3 true true),(9,.link 10 true true),(6,.link 8 false true),(12,.link 9 false true),(7,.link 10 false true),(5,.link 14 false true),(2,.link 16 false true)]
def lo251 : Cell → ℤ := ![0,0,40,0,35,0,0,0,(-10),(-10),0,(-34),0,(-4),0]
def cert252 : Certificate := [(1,.rooted 8),(3,.hall 8 9 11 1),(1,.hall 8 9 11 2),(1,.hall 8 9 11 3),(7,.hall 11 8 9 4),(5,.hall 11 8 9 5),(2,.hall 11 8 9 6),(5,.hall 8 11 9 5),(4,.hall 8 11 9 6),(2,.hall 8 11 9 7),(1,.hall 9 11 8 4),(6,.flex 594 4416),(6,.flex 850 4416),(29,.flex 2333 4416),(23,.flex 532 6144),(4,.flex 596 6144),(4,.link 8 true true),(27,.link 9 true true),(11,.link 3 true true),(7,.link 10 true true),(6,.link 12 true true),(24,.link 8 false true),(41,.link 9 false true),(1,.link 10 false false),(29,.link 12 false true)]
def lo252 : Cell → ℤ := ![0,0,45,0,35,0,(-24),0,(-33),(-50),0,(-82),(-29),0,0]
def cert253 : Certificate := [(5,.rooted 8),(1,.hall 8 9 11 7),(1,.hall 9 8 11 2),(3,.hall 9 8 11 3),(6,.hall 8 11 9 1),(3,.hall 8 11 9 2),(42,.flex 854 320),(25,.flex 578 320),(15,.flex 330 576),(12,.link 3 false true),(54,.link 3 true true),(23,.link 10 true true),(25,.link 8 false true),(50,.link 9 false true),(17,.link 10 false true)]
def lo253 : Cell → ℤ := ![0,0,200,0,175,0,0,0,100,(-100),0,(-145),0,0,0]
def cert254 : Certificate := [(16,.bip 15710 11284),(10,.rooted 2),(16,.rooted 8),(6,.rooted 11),(8,.hall 8 11 9 1),(3,.hall 8 11 9 2),(181,.flex 1878 320),(42,.flex 1874 320),(18,.flex 1289 3072),(63,.link 8 true true),(220,.link 3 false true),(220,.link 7 true true),(72,.link 9 true false),(145,.link 3 true true),(79,.link 10 true true),(146,.link 7 false true),(80,.link 8 false true),(198,.link 9 false true),(80,.link 10 false true)]
def lo254 : Cell → ℤ := ![0,368,640,90,560,0,(-49),0,152,(-196),(-174),(-565),0,0,0]
def cert255 : Certificate := [(135,.rooted 2),(38,.rooted 8),(1,.rooted 9),(4,.rooted 11),(28,.hall 8 9 11 2),(19,.hall 8 9 11 3),(6,.hall 9 8 11 6),(54,.hall 8 11 9 1),(22,.hall 8 11 9 2),(9,.hall 8 11 9 3),(3,.hall 8 11 9 4),(440,.flex 598 320),(1,.flex 850 320),(239,.flex 834 320),(167,.link 8 true true),(223,.link 3 false true),(302,.link 9 true true),(376,.link 3 true true),(160,.link 10 true true),(192,.link 8 false true),(498,.link 9 false true),(199,.link 10 false true)]
def lo255 : Cell → ℤ := ![88,1272,1520,1430,1330,0,234,0,(-33),(-785),0,(-1793),0,0,0]
def cert256 : Certificate := [(3,.hall 8 9 11 2),(3,.hall 8 9 11 3),(3,.hall 8 9 11 5),(2,.hall 9 8 11 1),(2,.hall 9 8 11 3),(3,.hall 9 8 11 6),(1,.hall 11 8 9 2),(3,.hall 11 8 9 3),(3,.hall 11 8 9 5),(2,.hall 11 8 9 6),(8,.hall 8 11 9 3),(1,.hall 11 9 8 5),(3,.hall 9 11 8 1),(1,.hall 9 11 8 4),(2,.hall 9 11 8 5),(23,.flex 594 320),(7,.flex 834 576),(18,.flex 2580 18432),(10,.flex 2068 576),(3,.flex 2581 576),(6,.link 3 false true),(24,.link 9 true true),(11,.link 3 true true),(3,.link 10 true true),(9,.link 17 true true),(1,.link 8 false true),(1,.link 9 false false),(18,.link 10 false true),(2,.link 17 false true),(1,.link 18 false true)]
def lo256 : Cell → ℤ := ![0,0,0,0,0,0,0,0,(-78),(-20),0,(-87),0,0,(-13)]
def cert257 : Certificate := [(2,.rooted 9),(5,.hall 8 9 11 4),(1,.hall 9 8 11 2),(8,.hall 9 8 11 4),(5,.hall 9 8 11 5),(3,.hall 9 8 11 6),(1,.hall 11 8 9 1),(1,.hall 11 9 8 5),(3,.hall 11 9 8 6),(33,.flex 2068 576),(5,.flex 834 576),(3,.flex 322 576),(31,.flex 850 4416),(46,.link 3 false true),(2,.link 9 true true),(34,.link 3 true true),(11,.link 10 true false),(32,.link 12 true true),(12,.link 8 false true),(10,.link 9 false true),(26,.link 10 false true),(16,.link 12 false true)]
def lo257 : Cell → ℤ := ![108,0,0,96,0,0,0,0,(-102),(-2),0,(-72),(-24),0,0]
def cert258 : Certificate := [(15,.rooted 8),(21,.hall 8 9 11 2),(2,.hall 8 9 11 3),(4,.hall 9 8 11 3),(2,.hall 9 8 11 4),(21,.hall 9 8 11 7),(24,.hall 11 8 9 1),(44,.hall 11 8 9 4),(32,.hall 11 8 9 5),(31,.hall 8 11 9 4),(51,.hall 8 11 9 5),(1,.hall 11 9 8 2),(21,.hall 11 9 8 4),(9,.hall 11 9 8 5),(23,.hall 9 11 8 4),(63,.flex 330 576),(285,.flex 834 320),(80,.flex 598 320),(120,.flex 331 2048),(108,.flex 598 2048),(43,.flex 329 2048),(33,.link 8 true true),(168,.link 3 false true),(14,.link 9 true true),(206,.link 3 true true),(113,.link 10 true true),(57,.link 8 false true),(264,.link 9 false true),(203,.link 10 false true)]
def lo258 : Cell → ℤ := ![0,0,810,0,720,0,(-231),0,(-626),(-659),0,(-1027),0,0,0]
def cert259 : Certificate := [(1,.rooted 11),(1,.hall 8 9 11 3),(2,.hall 9 8 11 4),(3,.hall 8 11 9 1),(4,.hall 8 11 9 2),(7,.hall 8 11 9 3),(4,.hall 8 11 9 4),(2,.hall 8 11 9 5),(4,.hall 11 9 8 1),(1,.hall 11 9 8 3),(3,.hall 9 11 8 5),(4,.flex 786 320),(26,.flex 594 320),(37,.flex 532 18432),(11,.link 8 true true),(7,.link 18 true true),(2,.link 3 false true),(45,.link 9 true true),(7,.link 3 true true),(12,.link 10 true true),(4,.link 17 true true),(34,.link 8 false true),(23,.link 9 false true),(8,.link 10 false false)]
def lo259 : Cell → ℤ := ![0,35,0,0,0,0,1,0,(-72),(-52),0,(-60),0,0,0]
def cert260 : Certificate := [(1,.rooted 8),(2,.rooted 11),(2,.hall 8 9 11 2),(7,.hall 8 9 11 3),(14,.hall 8 9 11 4),(9,.hall 8 9 11 5),(7,.hall 11 8 9 1),(7,.hall 11 8 9 2),(2,.hall 11 8 9 7),(1,.hall 11 9 8 2),(8,.hall 11 9 8 3),(14,.hall 11 9 8 5),(6,.hall 11 9 8 6),(19,.hall 9 11 8 3),(27,.flex 2057 320),(59,.flex 265 10240),(32,.flex 598 8704),(45,.flex 842 576),(38,.flex 834 576),(22,.link 8 true true),(9,.link 16 true true),(48,.link 3 false true),(19,.link 9 true true),(31,.link 14 true true),(80,.link 3 true true),(20,.link 10 true true),(56,.link 8 false true),(31,.link 9 false true),(58,.link 10 false true),(47,.link 14 false true),(25,.link 16 false false)]
def lo260 : Cell → ℤ := ![0,70,54,0,48,0,(-41),0,(-128),(-232),0,(-202),0,(-17),0]
def cert261 : Certificate := [(12,.rooted 8),(4,.rooted 11),(13,.hall 8 9 11 2),(15,.hall 9 8 11 4),(34,.hall 9 8 11 6),(6,.hall 8 11 9 1),(27,.hall 8 11 9 2),(52,.hall 8 11 9 3),(32,.hall 8 11 9 4),(43,.hall 8 11 9 5),(33,.hall 8 11 9 6),(17,.hall 8 11 9 7),(5,.hall 11 9 8 2),(13,.hall 9 11 8 4),(4,.hall 9 11 8 6),(70,.flex 598 2048),(240,.flex 331 2048),(275,.flex 578 320),(104,.flex 854 320),(49,.link 8 true true),(18,.link 3 false true),(357,.link 9 true true),(180,.link 3 true true),(123,.link 10 true true),(46,.link 8 false true),(83,.link 9 false true),(212,.link 10 false true)]
def lo261 : Cell → ℤ := ![0,192,648,0,576,0,(-105),0,(-80),(-582),0,(-1070),0,0,0]
def cert262 : Certificate := [(4606,.rooted 2),(996,.rooted 8),(373,.rooted 11),(747,.hall 9 8 11 3),(373,.hall 9 8 11 4),(373,.hall 11 8 9 6),(2739,.hall 11 8 9 8),(996,.hall 8 11 9 2),(373,.hall 8 11 9 4),(1494,.flex 594 320),(4606,.flex 834 320),(12324,.flex 854 320),(7220,.link 8 true true),(18423,.link 3 false true),(373,.link 9 true false),(10954,.link 3 true true),(6598,.link 10 true true),(5228,.link 8 false true),(14315,.link 9 false true),(5851,.link 10 false true)]
def lo262 : Cell → ℤ := ![0,45297,53784,46060,47808,0,6965,0,18895,(-19936),0,(-52283),0,0,0]
def cert263 : Certificate := [(2,.rooted 11),(6,.hall 8 9 11 3),(1,.hall 8 9 11 5),(1,.hall 9 8 11 2),(1,.hall 9 8 11 4),(1,.hall 9 8 11 5),(1,.hall 11 8 9 5),(1,.hall 11 8 9 6),(1,.hall 8 11 9 1),(1,.hall 8 11 9 4),(2,.hall 8 11 9 5),(2,.hall 8 11 9 6),(2,.hall 8 11 9 7),(1,.hall 11 9 8 4),(1,.hall 11 9 8 5),(1,.hall 11 9 8 7),(1,.hall 9 11 8 2),(2,.hall 9 11 8 5),(4,.hall 9 11 8 6),(21,.flex 532 2048),(21,.flex 265 2048),(13,.flex 330 576),(13,.flex 594 320),(12,.link 8 true true),(6,.link 3 false true),(38,.link 9 true true),(3,.link 3 true true),(37,.link 10 true true),(39,.link 8 false true),(5,.link 9 false true),(6,.link 10 false true)]
def lo263 : Cell → ℤ := ![0,70,0,0,0,0,(-8),0,(-68),(-73),0,(-8),0,0,0]
def cert264 : Certificate := [(3,.rooted 8),(1,.hall 8 9 11 6),(1,.hall 8 9 11 7),(1,.hall 9 8 11 6),(3,.hall 9 8 11 7),(2,.hall 8 11 9 4),(3,.hall 8 11 9 5),(2,.hall 8 11 9 6),(4,.hall 11 9 8 3),(1,.hall 9 11 8 2),(3,.hall 9 11 8 4),(12,.flex 578 320),(30,.flex 322 576),(22,.flex 598 2176),(4,.flex 662 2176),(9,.flex 724 2176),(24,.link 1 false true),(16,.link 8 true true),(40,.link 2 false true),(9,.link 2 true true),(4,.link 3 false false),(14,.link 9 true true),(19,.link 3 true true),(39,.link 10 true true),(3,.link 8 false true),(48,.link 9 false true),(6,.link 10 false true)]
def lo264 : Cell → ℤ := ![0,0,120,0,105,0,(-136),(-28),(-10),(-50),0,(-85),0,0,0]
def cert265 : Certificate := [(1,.rooted 8),(3,.hall 8 9 11 4),(4,.hall 8 9 11 5),(5,.hall 8 9 11 6),(1,.hall 9 8 11 4),(2,.hall 11 8 9 1),(3,.hall 11 8 9 7),(3,.hall 8 11 9 2),(2,.hall 8 11 9 6),(3,.hall 11 9 8 5),(5,.hall 9 11 8 2),(3,.hall 9 11 8 3),(1,.hall 9 11 8 4),(23,.flex 726 320),(14,.flex 265 2176),(16,.flex 842 576),(12,.flex 450 640),(14,.link 1 true true),(18,.link 2 false true),(1,.link 2 true false),(6,.link 3 false true),(17,.link 9 true true),(15,.link 3 true true),(17,.link 10 true true),(19,.link 8 false true),(11,.link 9 false true),(14,.link 10 false true)]
def lo265 : Cell → ℤ := ![0,0,40,0,35,0,0,(-4),(-79),(-26),0,(-65),0,0,0]
def cert266 : Certificate := [(1,.rooted 8),(2,.rooted 9),(2,.hall 8 9 11 5),(11,.hall 8 9 11 6),(2,.hall 8 9 11 7),(3,.hall 9 8 11 7),(14,.hall 11 8 9 2),(2,.hall 8 11 9 2),(5,.hall 8 11 9 3),(8,.hall 8 11 9 5),(8,.hall 11 9 8 1),(2,.hall 11 9 8 6),(5,.hall 9 11 8 2),(9,.hall 9 11 8 3),(21,.hall 9 11 8 4),(14,.hall 9 11 8 5),(48,.flex 578 320),(63,.flex 322 576),(38,.flex 726 2176),(22,.flex 596 2176),(23,.flex 329 2176),(29,.link 2 false true),(54,.link 2 true true),(4,.link 3 false true),(53,.link 9 true true),(9,.link 3 true true),(78,.link 10 true true),(12,.link 8 false false),(68,.link 9 false true),(21,.link 10 false true)]
def lo266 : Cell → ℤ := ![80,0,54,80,48,0,0,18,(-58),(-120),0,(-172),0,0,0]
def cert267 : Certificate := [(34,.rooted 8),(109,.hall 8 9 11 5),(109,.hall 8 9 11 6),(189,.hall 9 8 11 3),(151,.hall 9 8 11 4),(78,.hall 9 8 11 5),(17,.hall 9 8 11 6),(7,.hall 11 8 9 4),(65,.hall 11 8 9 5),(96,.hall 8 11 9 1),(12,.hall 11 9 8 1),(1,.hall 11 9 8 2),(24,.hall 11 9 8 4),(7,.hall 11 9 8 5),(25,.hall 9 11 8 4),(551,.flex 726 320),(340,.flex 982 320),(261,.flex 578 320),(926,.flex 330 576),(171,.link 1 true true),(411,.link 2 false true),(395,.link 2 true true),(565,.link 9 true true),(545,.link 3 true true),(883,.link 10 true true),(205,.link 8 false true),(451,.link 9 false true),(249,.link 10 false true)]
def lo267 : Cell → ℤ := ![0,0,1836,0,1632,0,0,(-866),(-993),(-2952),0,(-1858),0,0,0]
def cert268 : Certificate := [(1,.rooted 8),(2,.rooted 11),(2,.hall 8 9 11 2),(6,.hall 8 9 11 3),(14,.hall 8 9 11 4),(10,.hall 8 9 11 5),(10,.hall 11 8 9 2),(2,.hall 11 8 9 3),(2,.hall 11 8 9 7),(4,.hall 8 11 9 7),(7,.hall 11 9 8 6),(12,.hall 9 11 8 2),(20,.hall 9 11 8 3),(8,.hall 9 11 8 4),(4,.hall 9 11 8 5),(1,.hall 9 11 8 6),(52,.flex 726 320),(60,.flex 393 2176),(43,.flex 842 576),(39,.flex 834 576),(6,.link 1 false true),(16,.link 8 true true),(55,.link 1 true false),(72,.link 2 false true),(3,.link 2 true true),(19,.link 3 false true),(40,.link 9 true true),(79,.link 3 true true),(37,.link 10 true true),(59,.link 8 false true),(27,.link 9 false true),(38,.link 10 false true)]
def lo268 : Cell → ℤ := ![0,80,54,0,48,0,(-18),(-25),(-150),(-204),0,(-201),0,0,0]
def cert269 : Certificate := [(5,.rooted 9),(9,.hall 8 9 11 1),(9,.hall 8 9 11 2),(15,.hall 8 9 11 3),(28,.hall 8 9 11 4),(13,.hall 8 9 11 5),(1,.hall 8 11 9 1),(2,.hall 8 11 9 2),(11,.hall 9 11 8 2),(3,.hall 9 11 8 3),(1,.hall 9 11 8 4),(52,.flex 842 576),(50,.flex 843 576),(33,.flex 331 576),(52,.flex 726 320),(17,.flex 854 320),(76,.link 1 false true),(7,.link 2 true true),(100,.link 3 false true),(52,.link 9 true true),(43,.link 3 true true),(24,.link 8 false true),(24,.link 9 false true),(57,.link 10 false true)]
def lo269 : Cell → ℤ := ![200,0,0,200,0,0,(-76),0,(-210),(-92),0,(-220),0,0,0]
def cert270 : Certificate := [(4,.rooted 11),(28,.hall 8 9 11 3),(60,.hall 8 9 11 4),(6,.hall 9 8 11 4),(8,.hall 8 11 9 4),(50,.hall 8 11 9 5),(71,.hall 8 11 9 6),(20,.hall 9 11 8 1),(34,.hall 9 11 8 2),(53,.hall 9 11 8 3),(31,.hall 9 11 8 4),(18,.hall 9 11 8 5),(181,.flex 842 576),(102,.flex 458 640),(102,.flex 393 2176),(232,.flex 726 2176),(13,.link 1 false true),(34,.link 8 true true),(204,.link 2 false true),(21,.link 2 true true),(109,.link 3 false true),(172,.link 9 true true),(94,.link 3 true true),(226,.link 10 true true),(89,.link 8 false true),(81,.link 9 false true)]
def lo270 : Cell → ℤ := ![0,160,0,0,0,0,(-43),204,(-724),(-550),0,(-663),0,0,0]
def cert271 : Certificate := [(184,.bip 13278 8852),(38,.rooted 7),(38,.rooted 8),(35,.hall 7 8 10 1),(1,.hall 7 8 10 3),(8,.hall 7 8 10 6),(35,.hall 7 8 10 7),(4,.hall 8 7 10 6),(509,.flex 257 640),(147,.flex 129 320),(285,.link 1 false true),(641,.link 1 true true),(65,.link 2 false true),(656,.link 6 true true),(351,.link 2 true true),(260,.link 3 false true),(293,.link 7 true true),(303,.link 3 true true),(454,.link 6 false true),(454,.link 7 false true)]
def lo271 : Cell → ℤ := ![0,1330,2052,1520,1824,0,(-285),(-221),(-918),(-339),(-1130),0,0,0,0]
def cert272 : Certificate := [(20701,.bip 13278 8852),(3673,.rooted 7),(470,.rooted 8),(626,.rooted 10),(6237,.hall 7 8 10 1),(983,.hall 7 8 10 3),(140,.hall 7 8 10 4),(39,.hall 7 8 10 5),(2079,.hall 8 7 10 5),(4747,.hall 7 10 8 1),(4713,.hall 7 10 8 2),(1956,.hall 7 10 8 3),(602,.hall 7 10 8 4),(59,.hall 7 10 8 5),(147,.hall 8 10 7 1),(36841,.flex 257 640),(420,.flex 457 640),(15568,.flex 395 640),(35496,.link 1 false true),(27174,.link 1 true true),(2045,.link 2 false false),(46610,.link 6 true true),(43441,.link 2 true true),(18363,.link 3 false true),(23520,.link 7 true true),(7046,.link 3 true true),(36341,.link 6 false true),(22590,.link 7 false true)]
def lo272 : Cell → ℤ := ![37560,128555,32900,146920,29610,0,(-53832),45116,(-125679),(-19716),(-132839),0,0,0,0]
def cert273 : Certificate := [(2,.rooted 7),(1,.rooted 8),(1,.rooted 10),(16,.hall 7 8 10 6),(1,.hall 8 7 10 4),(9,.hall 8 7 10 5),(25,.hall 8 7 10 6),(31,.hall 10 7 8 4),(12,.hall 7 10 8 1),(24,.hall 7 10 8 2),(52,.hall 7 10 8 4),(36,.hall 7 10 8 5),(19,.hall 7 10 8 6),(54,.hall 10 8 7 3),(24,.hall 10 8 7 4),(5,.hall 8 10 7 1),(16,.hall 8 10 7 2),(50,.hall 8 10 7 5),(14,.hall 8 10 7 6),(109,.flex 769 640),(128,.flex 129 320),(71,.flex 393 640),(148,.flex 661 1600),(26,.flex 330 1600),(128,.flex 724 1600),(143,.link 1 false true),(114,.link 1 true true),(67,.link 2 false true),(155,.link 6 true true),(24,.link 2 true true),(135,.link 3 false true),(133,.link 7 true true),(122,.link 3 true true),(291,.link 7 false true)]
def lo273 : Cell → ℤ := ![60,96,54,108,48,0,(-15),(-317),(-271),(-30),(-717),0,0,0,0]
def cert274 : Certificate := [(1,.rooted 10),(5,.hall 7 8 10 1),(7,.hall 7 8 10 4),(7,.hall 8 7 10 1),(9,.hall 8 7 10 3),(5,.hall 8 7 10 4),(5,.hall 7 10 8 1),(10,.hall 10 8 7 3),(12,.hall 8 10 7 1),(21,.hall 8 10 7 2),(14,.hall 8 10 7 3),(4,.hall 8 10 7 5),(14,.flex 393 640),(77,.flex 459 640),(33,.flex 660 1600),(36,.flex 389 320),(24,.flex 901 320),(17,.flex 405 320),(79,.link 1 true true),(83,.link 2 false true),(39,.link 6 true false),(91,.link 2 true true),(6,.link 3 false true),(29,.link 7 true true),(24,.link 3 true true),(45,.link 6 false true),(10,.link 7 false true)]
def lo274 : Cell → ℤ := ![45,0,0,0,0,0,0,46,(-166),(-168),(-300),0,0,0,0]
def cert275 : Certificate := [(260,.rooted 0),(28,.rooted 8),(19,.rooted 9),(12,.hall 8 9 11 3),(5,.hall 11 8 9 4),(18,.hall 11 8 9 6),(9,.hall 8 11 9 2),(8,.hall 11 9 8 4),(14,.hall 9 11 8 1),(5,.hall 9 11 8 3),(6,.flex 330 576),(205,.flex 331 576),(411,.flex 834 320),(260,.link 8 true true),(315,.link 3 false true),(94,.link 9 true true),(612,.link 3 true true),(406,.link 10 true true),(161,.link 8 false true),(422,.link 9 false true),(320,.link 10 false true)]
def lo275 : Cell → ℤ := ![1140,2340,1260,912,2800,0,520,0,(-822),(-324),0,(-1358),0,0,0]
def cert276 : Certificate := [(138,.rooted 2),(39,.rooted 8),(2,.rooted 9),(3,.rooted 11),(30,.hall 8 9 11 1),(10,.hall 9 8 11 4),(21,.hall 9 8 11 5),(8,.hall 11 8 9 5),(48,.hall 8 11 9 1),(19,.hall 8 11 9 2),(393,.flex 598 320),(35,.flex 854 320),(254,.flex 578 320),(172,.link 8 true true),(487,.link 9 true true),(404,.link 3 true true),(157,.link 10 true true),(197,.link 8 false true),(530,.link 9 false true),(213,.link 10 false true)]
def lo276 : Cell → ℤ := ![154,1248,1755,1368,1365,0,211,0,584,(-805),0,(-1834),0,0,0]
def cert277 : Certificate := [(3,.hall 8 9 11 2),(8,.hall 8 9 11 3),(6,.hall 8 9 11 4),(3,.hall 8 9 11 5),(2,.hall 9 8 11 1),(1,.hall 9 8 11 6),(1,.hall 11 8 9 4),(2,.hall 11 8 9 5),(1,.hall 8 11 9 1),(3,.hall 8 11 9 6),(2,.hall 11 9 8 4),(3,.hall 11 9 8 5),(2,.hall 9 11 8 1),(1,.hall 9 11 8 4),(1,.hall 9 11 8 5),(1,.hall 9 11 8 6),(23,.flex 843 576),(21,.flex 598 320),(4,.flex 532 2048),(9,.flex 265 2048),(7,.link 3 false true),(22,.link 9 true true),(16,.link 3 true true),(1,.link 10 true true),(13,.link 8 false true),(3,.link 9 false true),(8,.link 10 false true)]
def lo277 : Cell → ℤ := ![0,0,0,0,0,0,0,0,(-74),(-40),0,(-35),0,0,0]
def cert278 : Certificate := [(49,.rooted 2),(10,.rooted 8),(4,.rooted 11),(1,.hall 8 9 11 4),(3,.hall 9 8 11 3),(5,.hall 9 8 11 4),(16,.hall 9 8 11 5),(13,.hall 11 8 9 7),(5,.hall 8 11 9 2),(1,.hall 9 11 8 4),(4,.flex 850 320),(96,.flex 598 2048),(34,.flex 854 320),(59,.flex 834 320),(87,.link 8 true true),(102,.link 3 false true),(77,.link 9 true true),(129,.link 3 true true),(87,.link 10 true true),(45,.link 8 false true),(151,.link 9 false true),(45,.link 10 false true)]
def lo278 : Cell → ℤ := ![0,483,600,441,480,0,42,0,26,(-304),0,(-460),0,0,0]
end PentagonIndependent

-- Family

namespace PentagonIndependent
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock0 : ℕ → Certificate
  | 0 => cert0
  | 1 => cert1
  | 2 => cert2
  | 3 => cert3
  | 4 => cert4
  | 5 => cert5
  | 6 => cert6
  | 7 => cert7
  | 8 => cert8
  | 9 => cert9
  | 10 => cert10
  | 11 => cert11
  | 12 => cert12
  | 13 => cert13
  | 14 => cert14
  | 15 => cert15
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock1 : ℕ → Certificate
  | 0 => cert16
  | 1 => cert17
  | 2 => cert18
  | 3 => cert19
  | 4 => cert20
  | 5 => cert21
  | 6 => cert22
  | 7 => cert23
  | 8 => cert24
  | 9 => cert25
  | 10 => cert26
  | 11 => cert27
  | 12 => cert28
  | 13 => cert29
  | 14 => cert30
  | 15 => cert31
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock2 : ℕ → Certificate
  | 0 => cert32
  | 1 => cert33
  | 2 => cert34
  | 3 => cert35
  | 4 => cert36
  | 5 => cert37
  | 6 => cert38
  | 7 => cert39
  | 8 => cert40
  | 9 => cert41
  | 10 => cert42
  | 11 => cert43
  | 12 => cert44
  | 13 => cert45
  | 14 => cert46
  | 15 => cert47
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock3 : ℕ → Certificate
  | 0 => cert48
  | 1 => cert49
  | 2 => cert50
  | 3 => cert51
  | 4 => cert52
  | 5 => cert53
  | 6 => cert54
  | 7 => cert55
  | 8 => cert56
  | 9 => cert57
  | 10 => cert58
  | 11 => cert59
  | 12 => cert60
  | 13 => cert61
  | 14 => cert62
  | 15 => cert63
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock4 : ℕ → Certificate
  | 0 => cert64
  | 1 => cert65
  | 2 => cert66
  | 3 => cert67
  | 4 => cert68
  | 5 => cert69
  | 6 => cert70
  | 7 => cert71
  | 8 => cert72
  | 9 => cert73
  | 10 => cert74
  | 11 => cert75
  | 12 => cert76
  | 13 => cert77
  | 14 => cert78
  | 15 => cert79
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock5 : ℕ → Certificate
  | 0 => cert80
  | 1 => cert81
  | 2 => cert82
  | 3 => cert83
  | 4 => cert84
  | 5 => cert85
  | 6 => cert86
  | 7 => cert87
  | 8 => cert88
  | 9 => cert89
  | 10 => cert90
  | 11 => cert91
  | 12 => cert92
  | 13 => cert93
  | 14 => cert94
  | 15 => cert95
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock6 : ℕ → Certificate
  | 0 => cert96
  | 1 => cert97
  | 2 => cert98
  | 3 => cert99
  | 4 => cert100
  | 5 => cert101
  | 6 => cert102
  | 7 => cert103
  | 8 => cert104
  | 9 => cert105
  | 10 => cert106
  | 11 => cert107
  | 12 => cert108
  | 13 => cert109
  | 14 => cert110
  | 15 => cert111
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock7 : ℕ → Certificate
  | 0 => cert112
  | 1 => cert113
  | 2 => cert114
  | 3 => cert115
  | 4 => cert116
  | 5 => cert117
  | 6 => cert118
  | 7 => cert119
  | 8 => cert120
  | 9 => cert121
  | 10 => cert122
  | 11 => cert123
  | 12 => cert124
  | 13 => cert125
  | 14 => cert126
  | 15 => cert127
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock8 : ℕ → Certificate
  | 0 => cert128
  | 1 => cert129
  | 2 => cert130
  | 3 => cert131
  | 4 => cert132
  | 5 => cert133
  | 6 => cert134
  | 7 => cert135
  | 8 => cert136
  | 9 => cert137
  | 10 => cert138
  | 11 => cert139
  | 12 => cert140
  | 13 => cert141
  | 14 => cert142
  | 15 => cert143
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock9 : ℕ → Certificate
  | 0 => cert144
  | 1 => cert145
  | 2 => cert146
  | 3 => cert147
  | 4 => cert148
  | 5 => cert149
  | 6 => cert150
  | 7 => cert151
  | 8 => cert152
  | 9 => cert153
  | 10 => cert154
  | 11 => cert155
  | 12 => cert156
  | 13 => cert157
  | 14 => cert158
  | 15 => cert159
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock10 : ℕ → Certificate
  | 0 => cert160
  | 1 => cert161
  | 2 => cert162
  | 3 => cert163
  | 4 => cert164
  | 5 => cert165
  | 6 => cert166
  | 7 => cert167
  | 8 => cert168
  | 9 => cert169
  | 10 => cert170
  | 11 => cert171
  | 12 => cert172
  | 13 => cert173
  | 14 => cert174
  | 15 => cert175
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock11 : ℕ → Certificate
  | 0 => cert176
  | 1 => cert177
  | 2 => cert178
  | 3 => cert179
  | 4 => cert180
  | 5 => cert181
  | 6 => cert182
  | 7 => cert183
  | 8 => cert184
  | 9 => cert185
  | 10 => cert186
  | 11 => cert187
  | 12 => cert188
  | 13 => cert189
  | 14 => cert190
  | 15 => cert191
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock12 : ℕ → Certificate
  | 0 => cert192
  | 1 => cert193
  | 2 => cert194
  | 3 => cert195
  | 4 => cert196
  | 5 => cert197
  | 6 => cert198
  | 7 => cert199
  | 8 => cert200
  | 9 => cert201
  | 10 => cert202
  | 11 => cert203
  | 12 => cert204
  | 13 => cert205
  | 14 => cert206
  | 15 => cert207
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock13 : ℕ → Certificate
  | 0 => cert208
  | 1 => cert209
  | 2 => cert210
  | 3 => cert211
  | 4 => cert212
  | 5 => cert213
  | 6 => cert214
  | 7 => cert215
  | 8 => cert216
  | 9 => cert217
  | 10 => cert218
  | 11 => cert219
  | 12 => cert220
  | 13 => cert221
  | 14 => cert222
  | 15 => cert223
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock14 : ℕ → Certificate
  | 0 => cert224
  | 1 => cert225
  | 2 => cert226
  | 3 => cert227
  | 4 => cert228
  | 5 => cert229
  | 6 => cert230
  | 7 => cert231
  | 8 => cert232
  | 9 => cert233
  | 10 => cert234
  | 11 => cert235
  | 12 => cert236
  | 13 => cert237
  | 14 => cert238
  | 15 => cert239
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock15 : ℕ → Certificate
  | 0 => cert240
  | 1 => cert241
  | 2 => cert242
  | 3 => cert243
  | 4 => cert244
  | 5 => cert245
  | 6 => cert246
  | 7 => cert247
  | 8 => cert248
  | 9 => cert249
  | 10 => cert250
  | 11 => cert251
  | 12 => cert252
  | 13 => cert253
  | 14 => cert254
  | 15 => cert255
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock16 : ℕ → Certificate
  | 0 => cert256
  | 1 => cert257
  | 2 => cert258
  | 3 => cert259
  | 4 => cert260
  | 5 => cert261
  | 6 => cert262
  | 7 => cert263
  | 8 => cert264
  | 9 => cert265
  | 10 => cert266
  | 11 => cert267
  | 12 => cert268
  | 13 => cert269
  | 14 => cert270
  | 15 => cert271
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificateBlock17 : ℕ → Certificate
  | 0 => cert272
  | 1 => cert273
  | 2 => cert274
  | 3 => cert275
  | 4 => cert276
  | 5 => cert277
  | 6 => cert278
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def certificateAt (i : ℕ) : Certificate := match i/16 with
  | 0 => certificateBlock0 (i%16)
  | 1 => certificateBlock1 (i%16)
  | 2 => certificateBlock2 (i%16)
  | 3 => certificateBlock3 (i%16)
  | 4 => certificateBlock4 (i%16)
  | 5 => certificateBlock5 (i%16)
  | 6 => certificateBlock6 (i%16)
  | 7 => certificateBlock7 (i%16)
  | 8 => certificateBlock8 (i%16)
  | 9 => certificateBlock9 (i%16)
  | 10 => certificateBlock10 (i%16)
  | 11 => certificateBlock11 (i%16)
  | 12 => certificateBlock12 (i%16)
  | 13 => certificateBlock13 (i%16)
  | 14 => certificateBlock14 (i%16)
  | 15 => certificateBlock15 (i%16)
  | 16 => certificateBlock16 (i%16)
  | 17 => certificateBlock17 (i%16)
  | _ => []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock8 : ℕ → Cell → ℤ
  | 2 => lo130
  | 3 => lo131
  | 4 => lo132
  | 5 => lo133
  | 6 => lo134
  | 7 => lo135
  | 8 => lo136
  | 9 => lo137
  | 10 => lo138
  | 11 => lo139
  | 12 => lo140
  | 13 => lo141
  | 14 => lo142
  | 15 => lo143
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock9 : ℕ → Cell → ℤ
  | 0 => lo144
  | 1 => lo145
  | 2 => lo146
  | 3 => lo147
  | 4 => lo148
  | 5 => lo149
  | 6 => lo150
  | 7 => lo151
  | 8 => lo152
  | 9 => lo153
  | 10 => lo154
  | 11 => lo155
  | 12 => lo156
  | 13 => lo157
  | 14 => lo158
  | 15 => lo159
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock10 : ℕ → Cell → ℤ
  | 0 => lo160
  | 1 => lo161
  | 2 => lo162
  | 3 => lo163
  | 4 => lo164
  | 5 => lo165
  | 6 => lo166
  | 7 => lo167
  | 8 => lo168
  | 9 => lo169
  | 10 => lo170
  | 11 => lo171
  | 12 => lo172
  | 13 => lo173
  | 14 => lo174
  | 15 => lo175
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock11 : ℕ → Cell → ℤ
  | 0 => lo176
  | 1 => lo177
  | 2 => lo178
  | 3 => lo179
  | 4 => lo180
  | 5 => lo181
  | 6 => lo182
  | 7 => lo183
  | 8 => lo184
  | 9 => lo185
  | 10 => lo186
  | 11 => lo187
  | 12 => lo188
  | 13 => lo189
  | 14 => lo190
  | 15 => lo191
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock12 : ℕ → Cell → ℤ
  | 0 => lo192
  | 1 => lo193
  | 2 => lo194
  | 3 => lo195
  | 4 => lo196
  | 5 => lo197
  | 6 => lo198
  | 7 => lo199
  | 8 => lo200
  | 9 => lo201
  | 10 => lo202
  | 11 => lo203
  | 12 => lo204
  | 13 => lo205
  | 14 => lo206
  | 15 => lo207
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock13 : ℕ → Cell → ℤ
  | 0 => lo208
  | 1 => lo209
  | 2 => lo210
  | 3 => lo211
  | 4 => lo212
  | 5 => lo213
  | 6 => lo214
  | 7 => lo215
  | 8 => lo216
  | 9 => lo217
  | 10 => lo218
  | 11 => lo219
  | 12 => lo220
  | 13 => lo221
  | 14 => lo222
  | 15 => lo223
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock14 : ℕ → Cell → ℤ
  | 0 => lo224
  | 1 => lo225
  | 2 => lo226
  | 3 => lo227
  | 4 => lo228
  | 5 => lo229
  | 6 => lo230
  | 7 => lo231
  | 8 => lo232
  | 9 => lo233
  | 10 => lo234
  | 11 => lo235
  | 12 => lo236
  | 13 => lo237
  | 14 => lo238
  | 15 => lo239
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock15 : ℕ → Cell → ℤ
  | 0 => lo240
  | 1 => lo241
  | 2 => lo242
  | 3 => lo243
  | 4 => lo244
  | 5 => lo245
  | 6 => lo246
  | 7 => lo247
  | 8 => lo248
  | 9 => lo249
  | 10 => lo250
  | 11 => lo251
  | 12 => lo252
  | 13 => lo253
  | 14 => lo254
  | 15 => lo255
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock16 : ℕ → Cell → ℤ
  | 0 => lo256
  | 1 => lo257
  | 2 => lo258
  | 3 => lo259
  | 4 => lo260
  | 5 => lo261
  | 6 => lo262
  | 7 => lo263
  | 8 => lo264
  | 9 => lo265
  | 10 => lo266
  | 11 => lo267
  | 12 => lo268
  | 13 => lo269
  | 14 => lo270
  | 15 => lo271
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def floorsBlock17 : ℕ → Cell → ℤ
  | 0 => lo272
  | 1 => lo273
  | 2 => lo274
  | 3 => lo275
  | 4 => lo276
  | 5 => lo277
  | 6 => lo278
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def floorsAt (i : ℕ) : Cell → ℤ := match i/16 with
  | 8 => floorsBlock8 (i%16)
  | 9 => floorsBlock9 (i%16)
  | 10 => floorsBlock10 (i%16)
  | 11 => floorsBlock11 (i%16)
  | 12 => floorsBlock12 (i%16)
  | 13 => floorsBlock13 (i%16)
  | 14 => floorsBlock14 (i%16)
  | 15 => floorsBlock15 (i%16)
  | 16 => floorsBlock16 (i%16)
  | 17 => floorsBlock17 (i%16)
  | _ => fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def ruleBlock : ℕ → ℕ
  | 0 => 0x10080402010080402010080006000000002010080000000000000010080402010080000000000000000000000010080402010080402010000000000000000000000000000000042
  | 1 => 0x10a4e42068341a030880c060320c9a22110180c06030180c06030180c060b8180c060100804020100904170b85c0c06030180c06
  | 2 => 0x4f02814000000000000000000000000000008843a18381c0e0703802010080402010080400000000000000000000000000000
  | 3 => 0x3200000000000000000000234643219000000000000000000000000000000000000231168a448402010080402000000000000000000000
  | 4 => 0x142a04fa793a9c4da6800000000000000000132234c0582c1611a5c2c160b2592a94498582c160b0582c000d80000004906c361b00000000000001229047a38361b0d86c361b
  | 5 => 0x10080000000000000000000042030180c06030180c060100804000000166b228ac44c261301d60af5701c0e070381d5aac55aa952a80729c1c0e072994aa4518381c0e070381ca2
  | 6 => 0x5000000005028000a00000000000000140a00000000000000000000000000000000080402000000000000000000000000000000000000000000002
  | 7 => 0x60000000170100804000000000000005c04020100804020000804000000000000000000000005c2e02010080402010000000000000000000000000000000000000000000
  | 8 => 0x10000002028e874b50d0683406030180c065a0180c06030180c060301800060300000000b8180c06000000000000002e170b85c0402010080402000000000000000000000000000
  | 9 => 0x140a00000004e05028140000000000000138140a05028140a020281400000000000000000000001389c0a05028140a02000080000
  | 10 => 0xb00000002b058001600000000000002dca62b158000000000000000000000000000000000002d8381c0e0400410010082000000000000000000000
  | 11 => 0x28140a55028140a05028140a05028140a051188d86232188c46c2070001cc1602fd7c000000000000000000bd0000000bc2a06c5800000000000002ed74b95c0400010000002000
  | 12 => 0x700000000000000cd6632d940e0003800000702d920b0002d900b0582c000000000000063b198ac40582c160b0582c0000000000000000000000028140a050295c0a05028140a05
  | 13 => 0x38b5ba070381db8db2db681ed90783c1ed86b969ac0f0783c160f078743a3b02875aa58028743a4403b500e070381da6070381da4d1073400e070381c0e0703b3c0000003381c0e
  | 14 => 0x100804000100004020100402010482402010080002000085c04010100800020000004020100800020000804020000000000000000002e9705ae007b7c1e0f078743a26283780e07
  | 15 => 0xa02010080002000080000000000000000000002010080000000000000000603001008043018008600a05010080406030d00c0601008040201030260c1a04c0413010080402
  | 16 => 0x178085e000000000000005c04020100000000000000020100804000100000020000000000000000000000002180080402180480412241201448000000000000009c0a02028140005
  | 17 => 0x1a89c0a050289c0a050280000000000000050280804020100830181d8140a1a308180c06030185c601a00000000301800060b8080402000000000000004a3d0f0043c5f098002652
  | 18 => 0x3239800000039400000039036000d800000000000002531b8c0e0003b88000000384160b05800000000000001c0800820000000000000000000000000000000000000180c1883000
  | 19 => 0x2024020f038b5de0f7703c1e0f0e8740e077681c0e0703bb00e0003bac1c0007125d4e90582c16e80582c160000000000000194ac05028140a05028140a051181c72e7000000025
  | 20 => 0x4824263401030900c0604c020c010080402010080201008040201048040201008040201008241201048240209008041202010100404010100402010040201008040201008040204
  | 21 => 0x10080002000000000000000201008040201008c0020100890120104878021e008043c24048081209000240000048080402000080002000000030120c00230120900224
  | 22 => 0x12894d8f0228508a6b1a8246a05028140a02011a8d23b1708c0c013419c0e0003930000000008000000004020118004020124198021e2f04c0013038000e000001c0402000080000
  | 23 => 0x1507802280080450090481004090102404020103c0e07071241e0b00000006f370140a07001b45c0000000001000000002512bc9e22d000b45e00000002000000000000000000000
  | 24 => 0x8006033811c02201e0a0022809878121e010000000000000000230a854011502412090480804011e04c040c1000c1828008a01828008a026130104c0402000001801230305401
  | 25 => 0x1a0f80000030187c3e000007c781e048780000000000000000001809001d000000191c3e73000000000001c8e2051007c5c00
  | 26 => 0x12c0c22110080402010080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 27 => 0x7a0703802010080402000000000000000000000000000000000000000000000000e80c1a030683406030180c06798180c06030180c06030180006000000006010080400
  | 28 => 0x2c167f8582c16003f80000003f5f8fb7d00000000000000000000000007c800000000000000000001f0f77b3d40000000402010000000000000000000000000000028000000
  | 29 => 0x30080402010984d070381c88078301c0e07038380e0703c141d048181c0e070381c0e00000020501800000000070380000000000000
  | 30 => 0x2010080402010080400000000000000000000000000000000000000000000000028000000000000000010000000000000000000000000000000000
  | 31 => 0x3400030000c06030180000030000000030000000000000022010080400000000000000000000000000000000080000000000000000000002010080400
  | 32 => 0xb00000000015800160b000000000000003810080400000000000000000000000000000000000000005000140000000000a05028140000000000000000140a02010080402
  | 33 => 0x582c000b05c28160b058000000000000005028140a05028140a05028140a050281486001c8021200000380000000000000160000000000000108080405800000000000000000000
  | 34 => 0x402010080402010080002000000400001683c3a2603c380e070383e1a0f079643a1d028140a0703c300e070381c660000002160e070380000000000000
  | 35 => 0x28140406030180002000000402010080000048080400010000000010080000000000000000040201008000201010040201000000000000000402000000000000000000000000000
  | 36 => 0x10080400000000000000000000000000000000000001008040201048240009000140a02028000000000000002010000000000000000000000002000000000000000000008040201
  | 37 => 0x28140002010000000000000a1a038180c00000005c00000000006000000000010000000000000000000000201060000007098000000000000000000000402000080000000000000
  | 38 => 0xe0f0582c000b028140a05028140e070700000000380000000000058000000000000000000001e8f40000000ac000000000200b0002c00000000000000c0600a00000000a05
  | 39 => 0x80402010080402010201004020200002010080406030180c06010080402010080402010080406030080402010080c02030080402010080402010080402010081c1e050381c6600
  | 40 => 0x80402010080402010080402010080402010080402010080804040001002040200408000000800000000000000000000010080402010080c0201008040201008040203008040201
  | 41 => 0x80410030080c06030180c060309818040c008041813000100400000000000008040209008040801008040201010240209020000800008100402000000000000000000008040201
  | 42 => 0x10080402010082402010082412010482404020000000000000002010080402010080402010080412010082412090080402030180c06010080402030080402080180c0601
  | 43 => 0x10a0d40a050000006250a05028110189422110182010030181c0e000084c0e000380000000000000000000418010080412130084c0400000000000000080000000000000
  | 44 => 0x9004181200848180a0085008090183006030180c06030180c18030086406030180c020c09004020100804020405010080a05128000b0284422070007c000000000001f170bc0002
  | 45 => 0x9804140a0082800020000008000200000000000402030180402010080c021200804020a0080414010082808040200408010200004020000006030080c06030180c0201008300601
  | 46 => 0x900c180c0084824360180c6c030400c06030180c06080400c06030182006030180c02030180c02030180c10030402006080400c1004008301400000000001008041801008281409
  | 47 => 0x180c06030183006011000c06030080402120903028010a02406031000c06030180c06030188006031000c06030080c06030180c06030180c0603060300220018040601018480603
  | 48 => 0x180c06030180c06030402010080402000010f80000000000006010084c8202000000e000000000030180c06030080c0201008801801008a81209008a812090000c06030180c0603
  | 49 => 0x3c0003019d428140280c06030180c6e030a05006030180c06110180c06030180c0603018dc10031b84428360180c6c110180c22030180c06030882006030400c06030180c1003
  | 50 => 0x6048040100810140402000000c00848020a00828080a01830100c0904828190400c3208060640276089dc22110884406110880c06030892822110884422080404406030180c0611
  | 51 => 0x182010030182010080402000030187c3e130000c060309034283e0480c06030180c180301848100c06804240c0906432080182032080182006030400c0608060201012040202408
  | 52 => 0x40c44208040841b0f3d8c46231108844221040201a08068c40603018200603018fc1a14040200603041e010080400c06080180c103f068201a0d3d020f208018200608040201008
  | 53 => 0x700d20064700d890e01a0d1c0341a0d068341b1106a001a0d068341a0d04034fe4004020800d06820320d0c86410080c86432010c9f843103e884427c
  | 54 => 0x700402000000000000000000000000000000003406030180c06000000400000000022010080400000000000000000000000000000000000000000000000000000000000000000
  | 55 => 0x4001301c0f160381c0e008a8001c000000000000b00228000000000000000000000044c0010080000000000000000000000000
  | 56 => 0x180000000000400000000000000000000000000000000000000000000400000000000000000000000080400000000000000000000000000000000000000000000000000000000
  | 57 => 0x1600000000000000000000000000002c0000000000000080000402000000000000000000000000000028000000000000000010080000000000000000000000030000c00000000000
  | 58 => 0x80000000000000000000000000000000000000201008040200008040000000000e0f0281c0e3300000000b0002c000b058000a00028140a050001c000e000000000000000000
  | 59 => 0x28000000000000400000000000000000000000040200000000002000000400000000000000000001010000000000000000000000000000000000000000000008040000008000001
  | 60 => 0x58140000000000000000000000058000000000140a00000080000000000000000000002000000000000000201000000000010000000000000000000000000000000000000040201
  | 61 => 0x80402030080402010080402010080414150081008040101000010080406030180c02030180c0603008542a15008040401008040201008040201008100201008280201020100807
  | 62 => 0x8000000000000000000000201008040202008040801008040000000000000010000000000040201008040201008040201008280201008040804000000400000100000008040201
  | 63 => 0x202814041480000000280c00000080000000000000010480400000001c00000000000010080402010080004040000402010080402010480402010180c02010080c0000000040201
  | 64 => 0x180c06370180c4212090fc000101010000000804020100804040202000000001804020100804020a0081014040000c06010180c02120082808040000c0204010080401008101404
  | 65 => 0x1a080180c0603040341a030180c02010080408030180c06030180c06030180c00010600002010080406030180406010180c020d0180428030180c0601
  | 66 => 0xe0e000000000000002000000000000000000400000000000000000000030000000000000400000000000000000000000000000
  | 67 => 0x140000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 68 => 0x20100000000000000000000000000000000000000000000000000000000000000000000000100000020000000000000000000000000000000004020100004020000000000b
  | 69 => 0x804020400808080000004060a0a8101404020000204008000404000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000
  | 70 => 0xa80c0203008040200008040802020100001050100404000000000008040000000000000008040200010080000008040203
  | 71 => 0x148540804000040200008100804008000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000
  | 72 => 0x10080402010000000000000000000000000000000000000000000000000000000a40800000000000000000000000000000000005229
  | 73 => 0x4400110000002010000000000000000000000002000000000000000000010080400000000000000000000000000000000080000000000000000080402
  | 74 => 0x80402010100408000000000020000000000000000000000002010080402010080402010080400010100408010000800071981c003900000000016000000000000000000000562f
  | 75 => 0x1008040201010240000048000002010000000000000000000080000000000000000000000000000201008040209008080400000080402000080000000000201
  | 76 => 0x20040201008000e0f0781400000000000000000000000000800000000000000a0604e00000000402000000000000500000000000000000040013000000400000000000000080000
  | 77 => 0x40201010100201000000000008040201008040201008040201008040204008100204000040204000000000020000000000040201008040201008040204020080201008040201
  | 78 => 0x50000804010000001008280201020100801020040000000500000008000001048040200000000000000000000008040201048240201010240000000000000000040201008241204
  | 79 => 0x40000008040000008040001000040201008040201008080000000040201020041404
  | 80 => 0x8040201008040201008040200000040201008000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 81 => 0x400000000000000000000000000000000000001008040201008000000000000000008000000000000000000040201008000200008000000000000000000000000000000001
  | 82 => 0xa80c02150505408010080402010080402010081002010200402010000000000000000000003c0000000000000000000000000000200000000000000000000000000000008040201
  | 83 => 0x1000000400000000000004020100804020100804020100810020200008000000000020100804020100804020100804020100804020a0080402040201004010080c02030080c0601
  | 84 => 0x2004020a00804020a00828080105004140a0a8100000018000001000000000000000201008040004010000000008040201008040201008040201018040201018000000008040201
  | 85 => 0x80406030085006030180c0203018041a03018347c3e0000002010080400000080406010080402030080414010200006030080402010080c0601008041415050280801008040204
  | 86 => 0x10030180c10010180406010080402010500402010501006030180c0603018340603000040201008040603
  | 87 => 0x200000000000000000000000000000008040201008000000000000000000000001008040201008040201008040200000000000000000000000000000000000000000000000
  | 88 => 0x8280601020100804020100201000000201020100802020080204000000000000000000000000000000000000000000000000040201000000000000000000000000001008040201
  | 89 => 0xa80c0603000040001008041401020080204000101404020100800008000001008040000008040201008041404020100000008040200000000201008040201008040800000000203
  | 90 => 0x8100204008100804020100000148280002000100804000000000000000000008000000000000000000000201000000002008000000000000000000000000000000000000000004
  | 91 => 0x8040801008100201000100001008040201008040804021042a010a8040804008100804020100000000000000008100004000000000008040204008000801010100800020540204
  | 92 => 0x100000000000000008040201000100804020100200000040804008100204020100200008040215050100801020000000008040001000000001008040201008040000008040201
  | 93 => 0x1804020401010080401828080402000020100800000100804060100804140a008100001000a40201008100801020080204020102a04020105241020100804020000000000000204
  | 94 => 0x8100804008100881020100201000040204020000200000282a03050280201
  | _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ruleIndex (i : ℕ) := (ruleBlock (i/64) >>> (9*(i%64)))%512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodFormat (k : ℕ) : Bool := admissible (certificateAt k) &&
  (decide (130 ≤ k) || (certificateAt k).all fun w => coarseRow w.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodCase (i : ℕ) : Bool :=
  let k := ruleIndex i
  let s := packedSize (PentagonCover.hardKey i)
  if k<130 then qCoarse s (certificateAt k) else qStrong s (certificateAt k) (floorsAt k)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodStep (i : ℕ) : Bool := decide (6044 ≤ i) || goodCase i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def band (f : ℕ → Bool) (w b : ℕ) := (List.range w).all fun j => f (b*w+j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem band_at {f : ℕ → Bool} {w b j : ℕ} (h : band f w b = true) (hj : j < w) : f (b*w+j)=true :=
  (List.all_eq_true.mp h) j (List.mem_range.mpr hj)

end PentagonIndependent

-- Frozen

namespace PentagonIndependent
open Finset

def factorCell (e : EIx) := cix ((0x670560950890780cbaed >>> (4*e.val))%16)
private theorem triData : ∀ i : Phase,
    factorCell (tri0 i)=excCell i ∧ factorCell (tri1 i)=coreCell (i+3) ∧
    factorCell (tri2 i)=coreCell (i+2) ∧ tri0 i ≠ tri1 i ∧ tri0 i ≠ tri2 i ∧ tri1 i ≠ tri2 i := by decide +kernel

private theorem atom_affine (r : ProofRow) (co : coarseRow r=true) (s : Cell → ℕ) (e : EIx) :
    r.ec s e = r.ec (fun _ => 0) e +
      (r.ec (fun _ => 1) e-r.ec (fun _ => 0) e)*(s (factorCell e) : ℤ) := by
  cases r <;> try contradiction
  all_goals try simp [ProofRow.ec]
  case tri i =>
    obtain ⟨p,q,r,x,y,z⟩ := triData i
    by_cases a : e=tri0 i
    · subst e; simp [x,y,p]
    by_cases b : e=tri1 i
    · subst e; simp [x.symm,z,q]
    by_cases c : e=tri2 i
    · subst e; simp [y.symm,z.symm,r]
    · simp [a,b,c]

private theorem affine (L : Certificate) (co : L.all (fun wr => coarseRow wr.2)=true)
    (s : Cell → ℕ) (e : EIx) : eWeight L s e=eWeight L (fun _ => 0) e +
      (eWeight L (fun _ => 1) e - eWeight L (fun _ => 0) e)*(s (factorCell e) : ℤ) := by
  induction L with
  | nil => simp [eWeight,wsum]
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp only [List.all_cons,Bool.and_eq_true] at co
    change (w:ℤ)*r.ec s e + eWeight L s e = _
    rw [atom_affine r co.1, ih co.2]
    change _ = ((w:ℤ)*r.ec (fun _ => 0) e + eWeight L (fun _ => 0) e) +
      (((w:ℤ)*r.ec (fun _ => 1) e + eWeight L (fun _ => 1) e) -
       ((w:ℤ)*r.ec (fun _ => 0) e + eWeight L (fun _ => 0) e)) * _
    ring

/-- Two evaluations with constant sizes determine every edge coefficient of
these 130 combinations of the basic inequalities. -/
structure Frozen where
  base : ℕ
  slope : ℕ

def packedDigit (p n : ℕ) := (p >>> (12*n))%4096
def cBase (F : Frozen) (e : EIx) : ℤ := (packedDigit F.base e.val : ℤ)-1024
def cSlope (F : Frozen) (e : EIx) : ℤ := packedDigit F.slope ((0x55044033022011032154 >>> (4*e.val))%16)

def freezeOK (F : Frozen) (L : Certificate) : Bool := (List.finRange 40).all fun e =>
  decide (cBase F e=wsum L (fun r => qec r (fun _ => 0) e)) &&
  decide (cBase F e+cSlope F e=wsum L (fun r => qec r (fun _ => 1) e))

def frozenEdge (F : Frozen) (s : Cell → ℕ) (e : EIx) :=
  let z := cBase F e + cSlope F e*(s (factorCell e) : ℤ)
  if 20 ≤ e.val ∨ z < 0 then z*((s (fastPair e).1*s (fastPair e).2 : ℕ) : ℤ) else 0

private theorem frozenEdge_eq (F : Frozen) (L : Certificate) (s : Cell → ℕ)
    (ok : freezeOK F L = true) (co : L.all (fun w => coarseRow w.2)=true) (e : EIx) :
    frozenEdge F s e=edgeLower s L e := by
  have h := List.all_eq_true.mp ok e (by simp)
  simp only [Bool.and_eq_true,decide_eq_true_eq,qec_eq] at h
  change cBase F e = eWeight L (fun _ => 0) e ∧ cBase F e+cSlope F e=eWeight L (fun _ => 1) e at h
  have he : eWeight L s e=cBase F e+cSlope F e*(s (factorCell e) : ℤ) := by
    rw [affine L co s e, ←h.1, ←h.2]; ring
  simp [frozenEdge,edgeLower,edgeCap,fastPair_eq,he]

def frozenTest (F : Frozen) (s : Cell → ℕ) (L : Certificate) := decide (budget L s < sumE (frozenEdge F s))

theorem frozenTest_eq (F : Frozen) (s : Cell → ℕ) (L : Certificate)
    (ok : freezeOK F L = true) (co : L.all (fun w => coarseRow w.2)=true) : frozenTest F s L=testCoarse s L := by
  simp [frozenTest,testCoarse,funext (frozenEdge_eq F L s ok co)]

end PentagonIndependent

-- FrozenData

namespace PentagonIndependent
private def frozenBlock0 : ℕ → Frozen
  | 0 => ⟨0x3fb3fb3fb4003fb4003fb3fb4003fa4003fb3fa4003fb3fb3fb3fb3fa3fb3fb3fb4003fa3fb4003f04003fb3fb3fa4004003f03fb4003fb4003fa3fb,0x1000000⟩
  | 1 => ⟨0x3fd4004004004004003fd3fc3fd3fc4003fc4004003fc3fd4004003fc3fc3f93fc4003fc3fd4003f83fd3fc3fc3fc4003fd3fc4004003fd3fc4003fc,0x1001000⟩
  | 2 => ⟨0x3f23f23f24004004003f23f24003f64003f83f64003f83f23f23f23f63f83f23f84003f63f24003e04003f23f83f64003f23ee4004003f24003f63f8,0x5000000002000000⟩
  | 3 => ⟨0x4004003fa4004004003fc3fa4003fa4003fb4003fc3fb3fc4004003fa3fb3fa3f74003fa3fc4003fb3fa4003f73fa4003fc3fb4003fc4003fa4003fb,0x1000⟩
  | 4 => ⟨0x3744004004003e74003433c93743744003c83ab40039737440040037439733d39740037434340033c3743c939737440035b35b3e83cf3743c93ab3c8,0x23000031023037000⟩
  | 5 => ⟨0x3f93f93f94003f94004003f94003fc4003f33fc4003fa3f93f93f93fc3fa3f93fa4003fc4004003f64003f93fa3fc4004003ef4003f93f94003fc3f3,0x1000000⟩
  | 6 => ⟨0x3f93f93f94003f94004003f94003f94003f53f94003fc3f93f93f93f93fc3f93fc4003f94004003f54003f93fc3f94004003ee4003f93f94003f93f5,0x1000000⟩
  | 7 => ⟨0x3fc3fc3fc4003fc4004003fc4003f94003f63f94003fa3fc3fc3fc3f93fa3fc3fa4003f94004003f34003fc3fa3f94004003ef4003fc3fc4003f93f6,0x1000000⟩
  | 8 => ⟨0x3fa3fa3fa3fa4004003fb4003fa3fa4003fb4003fb3fb3fb3fa3fa3fa3fb4003f03fa3fa3fb4003fb3fa4003f04003fa3fb3fb4003fb4003fa4003fb,0x1000⟩
  | 9 => ⟨0x3d33fa3d34003fa4003d93ec3d93dc4003d63ea4003dc3d33fa3fa3dc3dc3c53dc4003dc3d94003914003c53dc3dc4003d93cc4003fa3d33e63ea3d6,0x900d000⟩
  | 10 => ⟨0x3d93ea3e23ea4004003c43e23d93cc4003d34003eb3e93c44004003e23d33bb3d44003e23ae3ea3d33bb4003d43cc4003c43d34003eb3d93e23ea3e9,0xb00000000d00f000⟩
  | 11 => ⟨0x3fa3fa3fa4003fa4004003fa4003fb4003f43fb4003fa3fa3fa3fa3fb3fa3fa3fa4003fb4004003f54003fa3fa3fb4004003ef4003fa3fa4003fb3f4,0x1000000⟩
  | 12 => ⟨0x3fb4003fb4004004003fb3fb3fb3fb4003fc4004003fc3fb4004003fb3fc3f63fc4003fb3fb4003fc3f64003fc3fb4003fb3fc4004003fb3fb4003fc,0x2000001001000⟩
  | 13 => ⟨0x4003fc3fc4004004003fa4003fc3fc4003fa4003fa3fa3fa3fc3fc3fc3fa3fc3f44003fc3fa4003fa3fc4003f43fc4003fa3fa4003fa4003fc4003fa,0x2000000000001000⟩
  | 14 => ⟨0x3fb3fb3fb4003fb4004003fb4003f94003f53f94003fa3fb3fb3fb3f93fa3fb3fa4003f94004003f34003fb3fa3f94004003ee4003fb3fb4003f93f5,0x1000000⟩
  | 15 => ⟨0x4003fb4004003fb4003fb3fb4003fb4003f83fb4003f83fb3fb3fb3fb3f84003f33fb3fb3fb4003f33fb4003f83fb4004003ee3fb4003fb4003fb3f8,0x1000000⟩
  | _ => ⟨0,0⟩
private def frozenBlock1 : ℕ → Frozen
  | 0 => ⟨0x3f93f93f94003f54003f43f94003fa4004003fa4003fb3f93f93f93fa3fb3f93fb4003fa3f44003f34003f93fb3fa4003ee4003fa3fb3f94003fa400,0x1000000⟩
  | 1 => ⟨0x3fa3fa3fa3fa4004003fc4003fa3fa4003fa4003fc3fa3fc3fa3fa3fa3fa4003f03fa3fa3fc4003fa3fa4003f04003fa3fc3fa4003fc4003fa4003fa,0x1000⟩
  | 2 => ⟨0x3fa3fa3f43fa4004004003fa4003f44003e54003eb3f43f13fa3fa3f43f43fa3df4003f44004003e53fa4003e53fa3fa3f13f43f13fa3fa3f44003e5,0x2003000⟩
  | 3 => ⟨0x3f63f23f64004004003f63f04003f64003f83fc4003f83f63f63f63f63f83f03f84003fa3f23fc3e44003f03f83f64003f63f44004003f63fa3fc3f8,0x2003000⟩
  | 4 => ⟨0x3fc4003fd4004004003fc3fd3fc3fd4003fb4004003fb3fc4004003fd3fb3f93fb4003fd3fc4003fb3f94003fb3fd4003fc3fb4004003fc3fd4003fb,0x1001000⟩
  | 5 => ⟨0x4003fd4003fd4004003fd4003fd3fd3fd3fd4003fd4003fd3fd4004003fd3fd3fd4003fa3fd4003fd3fd4003fd3fa4003fd3fd4003fd4003fd3fd400,0x1000001001001000⟩
  | 6 => ⟨0x3fb3fb3fb4004004003fb3f64003f74003fb3f24003fb3fb3fb3fb3f73fb3f63fb4003f73fb4003ed4003f63fb3f74003fb3f74004003fb3fb3f23fb,0x1000000⟩
  | 7 => ⟨0x3f73f73f74003f74004003f74003f64003f33fa4004003f73f73f73fa3fc3f74004003f64004003f64003f73fc3fa3fc4003ed4003f73f74003f63f7,0x1000000⟩
  | 8 => ⟨0x3a93c93c94003f14003d83a94003d44003ba3f43f43bd3d53c93c93d43bd3c93913c83d43d84003754003a93c93d44003e43ba3f43f13c93c83f43ba,0xb00e000⟩
  | 9 => ⟨0x3fa3fa3fa4004004003fa4003fa3fa4003fc4003fa3fc3fa3fa3fa3fa3fc4003f03fa3fa3fa4003fc3fa4003f63fa4003fa3fc4003fa4003fa4003fc,0x1000⟩
  | 10 => ⟨0x3f93f93f94003ed4003f53f94003f84004003f84003fc3f93f93f93f83fc3f93fc4003f83f54003f14003f93fc3f84003f43f93f13fc3f94003f8400,0x1000000⟩
  | 11 => ⟨0x3fa3fa3fa4003fa4004003fa4003f44003f53f94004003fa3fa3fa3f93fb3fa4004003f44004003f44003fa3fb3f93fb4003ee4003fa3fa4003f43fa,0x1000000⟩
  | 12 => ⟨0x3f83f83f84003f34004003f84003fb4003f33fb4003fb3f83f83f83fb3fb3f83fb4003fb4004003f64003f83fb3fb4003fb3f33fb3f83f84003fb3f3,0x1000000⟩
  | 13 => ⟨0x4003f53f84003f94004003f94003fc4003f13fc4003f83f93f93f93fc3f84003f13f94003fc3fc3f53f13f83f83fc4004003ed4003f93f94003fc3f1,0x1000000⟩
  | 14 => ⟨0x3f43f43fc4003fc4003f84003f84004003f03ed4003e53f43fc3fc3f13f43f83e54003f84003f83e53f84003f43f13f13f83e54003fc3f43fc3fc3e1,0x3002000⟩
  | 15 => ⟨0x3d43c43d43eb3f04003c73d93dc3d94003c44004003af3dc4004003d93af3ad3b73b03eb3b53c43c93b03ad3c43c43eb3cc3bf3db3eb3dc3d94003c4,0xc00d000⟩
  | _ => ⟨0,0⟩
private def frozenBlock2 : ℕ → Frozen
  | 0 => ⟨0x4003f83e94004004003f43f13f83f14003f44003fc3f43f44004003f13f43f13e83f83e93fc3f83ec3f13f83f03f14003f43f44003fc3f83f14003f4,0x6000000004003000⟩
  | 1 => ⟨0x4003fb3fb3fb4004003fb4003fb3fb4003fa4003fb3fa3fb3fb3fb3fb3fa3fb3f54003fb3fb4003fa3fb4003f04003fb3fb3fa4003fb4003fb4003fa,0x1000⟩
  | 2 => ⟨0x3f83f83f54003f84003f83f84003f94003fc3f94003fc3f83f83f83f93fc3f83fc4003f93f84004003ed3f53fc3f94004003ed3f84003f84003f93fc,0x1000000⟩
  | 3 => ⟨0x3fb3f23fb4003fb4004003fb4003f24003f63f74004003fb3fb3fb3f73fb3fb4004003fb3f73f73f24003fb3fb3f73fb4003ed4003fb3fb4003f23fb,0x1000000⟩
  | 4 => ⟨0x3e24003f74003f74003eb3ec3e33eb4003e33ff4003eb3e23ff3ff3ec3ec3cf3eb4003ec3ea3ff3d83eb3e43ec3ec3ff3eb3e44003f73e23eb4003e4,0x5007000⟩
  | 5 => ⟨0x3fd4003fb4004004003fd3fb3fd3fb4003fb4004003fb3fd4004003fb3fb3f83fb4003fb3fd4003fb3f83f63fb3fb4003fd3fb4004003fd3fb4003fb,0x1001000⟩
  | 6 => ⟨0x3fc3fc3fc4003f94003f93fc4003f84003fc3f84003f93fc3fc3fc3f83f93fc3f94003f83f94003f84003fc3f93f84003f53f83fc3f53fc4003f83fc,0x1000000⟩
  | 7 => ⟨0x3f83f83f84003f84003f83f84003fc4003fb3fc4003fb3f83f83f83fc3fb3f83fb4003fc3f84003ef4003f83fb3fc4004003ef3f84003f84003fc3fb,0x1000000⟩
  | 8 => ⟨0x3eb3cb3e83e03cb4003e03fd4003dd4003cb3eb4003e03eb3eb3eb3fd3c03fd3e04003fd4003e03e03fd4003e03dd4003e03e04003cb3eb3e83cb3ab,0x7008000⟩
  | 9 => ⟨0x4003f44004003f03f43f03f44003ec4004003ec4003f04004003f43ec3f03f43f04003ec3e44003ec3f44003f03ec4003e43ec4003f03f44003ec400,0x3000000004000000⟩
  | 10 => ⟨0x3d43f83dc3f83fc4003d03dc3d43d44003d04004003d43d44004003dc3cc3b03d44003dc3c83f83d03b04003d43d44003d03d04003fc3d43dc3f83d8,0xb00c000⟩
  | 11 => ⟨0x3f93f94004003f94003f93f94003fb4003fb3fb4003fb3f93f93f93fb3fb3f93fb4003fb3f94003f63f94003fb3fb4004003ef3f94003f94003fb3fb,0x1000000⟩
  | 12 => ⟨0x3fa3fa4004003fa4003fa3fa4003fa4003fb3fa4003fb3fa3fa3fa3fa3fb3fa3fb4003fa3fa4003f53fa4003fb3fa4004003ef3fa4003fa4003fa3fb,0x1000000⟩
  | 13 => ⟨0x3fc3fc3fc4003fc4004003fc4003fa4003f53fa4003f93fc3fc3fc3fa3f93fc3f94003fa4004003f34003fc3f93fa4004003ef4003fc3fc4003fa3f5,0x1000000⟩
  | 14 => ⟨0x3d33f43e24004004003f43ec4003f84003f13f64003e73f43f43f43ee3f13db3f83df3f83f44003e53ee3ea3f13ee3f63f43e74004003f43f84003e7,0x3004000⟩
  | 15 => ⟨0x3fa3fa3fa4003fa4003fa3fa4003fb4003fb3fb4003fb3fa3fa3fa3fb3fb3fa3fb4003fb3fa4003f04003fa3fb3fb4004003f03fa4003fa4003fb3fb,0x1000000⟩
  | _ => ⟨0,0⟩
private def frozenBlock3 : ℕ → Frozen
  | 0 => ⟨0x3d43fc3d04003f84003d83d43d83d44003d03fc4003d43d43fc3fc3d43d43ac3d44003d43d84003d43ac4003d43d44003dc3d03fc3fc3d43d03fc3d0,0xb00c000⟩
  | 1 => ⟨0x3fa3fa3fa4004004003fb4003fa3fa4003fa4003fb3fa3fb3fa3fa3fa3fa4003ef3fa3fa3fb4003fa3fa4003f53fa4003fb3fa4003fb4003fa4003fa,0x1000⟩
  | 2 => ⟨0x3f93f93f94003f94004004004003fa4003f43f34003fb3f93f93f93fa3fb4003fb4003fa4004003f54004003fb3fa4004003f54003f93f93f93f33f4,0x1000000⟩
  | 3 => ⟨0x3fb3fb4004003fb4003fb3fb4003fa4003fa3fa4003fa3fb3fb3fb3fa3fa3fb3fa4003fa3fb4003f43fb4003fa3fa4004003ef3fb4003fb4003fa3fa,0x1000000⟩
  | 4 => ⟨0x3fe3fe3fa4003fe4003fc3f64003fa4003fa3fe4003fc3fa3fa3fa3fa3fc3fa3f83fc3f64003fc3fa3f83fe3fc3fa4003fc3f84003fe3fa3fc3fe3fa,0x1002000⟩
  | 5 => ⟨0x3f64004004003f64003f64003f63f84003f63f84003f63f64004003f83f63f63f64003f83f64003ee3f64003f63f84004003e43f64003f64003f83f6,0x5000000002000000⟩
  | 6 => ⟨0x3f93f93f93f94004003fc4003f93f94003fb4003fc3fb3fc3f93f93f93fb4003f03f93f93fc4003fb3f94003f04003f93fc3fb4003fc4003f94003fb,0x1000⟩
  | 7 => ⟨0x3f63f63ec3f64004003f03f64003ec4003ec4003e63ec3f03f63f63ec3ec3f63d24003ec3f04003ec3f64003dc3f63f63f03ec4003e63f63ec4003ec,0x5004000⟩
  | 8 => ⟨0x3fc3fc3f54004004003fa4003fc3fc4003f94003fa3f93fa3fc3fc3fc3f94003ef3fc3fc3fa4004003f53f93f33fc4003fa3f94003fa4003fc4003f9,0x1000⟩
  | 9 => ⟨0x3fb3fb4004003fb4003fb3fb4003f94003fb3f94003fb3fb3fb3fb3f93fb3fb3fb4003f93fb4003f43fb4003fb3f94004003ef3fb4003fb4003f93fb,0x1000000⟩
  | 10 => ⟨0x3fa4004004004004003f63fa4003f74004003f74003fc3fa3fa3fa3f73fc3fa3fc4003f13fc3fa3f73fa4003fc3f74003fa3f33fc3fc3fa4003f7400,0x1000000⟩
  | 11 => ⟨0x3f94004004003f94003f94003f94004003f93fc4003f53f94004003fc3f93f93f54004003f94003f53f94003f93fc3fc4003ee3f94003f94004003f5,0x1000000⟩
  | 12 => ⟨0x39d3d43ad3f03f84003bc3d93d43d94003dc4004003c43d44004003d93c43c43ad3c93ad3e83d43b03d93d43d43c93f03cc3cc3f03e83d43d94003dc,0xb00d000⟩
  | 13 => ⟨0x3dd3dd4004003f14003ba3ba4003dd4004004004003dd3dd3dd3dd3dd3dd3ba3dd4003dd3ba4003dd3dd3dd3dd3dd4003ec3ce3ce3dd3dd3dd400400,0x700a000⟩
  | 14 => ⟨0x3f73db3f73f74004003e43f44003eb4003e44003db3e43e43f73f73eb3e43f43bf4003cf4003e43d84003f43c83f43f73e43e44003db3f73eb4003e4,0x3007000⟩
  | 15 => ⟨0x4003fc3f63fc4004003fb4003fc3fc4003fa4003fb3fa3fb3fc3fc3fc3fa3fc3f54003fc3fb4004003f63fa3f14003fc3fb3fa4003fb4003fc4003fa,0x1000⟩
  | _ => ⟨0,0⟩
private def frozenBlock4 : ℕ → Frozen
  | 0 => ⟨0x4003e73e74004004003e24003e73e74003e74003e23e73e23e73e73e73e73e73c94003e73e24003e73e74003c93e74003e23e74003e24003e74003e7,0xb005000⟩
  | 1 => ⟨0x3ee4004004003fa4003e53f03ee3e24003f13f24003e83ee4004003e23e83de3e84003e23e54003d33ee3f03e83e24003e83e03fd3f73ee3f03f23f1,0x9006008000⟩
  | 2 => ⟨0x3f73f73fd3fd3fd3fd3f73f73fd3fd3fd3fd3f83fd3f83f73f73f73f83fd3f73f83fd3fd3f73fd3f83f73fd3fd3f83f83f73f83fd3fd3f73fd3fd3f8,0x1000000⟩
  | 3 => ⟨0x3fb3fb3f84004004003fb3fb4003f84003fb3f84003fb3fb3fb3fb3f83fb3fb3fb4003f83fb4003fb3f33f83fb3f84003fb3f34004003fb4003f83fb,0x1000000⟩
  | 4 => ⟨0x3fc3fc3f34003fa4003fa3fc4003f74003fc3f74003fa3fc3fc3fc3f73fa3fc3fa4003f73fa4004003f73f33fa3f74003f63f73fc3f63fc4003f73fc,0x1000000⟩
  | 5 => ⟨0x3f44004004004004003e03f43f43f44004004004003ec3f44004003f43ec3e83ec4003f43e04003f43f43f43ec3f44003f43ec3ec3ec3f43f4400400,0x3004000⟩
  | 6 => ⟨0x3f84003f84004004003fc3fc3fc3fc4003fc4004003fc3fc4004003fc3fc3fc3f83fc3fc3fc4004003f43fc3fc3fc4003fc3fc4004003fc3fc4003fc,0x1001000⟩
  | 7 => ⟨0x3f83ec3f83f83ec3f83ec3ec3f83db3f83e73f83f83ec3f83f83f83ec3db3ec3ec3f83e73e03ec3db3f83ec3db3ec3e73ec3e73f83ec3f83ec3e73f8,0x4005000⟩
  | 8 => ⟨0x3dd3c23dd4004004003dd3c24003dd4003e43f84003e43dd3dd3dd3dd3e43c23e44003f83c23e539e4003c23e43dd4003dd3dc4004003dd3e53f83e4,0x7009000⟩
  | 9 => ⟨0x3fc3fc4004003fc4003fc3fc4003fb4003fa3fb4003fa3fc3fc3fc3fb3fa3fc3fa4003fb3fc4003f53fc4003fa3fb4004003f13fc4003fc4003fb3fa,0x1000000⟩
  | 10 => ⟨0x4004003f23fc4004003fc4003f83f84003fa4003fc3fa3fc3f83f83f83fa3f83f64004003f43f84003f23fa3fa3f43fc3fc3fa4003fc4003f84003fa,0x1000⟩
  | 11 => ⟨0x3f73f13f74003f14003fa4004003fa4003ed3f14003fc3f73f73f73fa3fc4003fc4004004003fa3fc4004003fc3fa4003fa3fc4003f13f73f73f13ed,0x1000000⟩
  | 12 => ⟨0x3f93f93f94004004004003f94003fa4003f53fa4003fc3f93f93f93fa3fc3f93fc4003fa4004003f64003f93fc3fa4003f93f63f93f93f94003fa3f5,0x1000000⟩
  | 13 => ⟨0x3f43f83f84003fc4003f43f84003f94004003f94003fc3f83f83f83f93fc3f44003fc3f93f44003f14003f83fc3f94003f43f94003fc3f84003f9400,0x1000000⟩
  | 14 => ⟨0x4003f93ed4003f94004003fc4003f54003f53ed4003f13f93f93f93f83fc3f53f83f93f54004004003f43f83fc3f83ed4003f84003f93f93f54003f8,0x1000000⟩
  | 15 => ⟨0x3f83f83f84003f84004004004003f34003f33f34003f33f83f83f83fb3fb4003f34003f34004003f64004003fb3fb3f84003f64003f83f83f83fb3fb,0x1000000⟩
  | _ => ⟨0,0⟩
private def frozenBlock5 : ℕ → Frozen
  | 0 => ⟨0x4003f54004003fc4004003fc4003f24003f53f94004003fc3fc3fc3f93f94003fc3fc3f93f93f93ee3fc4003f93f93f94003ee4003fc3fc4003f23fc,0x1000000⟩
  | 1 => ⟨0x3fc3fc3f54003fc4004004004003f44003f53f44003f53fc3fc3fc3f83f94003f54003f44004003f83f93f93f93f83fc4003f14003fc3fc3fc3f83f9,0x1000000⟩
  | 2 => ⟨0x3f93f93f94003f94004003f94003fb4003f53fb4003fc3f93f93f93fb3fc3f93fc4003fb4004003f74003f93fc3fb4004003f04003f93f94003fb3f5,0x1000000⟩
  | 3 => ⟨0x3f93f93f94003f94004003f94003fb4003f43fb4003fb3f93f93f93fb3fb3f93fb4003fb4004003f64003f93fb3fb4004003ef4003f93f94003fb3f4,0x1000000⟩
  | 4 => ⟨0x3fa3fa3fa4003fa4004003fa4003fa4003f53fa4003fb3fa3fa3fa3fa3fb3fa3fb4003fa4004003f54003fa3fb3fa4004003ef4003fa3fa4003fa3f5,0x1000000⟩
  | 5 => ⟨0x3f73f73f74003f34003fc3f74004004003ed3fc4003f63f73f73f73fc3fa3f73f64004003fc4003fa4003f73fa3fc3fc3fc3f14003f33f74004003f1,0x1000000⟩
  | 6 => ⟨0x3fa3fa4004003fa4003fa3fa4003fc4003fa3fc4003fa3fa3fa3fa3fc3fa3fa3fa4003fc3fa4003f63fa4003fa3fc4004003f03fa4003fa4003fc3fa,0x1000000⟩
  | 7 => ⟨0x3f23f83fc4003f84003f83f84004004003fa3fc4003f63f83f83f83fc3fa3f23fc3fa4003f84003fa3f43fc3fa3fc3fc4003ee3f84003f84004003f6,0x1000000⟩
  | 8 => ⟨0x3f93fc4004003fc4003f53f94004004003f53fc4003f53f93f93f93fc3f93f93f54003f54003f53f93f94003f93fc3fc3f53f94003fc3f94004003f9,0x1000000⟩
  | 9 => ⟨0x4003fb3fb4003fb4003fb3fb4003fb4003f93fb4003f93fb3fb3fb3fb3f94003f43fb3fb3fb4003ef4003fb3f93fb4003f63f93fb4003fb4003fb3f9,0x1000000⟩
  | 10 => ⟨0x3fb3fa3fa4003fa4004003fa4003f34003f33fb4003f53fa3fa3fa3fb3f93fb4003f53f34004003f44003fa3f93fb3ee4003ee4003fa3fa4003f33fb,0x1000000⟩
  | 11 => ⟨0x3fb3fb3f54003f44003f93fb4004004003fb3fa4003f33fb3fb3fb3fa3f93fb3f34004003f94004003fa3f53f93fa3fa3f93f54003f43fb4004003f5,0x1000000⟩
  | 12 => ⟨0x4003fc4004003f44003fc3fc4003f94003f83f94003f83fc3fc3fc3f93f84003f43fc3f93fc4003f13fc4003f83f94003f83f53f44003fc4003f93f8,0x1000000⟩
  | 13 => ⟨0x3f23ed4004003f74003ed3fb4003fb4003fb3fb4003f73fb3fb3fb3fb3f73f24003f73f73fb3f24003fb4003f73fb4003f23fb3fb3f23fb4003fb3fb,0x1000000⟩
  | 14 => ⟨0x3f43f03fa4004004003f43ee4003f64003f83fc4003f83f43f43f43f63f83ee3f84003fa3f03fc3f43ee4003f83f64003f43f44004003f43fa3fc3f8,0x2003000⟩
  | 15 => ⟨0x3f43f43f44003fa4003fa3fa4003f64003f23f04003f83f43f43f43f63f83fa3f84003f63fa4003e84003fa3f83f64003fa3ee4003fa3f43fa3f03f2,0x2003000⟩
  | _ => ⟨0,0⟩
private def frozenBlock6 : ℕ → Frozen
  | 0 => ⟨0x3fd3fe3fd4003fd4003f73fe4003fa4004003f74003fc3fb3fb3fb3fa3fc4003fa3fe3f73fa3fd3f73fe4003fc3fa4003fe3f63f93fc3fb3fd3f7400,0x1001000⟩
  | 1 => ⟨0x3fb3f73fb4003fb4003fc3fb4003f94003fb3f94003fc3fb3fb3fb3f93fc3fb3fc4003f54003fc3f94003fb3fc3f94004003f03fc3f73fb4003f93fb,0x1000000⟩
  | 2 => ⟨0x3d53e23da4003ee4003f43f44003ec4003d53da4003e73e23e23e23ec3e73e73f43db3ec3f44003e73e03ec3e73ec4003f43d34003ee3e23ee3da3d5,0x5006000⟩
  | 3 => ⟨0x3f43f43fe4003fe4003f63e54003f14003e74004003e93f43f43f43f13e93e53e94003f13f64003da3f63ef3e93f14003f63e74003fe3f43f14003e7,0x3005000⟩
  | 4 => ⟨0x3fc3f63fc4003fc4004003fc4003fa4003f73fa4003fb3fc3fc3fc3fa3fb3fc3fb4004003fa3fa3f54003fc3fb3fa4004003f14003fc3fc4003fa3f7,0x1000000⟩
  | 5 => ⟨0x3d33cf3914003e74003ca3ec3e23bb40038d3cf4003a53c93e73e73d43be4003733ce3d33e23e840038c3be3be3d43e73e23a63e83cf3c93d33e83a6,0xb00f000⟩
  | 6 => ⟨0x3f43f53f54003e94003ff4003ff3f14003e93e63ff3f43f43f53f53f13f43ff3f43ff3f13ff4003e53ff4003f43f14003f43f03f43f43f43f53e63e9,0x3004000⟩
  | 7 => ⟨0x3f93e93f84003f04003e53e74003ee4003f03f84003f43f13f13f13ee3f43ef3ec3f83f63ed3f83f63f93ee3f43ee4003f13ec3f43e43f13f63f83f0,0x3005000⟩
  | 8 => ⟨0x3f44003dc4004004003f43e84003ee4003f43fa4003f43f43f43f43ee3f43e83f44003e24003f43ee3e83e83f43ee4003f43ee4004003f43f43fa3f4,0x3004000⟩
  | 9 => ⟨0x3f53fd3fa4003fd4003fa4003fd3fa4003fb3fa4003f83fa3fd3fd3fd3fb3f83fd3fb3fa3fa4003f24003fd3fb3fd3fd3fd3f83fd4003fa3fd3fd3f8,0x1001000⟩
  | 10 => ⟨0x3d73f03c74004004003c93dc3d44004003bf3f03eb38b3d93f03f03dc3af3eb38d3a54003c94003b43b53fb3c43dc3dc3d93bf3f03fb3c43cc3cc39b,0xc00d000⟩
  | 11 => ⟨0x3fd3f73fb4003fd4003f73fa3f43f84003f33fe4003f63f44004003f83f63f73ed3f73ef4003f73f03f53f53f63f84003f73f14003fd3f43fa3fe3f3,0x2003000⟩
  | 12 => ⟨0x3e43e03e04004004003e83e43e83bc4003d43fc3fc3fc3e83fc3fc3e43d43cc4004003d83cc3e43d83cc4003d83e43d83e83d84003fc3e43e03d43fc,0x7008000⟩
  | 13 => ⟨0x3fd3fd3fa3fd3fd3fd3fd3fd3fd3fd3fd3fb3fa3fd3f83fd3fd3fd3fa3fb3fd3f83fd3fd3fd3fd3fb3fa3fa3fb3fa3fa3fd3f83fd3fd3fd3fd3fd3f8,0x1001000⟩
  | 14 => ⟨0x3d83c53e24003f64003c93e23c93d44003be3f24003be3c94004003d43be3f63733b53b53e83c53b03ab4003be3d44003d33a63f64003c93e23f23be,0xb00f000⟩
  | 15 => ⟨0x3f44003f44004004003f43f43f43f44003e84004003e83f44004003f43e83e83e84003f43f44003e83e84003e83f44003f43e84004003f43f44003e8,0x3004000⟩
  | _ => ⟨0,0⟩
private def frozenBlock7 : ℕ → Frozen
  | 0 => ⟨0x3fd3f93fc3ff3ff4003fc3fc3fd3fb4003fc3ff4003fc3fd4004003fb3fc3f93fc4003fc3fb3f93fc3f94003fc3fb3ff3fc3fc3ff3ff3fd3fc3ff3fc,0x1001000⟩
  | 1 => ⟨0x3c43f63e24003f64003ec4003ec3e84003d83de4003e23e23f63f63e83e23ce4003e23e83ec4003b64003ec3e23e84003ec3ca4003f63e23f63de3d8,0x6005000⟩
  | 2 => ⟨0x3e43bc4004003fc4003b83e83e43e44003fc3fc4003d83e44004003e43d83cc3d84003d83cc3bc3e83e43e83d83e44003e03d83d83d43e43e83fc3fc,0x7008000⟩
  | 3 => ⟨0x3d440039e4003f44003c83e43d43e44003d53e54003ae3d44004003c93c93b83ae4003e43c84004003723ba3c93c93e53c83ba4003f43d43e44003ba,0xb00e000⟩
  | 4 => ⟨0x3fc3fc3fa3fb4004003f73fb4003fa4003fb4004003fb3fc3fc3fc3ff3f63fb3fb4003fa3f74004003f63fb3fb3fa4003fc3f63fb3fb3fc3ff3fb400,0x1001000⟩
  | 5 => ⟨0x3fd3fb3f94004004003f83fc3fd3fc4004004004003fb3fd4004003fc3fb3f93fb4003f73fd3fb3fd3fc3fd3fb3fc4003fd3fb3fb3fb3fd3fc400400,0x1001000⟩
  | 6 => ⟨0x3fa3fa3f34004004003fc4003fa3fa4003f94003fc3f93fc3fa3fa3fa3f94003ef3fa3fa3fc4004003f33f93f53fa4003fc3f94003fc4003fa4003f9,0x1000⟩
  | 7 => ⟨0x3f93f93f54004004004004003f93f94003f54003fc3f93fc3f93f93f93f94003ee3f93f94004003f93f53fc3f53f94003fc3f93fc4004003f94003f5,0x1000⟩
  | 8 => ⟨0x3fb3fb4003fb4004003fb4003fb3fb4003fb4003fb3fb3fb3fb3fb3fb3fb4003f13fb3fb3fb4003f64003fb3f14003fb3fb3fb4003fb4003fb4003fb,0x1000⟩
  | 9 => ⟨0x3f93f93f94004004004004003f93f94003f64003fb3fb3fb3f93f93f93fb4003ef3f93f94004003f63f94003f63f94003fb3fb3fb4004003f94003f6,0x1000⟩
  | 10 => ⟨0x3fb3f33f84004004003f64003f83f84004004003fb3fb3fb3f83f83f83fb3f33fb3fb3f33fb3fb4003f84003f63f84003fb3fb3fb3f64003f8400400,0x1000⟩
  | 11 => ⟨0x4003fa3fa3fa4004003f54003fa3fa4004004003fb3fa3fb3fa3fa3fa3fa3fa3f54003fa3f54004003fa4003ef4003fa3fb3fa3fa3f54003fa400400,0x1000⟩
  | 12 => ⟨0x4003e73e74004004003e74003e73e74003dd4003e73dd3e73e73e73e73dd3e73c44003e73e74003dd3e74003c43e74003e73dd4003e74003e74003dd,0xc000000000005000⟩
  | 13 => ⟨0x3fb3fb3fb3fb4004003fb4003fb3fb4003f94003fb3f93fb3fb3fb3fb3f93f63f93fb3fb3fb4003f93fb4003ef4003fb3fb3f94003fb4003fb4003f9,0x1000⟩
  | 14 => ⟨0x3fb4004003f34004003f64003fb3fb4003f34003fb3f83fb3fb3fb3fb3f83f63f83fb4003fb3fb3f84003fb4003ee3f33fb3f83fb3f64003fb4003f3,0x1000⟩
  | 15 => ⟨0x4003fa3f54004004004004003fa3fa4003f54003fa3fb3fa3fa3fa3fa3fb3fa3f54003fa4004003fa3f53fb3f53fa4003fa3fb3fa4004003fa4003f5,0x1000⟩
  | _ => ⟨0,0⟩
private def frozenBlock8 : ℕ → Frozen
  | 0 => ⟨0x3fb3fb3fb3fa4004003fa4003fb3fb4003fa4003fa3fa3fa3fb3fb3fb3fa4003ef3fb3fb3fa4003fa3fb4003fa3f53fa3fa3fa4003fa4003fb4003fa,0x1000⟩
  | 1 => ⟨0x4003dc4004003f23dc3f23dc4003e84003fc3e84003ee4004003dc3e83ee3dc3ee4003e83ce4003e43dc4003ee3e84003ce3e44003f23dc4003e83fc,0x9000007006000000⟩
  | _ => ⟨0,0⟩
def frozenAt (i : ℕ) : Frozen := match i/16 with
  | 0 => frozenBlock0 (i%16)
  | 1 => frozenBlock1 (i%16)
  | 2 => frozenBlock2 (i%16)
  | 3 => frozenBlock3 (i%16)
  | 4 => frozenBlock4 (i%16)
  | 5 => frozenBlock5 (i%16)
  | 6 => frozenBlock6 (i%16)
  | 7 => frozenBlock7 (i%16)
  | 8 => frozenBlock8 (i%16)
  | _ => ⟨0,0⟩
end PentagonIndependent

-- GroupedCore

namespace PentagonIndependent

def fastFormat (k : ℕ) : Bool := goodFormat k &&
  (decide (130 ≤ k) || freezeOK (frozenAt k) (certificateAt k))

def fastResidual (i : ℕ) : Bool :=
  let k := ruleIndex i
  let s := packedSize (PentagonCover.hardKey i)
  if k < 130 then frozenTest (frozenAt k) s (certificateAt k)
  else qStrong s (certificateAt k) (floorsAt k)

def fastResidualStep (i : ℕ) : Bool := decide (6044 ≤ i) || fastResidual i

/-- The frozen affine coefficients are checked once for each basic certificate.
Every residual profile then checks either the basic certificate or the full
per-vertex neighborhood inequalities. -/
theorem noHard_of_checked
    (formats : ∀ j < 32, band fastFormat 16 j = true)
    (cases : ∀ j < 756, band fastResidualStep 8 j = true)
    (i : ℕ) (hi : i < 6044) (M : MassData (packedSize (PentagonCover.hardKey i))) : False := by
  have ok := band_at (cases (i/8) (by omega)) (j:=i%8) (by omega)
  rw [show i/8*8+i%8=i by omega] at ok
  have good : fastResidual i=true := by simpa [fastResidualStep,show ¬6044 ≤ i by omega] using ok
  have hk : ruleIndex i < 512 := Nat.mod_lt _ (by decide)
  have fmt := band_at (formats ((ruleIndex i)/16) (by omega)) (j:=(ruleIndex i)%16) (by omega)
  rw [show (ruleIndex i)/16*16+(ruleIndex i)%16=ruleIndex i by omega] at fmt
  simp only [fastFormat,goodFormat,Bool.and_eq_true] at fmt
  unfold fastResidual at good
  dsimp only at good
  split at good
  next early =>
    have hn : ¬130 ≤ ruleIndex i := by omega
    have co := fmt.1.2
    have frozen := fmt.2
    simp only [decide_eq_false_iff_not.mpr hn, Bool.false_or] at co frozen
    apply testCoarse_sound M _ fmt.1.1 co
    simpa only [frozenTest_eq _ _ _ frozen co] using good
  next later =>
    apply testStrong_sound M _ _ fmt.1.1
    simpa only [qStrong_eq] using good

end PentagonIndependent

-- GroupedCases

namespace PentagonIndependent

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem allFormats (b : ℕ) (hb : b<32) : band fastFormat 16 b=true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem residualGroup0 (b : ℕ) (lo : 0 ≤ b) (hi : b < 189) :
    band fastResidualStep 8 b=true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem residualGroup1 (b : ℕ) (lo : 189 ≤ b) (hi : b < 378) :
    band fastResidualStep 8 b=true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem residualGroup2 (b : ℕ) (lo : 378 ≤ b) (hi : b < 567) :
    band fastResidualStep 8 b=true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem residualGroup3 (b : ℕ) (lo : 567 ≤ b) (hi : b < 756) :
    band fastResidualStep 8 b=true := by
  interval_cases b <;> decide +kernel

private theorem allCases (b : ℕ) (hb : b<756) : band fastResidualStep 8 b=true := by
  by_cases h0 : b < 189
  · exact residualGroup0 b (by omega) h0
  by_cases h1 : b < 378
  · exact residualGroup1 b (by omega) h1
  by_cases h2 : b < 567
  · exact residualGroup2 b (by omega) h2
  exact residualGroup3 b (by omega) hb

theorem noHard (i : ℕ) (hi : i < 6044) (M : MassData (packedSize (PentagonCover.hardKey i))) : False :=
  noHard_of_checked allFormats allCases i hi M

end PentagonIndependent

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.H1 :=
  PentagonIndependent.pentagon_dispatch PentagonCover.exhaustive PentagonIndependent.noHard
    PentagonLargeIndependent.cut_of_large_independent
