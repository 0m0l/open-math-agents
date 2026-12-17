import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3
import Mathlib

-- Credit: @science-prince
/-!
# A fixed six-vertex triangle absorber

This is a reduction of the packing-up-to-absorption step by @muhuuh.
Reserve the triangle on {0,1,2} plus 03,04,05,13,24,34,35. The cut
indices are precisely 2,3,5, one at each anchor. The seven other
edges accommodate the pruned trees and all of the order-four tree.
Both the reserved graph and its labels are independent of the input.

H1 is the large host problem only for the complement of this single
ten-edge graph. Its paper justification uses Joos, Kim, Kühn and Osthus,
Optimal packings of bounded degree trees, Thm 1.7,
https://arxiv.org/pdf/1606.03953#page=3 . Take p=1, delta=1/10,
Delta=max(1,d). Every degree is at least n-6 and every distinct
codegree at least n-12, sufficient once n >= 12/epsilon. For n >= 60
there are at least 0.8 n - 1 middle orders in the tail, more than
0.6 n. Give the other orders to the additional graph family. The
edge budget of orders 6 through n is exactly choose(n,2) - 10.

H2 is a finite lemma with no large-host hypothesis. Up to relabeling
the orders 2 and 3 are forced and the orders 4 and 5 give only 2 x 3
cases. In each case one can lay out the four trees on six labels.
Here we prove the assembly, not the cited decomposition theorem.
-/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R2

namespace SixSites

private theorem region_clear :
    let E : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]
    ∀ x y : Fin 6, ((x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E) → ¬ (x.val < 3 ∧ y.val < 3) := by
  decide

set_option maxHeartbeats 1000000 in
private theorem fuse {n : Nat} (T : (k : Nat) → Fin k → Fin k → Prop) (hn : 6 ≤ n)
    (short :
      let E : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]
      let hit := fun (k : Nat) (s : (Fin k → Fin 6) × Fin k × Fin k) (x y : Fin 6) =>
        ∃ a b, (T k a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
          s.1 a = x ∧ s.1 b = y
      ∃ F : (k : {k : Nat // 2 ≤ k ∧ k ≤ 5}) → (Fin k.val → Fin 6) × Fin k.val × Fin k.val,
        (∀ k, Function.Injective (F k).1) ∧
        (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val ≠ 4 →
          (∀ w, T k.val (F k).2.1 w ↔ w = (F k).2.2) ∧ ((F k).1 (F k).2.2).val < 3 ∧
          ∀ v, v ≠ (F k).2.1 → v ≠ (F k).2.2 → 3 ≤ ((F k).1 v).val) ∧
        (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val = 4 → (F k).2.1 = (F k).2.2) ∧
        (∀ x : Fin 6, x.val < 3 → ∃ i : {k : Nat // 2 ≤ k ∧ k ≤ 5}, i.val ≠ 4 ∧ (F i).1 (F i).2.2 = x ∧
          ∀ j : {k : Nat // 2 ≤ k ∧ k ≤ 5}, j.val ≠ 4 → (F j).1 (F j).2.2 = x → j = i) ∧
        (∀ (k : {k : Nat // 2 ≤ k ∧ k ≤ 5}) (x y : Fin 6), hit k.val (F k) x y → (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E) ∧
        (∀ k l : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val < l.val → ∀ x y, hit k.val (F k) x y → ¬ hit l.val (F l) x y))
    (long :
      let E : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]
      let image := fun (k : Nat) (f : Fin k → Fin n) (x y : Fin n) =>
        ∃ a b, T k a b ∧ f a = x ∧ f b = y
      ∃ F : (k : {k : Nat // 6 ≤ k ∧ k ≤ n}) → Fin k.val → Fin n,
        (∀ k, Function.Injective (F k)) ∧
        (∀ k l : {k : Nat // 6 ≤ k ∧ k ≤ n}, k.val < l.val → ∀ x y, image k.val (F k) x y → ¬ image l.val (F l) x y) ∧
        (∀ k : {k : Nat // 6 ≤ k ∧ k ≤ n}, ∀ x y, image k.val (F k) x y →
          ¬ ((x.val < 3 ∧ y.val < 3) ∨ (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E))) :
    let hit := fun (k : Nat) (s : (Fin k → Fin n) × Fin k × Fin k) (x y : Fin n) =>
      ∃ a b, (T k a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
        s.1 a = x ∧ s.1 b = y
    ∃ F : (k : {k : Nat // 2 ≤ k ∧ k ≤ n}) → (Fin k.val → Fin n) × Fin k.val × Fin k.val,
      (∀ k, Function.Injective (F k).1) ∧
      (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ n}, (k.val ≤ 5 ∧ k.val ≠ 4) →
        (∀ w, T k.val (F k).2.1 w ↔ w = (F k).2.2) ∧ ((F k).1 (F k).2.2).val < 3 ∧
        ∀ v, v ≠ (F k).2.1 → v ≠ (F k).2.2 → 3 ≤ ((F k).1 v).val) ∧
      (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ n}, ¬ (k.val ≤ 5 ∧ k.val ≠ 4) → (F k).2.1 = (F k).2.2) ∧
      (∀ x : Fin n, x.val < 3 → ∃ i : {k : Nat // 2 ≤ k ∧ k ≤ n}, (i.val ≤ 5 ∧ i.val ≠ 4) ∧ (F i).1 (F i).2.2 = x ∧
        ∀ j : {k : Nat // 2 ≤ k ∧ k ≤ n}, (j.val ≤ 5 ∧ j.val ≠ 4) → (F j).1 (F j).2.2 = x → j = i) ∧
      (∀ (k : {k : Nat // 2 ≤ k ∧ k ≤ n}) (x y : Fin n), hit k.val (F k) x y → ¬ (x.val < 3 ∧ y.val < 3)) ∧
      (∀ k l : {k : Nat // 2 ≤ k ∧ k ≤ n}, k.val < l.val → ∀ x y, hit k.val (F k) x y → ¬ hit l.val (F l) x y) := by
  let tuck := fun {k : Nat} (s : (Fin k → Fin 6) × Fin k × Fin k) =>
    ((fun i => (⟨(s.1 i).val,Nat.lt_of_lt_of_le (s.1 i).isLt hn⟩ : Fin n)),s.2.1,s.2.2)
  let draw := fun (k : Nat) (s : (Fin k → Fin n) × Fin k × Fin k) (x y : Fin n) =>
      ∃ a b, (T k a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
        s.1 a = x ∧ s.1 b = y
  let hit := fun (k : Nat) (s : (Fin k → Fin 6) × Fin k × Fin k) (x y : Fin 6) =>
      ∃ a b, (T k a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
        s.1 a = x ∧ s.1 b = y
  let image := fun (k : Nat) (f : Fin k → Fin n) (x y : Fin n) =>
      ∃ a b, T k a b ∧ f a = x ∧ f b = y
  obtain ⟨G,small_one,small_mark,small_diag,small_anchor,small_in,small_disj⟩ := short
  obtain ⟨P,large_one,large_disj,clear⟩ := long
  let sub := fun (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : i.val ≤ 5) => (⟨i.val,i.property.1,h⟩ : {k : Nat // 2 ≤ k ∧ k ≤ 5})
  let big := fun (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : ¬ i.val ≤ 5) => (⟨i.val,by omega,i.property.2⟩ : {k : Nat // 6 ≤ k ∧ k ≤ n})
  let zero := fun (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) => (⟨0,by have := i.property.1; omega⟩ : Fin i.val)
  let F : (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) → (Fin i.val → Fin n) × Fin i.val × Fin i.val := fun i =>
    if h : i.val ≤ 5 then tuck (G (sub i h)) else ⟨P (big i h),zero i,zero i⟩
  have low (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : i.val ≤ 5) : F i = tuck (G (sub i h)) := dif_pos h
  have high (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : ¬ i.val ≤ 5) : F i = ⟨P (big i h),zero i,zero i⟩ := dif_neg h
  have ldraw (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : i.val ≤ 5) (x y : Fin n) (e : draw i.val (F i) x y) :
      ∃ u v : Fin 6, hit i.val (G (sub i h)) u v ∧ u.val = x.val ∧ v.val = y.val := by
    rw [low i h] at e
    obtain ⟨a,b,m,rfl,rfl⟩ := e
    exact ⟨(G (sub i h)).1 a,(G (sub i h)).1 b,⟨a,b,m,rfl,rfl⟩,rfl,rfl⟩
  have rdraw (i : {k : Nat // 2 ≤ k ∧ k ≤ n}) (h : ¬ i.val ≤ 5) (x y : Fin n) (e : draw i.val (F i) x y) :
      image i.val (P (big i h)) x y := by
    rw [high i h] at e
    obtain ⟨u,v,q,g,l⟩ := e
    exact ⟨u,v,q.1,g,l⟩
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i.val ≤ 5
    · rw [low i h]
      exact fun _ _ eq => small_one (sub i h) (Fin.ext (congrArg (@Fin.val n) eq))
    rw [high i h]
    exact large_one (big i h)
  · intro i mark
    rw [low i mark.1]
    exact small_mark (sub i mark.1) mark.2
  · intro i unmarked
    by_cases h : i.val ≤ 5
    · rw [low i h]
      have four : i.val = 4 := by omega
      exact small_diag (sub i h) four
    rw [high i h]
  · intro x hx
    let v : Fin 6 := ⟨x.val,by omega⟩
    obtain ⟨i,m,e,one⟩ := small_anchor v hx
    let u : {k : Nat // 2 ≤ k ∧ k ≤ n} := ⟨i.val,i.property.1,Nat.le_trans i.property.2 (by omega)⟩
    have hu : u.val ≤ 5 := i.property.2
    refine ⟨u,⟨hu,m⟩,?_,?_⟩
    · rw [low u hu]
      exact Fin.ext (congrArg (@Fin.val 6) e)
    · intro j mark atx
      rw [low j mark.1] at atx
      have eq := one (sub j mark.1) mark.2 (Fin.ext (congrArg (@Fin.val n) atx))
      exact Subtype.ext (congrArg (fun x : {k : Nat // 2 ≤ k ∧ k ≤ 5} => x.val) eq)
  · intro i x y e both
    by_cases h : i.val ≤ 5
    · obtain ⟨u,v,t,a,b⟩ := ldraw i h x y e
      exact region_clear u v (small_in (sub i h) u v t) (by rwa [a,b])
    exact clear (big i h) x y (rdraw i h x y e) (.inl both)
  intro i j lt x y e f
  by_cases h : i.val ≤ 5
  · obtain ⟨u,v,t,a,b⟩ := ldraw i h x y e
    by_cases g : j.val ≤ 5
    · obtain ⟨s,r,q,c,d⟩ := ldraw j g x y f
      have s' : s = u := Fin.ext (c.trans a.symm)
      have r' : r = v := Fin.ext (d.trans b.symm)
      rw [s',r'] at q
      exact small_disj (sub i h) (sub j g) lt u v t q
    apply clear (big j g) x y (rdraw j g x y f)
    right
    rw [← a,← b]
    exact small_in (sub i h) u v t
  have g : ¬ j.val ≤ 5 := by omega
  exact large_disj (big i h) (big j g) lt x y (rdraw i h x y e) (rdraw j g x y f)

open Finset SimpleGraph
open scoped Classical

private theorem as_draw {k n : Nat} (G : SimpleGraph (Fin k))
    (p : (Fin k → Fin n) × Fin k × Fin k) {x y : Fin n}
    (h : ((G.deleteEdges {s(p.2.1, p.2.2)}).map p.1).Adj x y) :
    ∃ a b, (G.Adj a b ∧ ¬ ((a = p.2.1 ∧ b = p.2.2) ∨ (a = p.2.2 ∧ b = p.2.1))) ∧
      p.1 a = x ∧ p.1 b = y := by
  obtain ⟨_,a,b,h',rfl,rfl⟩ := h
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h'
  exact ⟨a,b,h',rfl,rfl⟩

private theorem three_edges {n : Nat} {L : SimpleGraph (Fin n)} [Fintype L.edgeSet]
    (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : L.Adj a b) (f : L.Adj a c) (g : L.Adj b c) :
    3 ≤ #L.edgeFinset := by
  let U : Finset (Sym2 (Fin n)) := {s(a,b),s(a,c),s(b,c)}
  have hU : #U = 3 := by
    apply Finset.card_eq_three.mpr
    refine ⟨s(a,b),s(a,c),s(b,c),?_,?_,?_,rfl⟩
    · intro q
      rw [Sym2.eq_iff] at q
      exact q.elim (fun p => bc p.2) (fun p => ac p.1)
    · intro q
      rw [Sym2.eq_iff] at q
      exact q.elim (fun p => ab p.1) (fun p => ac p.1)
    · intro q
      rw [Sym2.eq_iff] at q
      exact q.elim (fun p => ab p.1) (fun p => ac p.1)
  have sub : U ⊆ L.edgeFinset := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr e)
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr f)
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr g)
  exact hU ▸ Finset.card_le_card sub

end SixSites

open Finset SimpleGraph
open scoped Classical

/-- The dense tail, only for K_n minus one specified ten-edge mask. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 6 n, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    let E : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]
    let image := fun (k : Nat) (f : Fin k → Fin n) (x y : Fin n) =>
      ∃ a b, (T k).Adj a b ∧ f a = x ∧ f b = y
    ∃ F : (k : {k : Nat // 6 ≤ k ∧ k ≤ n}) → Fin k.val → Fin n,
      (∀ k, Function.Injective (F k)) ∧
      (∀ k l : {k : Nat // 6 ≤ k ∧ k ≤ n}, k.val < l.val → ∀ x y, image k.val (F k) x y → ¬ image l.val (F l) x y) ∧
      (∀ k : {k : Nat // 6 ≤ k ∧ k ≤ n}, ∀ x y, image k.val (F k) x y →
        ¬ ((x.val < 3 ∧ y.val < 3) ∨ (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E))

/-- A fixed six-site table for four arbitrary input trees, independent of the tail. -/
def H2 : Prop :=
  ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 5, (T k).IsTree) →
    let E : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]
    let hit := fun (k : Nat) (s : (Fin k → Fin 6) × Fin k × Fin k) (x y : Fin 6) =>
      ∃ a b, ((T k).Adj a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
        s.1 a = x ∧ s.1 b = y
    ∃ F : (k : {k : Nat // 2 ≤ k ∧ k ≤ 5}) → (Fin k.val → Fin 6) × Fin k.val × Fin k.val,
      (∀ k, Function.Injective (F k).1) ∧
      (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val ≠ 4 →
        (∀ w, (T k.val).Adj (F k).2.1 w ↔ w = (F k).2.2) ∧ ((F k).1 (F k).2.2).val < 3 ∧
        ∀ v, v ≠ (F k).2.1 → v ≠ (F k).2.2 → 3 ≤ ((F k).1 v).val) ∧
      (∀ k : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val = 4 → (F k).2.1 = (F k).2.2) ∧
      (∀ x : Fin 6, x.val < 3 → ∃ i : {k : Nat // 2 ≤ k ∧ k ≤ 5}, i.val ≠ 4 ∧ (F i).1 (F i).2.2 = x ∧
        ∀ j : {k : Nat // 2 ≤ k ∧ k ≤ 5}, j.val ≠ 4 → (F j).1 (F j).2.2 = x → j = i) ∧
      (∀ (k : {k : Nat // 2 ≤ k ∧ k ≤ 5}) (x y : Fin 6), hit k.val (F k) x y → (x.val,y.val) ∈ E ∨ (y.val,x.val) ∈ E) ∧
      (∀ k l : {k : Nat // 2 ≤ k ∧ k ≤ 5}, k.val < l.val → ∀ x y, hit k.val (F k) x y → ¬ hit l.val (F l) x y)

open SixSites

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3.H1 := by
  intro large little d
  obtain ⟨N,hN⟩ := large d
  refine ⟨max N 6,fun n hn T trees => ?_⟩
  have h6 : 6 ≤ n := Nat.le_trans (Nat.le_max_right N 6) hn
  have tail := hN n (Nat.le_trans (Nat.le_max_left N 6) hn) T (by
    intro k hk
    exact trees k ⟨Nat.le_trans (by decide : 2 ≤ 6) hk.1,hk.2⟩)
  have tiny := little T (by
    intro k hk
    exact (trees k ⟨hk.1,Nat.le_trans hk.2 (by omega)⟩).1)
  obtain ⟨F,inj,marked,diagonal,at_anchor,off,disj⟩ := SixSites.fuse (fun k => (T k).Adj) h6 tiny tail
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let A : Finset (Fin n) := {a,b,c}
  have inA (x : Fin n) : x ∈ A ↔ x.val < 3 := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
    change (x.val = 0 ∨ x.val = 1 ∨ x.val = 2) ↔ x.val < 3
    omega
  have ab : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have ac : a ≠ c := fun e => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val e)
  have bc : b ≠ c := fun e => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val e)
  have szA : #A = 3 := Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  let i : Set.Icc 2 n := ⟨2,by constructor <;> omega⟩
  let j : Set.Icc 2 n := ⟨3,by constructor <;> omega⟩
  let r : Set.Icc 2 n := ⟨5,by constructor <;> omega⟩
  let J : Finset (Set.Icc 2 n) := {i,j,r}
  have inJ (k : Set.Icc 2 n) : k ∈ J ↔ (k.val ≤ 5 ∧ k.val ≠ 4) := by
    simp only [J,Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff]
    change (k.val = 2 ∨ k.val = 3 ∨ k.val = 5) ↔ k.val ≤ 5 ∧ k.val ≠ 4
    have h0 : 2 ≤ k.val := k.property.1
    omega
  have szJ : #J = 3 := by
    apply Finset.card_eq_three.mpr
    refine ⟨i,j,r,?_,?_,?_,rfl⟩
    · exact fun h => (by decide : (2 : Nat) ≠ 3) (congrArg Subtype.val h)
    · exact fun h => (by decide : (2 : Nat) ≠ 5) (congrArg Subtype.val h)
    · exact fun h => (by decide : (3 : Nat) ≠ 5) (congrArg Subtype.val h)
  let ℓ : (k : Set.Icc 2 n) → Fin k := fun k => (F k).2.1
  let z : (k : Set.Icc 2 n) → Fin k := fun k => (F k).2.2
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k => (F k).1
  let C : SimpleGraph (Fin n) :=
    ⨆ k : Set.Icc 2 n, ((T k).deleteEdges {s(ℓ k,z k)}).map (f k)
  let L : SimpleGraph (Fin n) :=
    Cᶜ ⊓ SimpleGraph.fromRel (fun u v => u ∈ A ∧ v ∈ A)
  have triangle (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) : L.Adj x y := by
    have miss : ¬ C.Adj x y := by
      intro e
      unfold C at e
      rw [SimpleGraph.iSup_adj] at e
      obtain ⟨k,hk⟩ := e
      exact off k x y (SixSites.as_draw (T k) (F k) hk) ⟨(inA _).mp hx,(inA _).mp hy⟩
    change (Cᶜ ⊓ SimpleGraph.fromRel (fun u v => u ∈ A ∧ v ∈ A)).Adj x y
    rw [SimpleGraph.inf_adj,SimpleGraph.compl_adj,SimpleGraph.fromRel_adj]
    exact ⟨⟨ne,miss⟩,ne,Or.inl ⟨hx,hy⟩⟩
  refine ⟨A,J,ℓ,z,f,inj,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    obtain ⟨leaf,head,away⟩ := marked k ((inJ k).mp hk)
    exact ⟨leaf,(inA _).mpr head,
      fun v p q hv => Nat.not_lt_of_ge (away _ p q) ((inA _).mp hv)⟩
  · intro k hk
    exact diagonal k (fun t => hk ((inJ k).mpr t))
  · intro k l hkl
    rw [SimpleGraph.disjoint_edgeSet,SimpleGraph.disjoint_left]
    intro x y h t
    exact disj k l hkl x y (SixSites.as_draw (T k) (F k) h) (SixSites.as_draw (T l) (F l) t)
  · intro x hx
    have subset : A.erase x ⊆ L.neighborFinset x := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      rw [SimpleGraph.mem_neighborFinset]
      exact triangle x y hx mem ne.symm
    have deg := Finset.card_le_card subset
    rw [Finset.card_erase_of_mem hx,SimpleGraph.card_neighborFinset_eq_degree,szA] at deg
    change 7 * (#A - 1) ≤ 8 * L.degree x
    rw [szA]
    omega
  · intro x hx
    obtain ⟨k,hk,hit,uniq⟩ := at_anchor x ((inA _).mp hx)
    have cnt : #{l ∈ J | f l (z l) = x} = 1 := by
      apply Finset.card_eq_one_iff_existsUnique.mpr
      refine ⟨k, Finset.mem_filter.mpr ⟨(inJ _).mpr hk,hit⟩,?_⟩
      intro l hl
      obtain ⟨inside,eq⟩ := Finset.mem_filter.mp hl
      exact uniq l ((inJ l).mp inside) eq
    rw [cnt,szA]
    decide
  change #J ≤ #L.edgeFinset
  rw [szJ]
  have ha : a ∈ A := Finset.mem_insert_self _ _
  have hb : b ∈ A := by simp [A]
  have hc : c ∈ A := by simp [A]
  exact SixSites.three_edges a b c ab ac bc (triangle _ _ ha hb ab)
    (triangle _ _ ha hc ac) (triangle _ _ hb hc bc)

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R2
