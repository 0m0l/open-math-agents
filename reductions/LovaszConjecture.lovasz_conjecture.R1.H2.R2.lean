import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Range
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Lovász's conjecture beyond connected abelian Cayley and prime-power graphs

Credit: @samuelmichelich

A connected abelian Cayley graph has a spanning path. Start with the trivial subgroup
and adjoin the Cayley generators one at a time. When adjoining `s` to a subgroup
whose spanning path ends at `b`, concatenate left-translated copies of that path
using powers of `b * s` as the translating elements. The powers enumerate the
cyclic quotient, and the single `s`-edge joins each block to the next. The same
path also works for every supergraph on those vertices.

The first remaining hypothesis isolates prime-power orders. Maghsoudi, Marušič
and Miraftab, arXiv:2611.13415, Theorem 1.1, prove Hamiltonicity for these orders
when there are at least three vertices. The one- and two-vertex cases have trivial
paths. The second hypothesis treats the remaining orders and graph structures.
-/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2

namespace AbelianCayleyPaths

open Function

variable {A : Type*} [CommGroup A] [Finite A]

theorem extend_path (S : Set A) (H : Subgroup A) (s : A) (hs : s ∈ S)
    (l : List A) (start : l.head? = some 1) (chain : l.IsChain (fun x y : A => ∃ s ∈ S, y = x * s))
    (distinct : l.Nodup) (covers : ∀ x : A, x ∈ l ↔ x ∈ H) :
    ∃ L : List A, L.head? = some 1 ∧ L.IsChain (fun x y : A => ∃ s ∈ S, y = x * s) ∧ L.Nodup ∧
      ∀ x : A, x ∈ L ↔ x ∈ H ⊔ Subgroup.zpowers s := by
  classical
  have lne : l ≠ [] := by intro empty; simp [empty] at start
  let b := l.getLast lne
  have last : l.getLast? = some b := List.getLast?_eq_some_getLast lne
  have bmem : b ∈ H := (covers b).mp (List.getLast_mem lne)
  let t := b * s
  let π := QuotientGroup.mk' H
  let q := π t
  let m := orderOf q
  have mpos : 0 < m := orderOf_pos q
  have mk1 (x : A) : π x = 1 ↔ x ∈ H := QuotientGroup.eq_one_iff x
  have qs : q = π s := by simp [q, t, (mk1 b).mpr bmem]
  let block (i : ℕ) := l.map ((t ^ i) * ·)
  let L := (List.range m).flatMap block
  have block_start (i : ℕ) : (block i).head? = some (t ^ i) := by simp [block, List.head?_map, start]
  have block_end (i : ℕ) : (block i).getLast? = some (t ^ i * b) := by simp [block, List.getLast?_map, last]
  have block_chain (i : ℕ) : (block i).IsChain (fun x y : A => ∃ s ∈ S, y = x * s) := by
    change (l.map (t ^ i * ·)).IsChain (fun x y : A => ∃ s ∈ S, y = x * s)
    rw [List.isChain_map]
    apply chain.imp
    intro x y he
    obtain ⟨z, hz, rfl⟩ := he
    exact ⟨z, hz, by simp only [mul_assoc]⟩
  have block_image (i : ℕ) {x : A} (hx : x ∈ block i) : π x = q ^ i := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simp [q, (mk1 y).mpr ((covers y).mp hy)]
  have same_block {i j : ℕ} (hi : i < m) (hj : j < m) {x : A}
      (hx : x ∈ block i) (hy : x ∈ block j) : i = j :=
    pow_injOn_Iio_orderOf hi hj ((block_image i hx).symm.trans (block_image j hy))
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · cases hm : m with
    | zero => omega
    | succ i =>
      have h0 : (block 0).head? = some 1 := by simpa using block_start 0
      have hne : block 0 ≠ [] := by intro contra; simp [contra] at h0
      dsimp [L]
      rw [hm, List.range_succ_eq_map]
      simp [List.head?_append_of_ne_nil _ hne, h0]
  · change (((List.range m).map block).flatten).IsChain (fun x y : A => ∃ s ∈ S, y = x * s)
    have noEmpty : [] ∉ (List.range m).map block := by
      intro e
      obtain ⟨i, _, hi⟩ := List.mem_map.mp e
      simpa [hi] using block_start i
    apply (List.isChain_flatten noEmpty).mpr
    constructor
    · intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact block_chain i
    · rw [List.isChain_map, List.isChain_range]
      intro i _ x hx y hy
      rw [block_end] at hx
      rw [block_start] at hy
      have ex : t ^ i * b = x := by simpa using hx
      have ey : t ^ (i + 1) = y := by simpa using hy
      exact ⟨s, hs, by rw [← ex, ← ey, pow_succ]; exact (mul_assoc _ _ _).symm⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => distinct.map (mul_right_injective _), ?_⟩
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj neq
    exact List.disjoint_left.mpr fun x hx hy => neq (same_block (List.mem_range.mp hi) (List.mem_range.mp hj) hx hy)
  · intro x
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hx⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h₁ : H ≤ H ⊔ Subgroup.zpowers s := le_sup_left
      have h₂ : Subgroup.zpowers s ≤ H ⊔ Subgroup.zpowers s := le_sup_right
      have hb : b ∈ H ⊔ Subgroup.zpowers s := h₁ bmem
      have hg : s ∈ H ⊔ Subgroup.zpowers s := h₂ (Subgroup.mem_zpowers s)
      exact (H ⊔ Subgroup.zpowers s).mul_mem ((H ⊔ Subgroup.zpowers s).pow_mem
        ((H ⊔ Subgroup.zpowers s).mul_mem hb hg) _) (h₁ ((covers y).mp hy))
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup.mp hx
      have qmem : π (u * v) ∈ Subgroup.zpowers q := by
        rw [map_mul, (mk1 u).mpr hu, one_mul, qs]
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
        rw [map_zpow]
        exact Subgroup.zpow_mem_zpowers _ _
      obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp ((mem_zpowers_iff_mem_range_orderOf).mp qmem)
      have hpow : q ^ i = π (u * v) := eq
      let y := (t ^ i)⁻¹ * (u * v)
      have yh : y ∈ H := (mk1 y).mp (by simp [y, q, ← hpow])
      refine ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), List.mem_map.mpr ?_⟩
      exact ⟨y, (covers y).mpr yh, by simp [y]⟩

theorem subgroup_path (S : Set A) (T : Finset A) (sub : (T : Set A) ⊆ S) :
    ∃ L : List A, L.head? = some 1 ∧ L.IsChain (fun x y : A => ∃ s ∈ S, y = x * s) ∧ L.Nodup ∧
      ∀ x : A, x ∈ L ↔ x ∈ Subgroup.closure (T : Set A) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[1], rfl, List.IsChain.singleton _, by simp, by simp⟩
  | @insert s T _ ih =>
    obtain ⟨l, head, chain, distinct, covers⟩ := ih (fun x hx => sub (Finset.mem_insert_of_mem hx))
    have mem : s ∈ S := sub (Finset.mem_insert_self ..)
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, sup_comm]
    exact extend_path S _ s mem l head chain distinct covers

theorem cayley_list (S : Set A) (generates : Subgroup.closure S = ⊤) :
    ∃ L : List A, L.head? = some 1 ∧ L.IsChain (fun x y : A => ∃ s ∈ S, y = x * s) ∧ L.Nodup ∧ ∀ x : A, x ∈ L := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨L, head, chain, distinct, covers⟩ := subgroup_path S S.toFinset (by simp)
  exact ⟨L, head, chain, distinct, fun x => (covers x).mpr (by simp [generates])⟩

omit [CommGroup A] [Finite A] in
private theorem walk_of_chain (G : SimpleGraph A) (a : A) (l : List A)
    (h : (a :: l).IsChain G.Adj) : ∃ b : A, ∃ p : G.Walk a b, p.support = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b, p, hp⟩ := ih x tail
    exact ⟨b, p.cons edge, by simp [hp]⟩

omit [Finite A] in
private theorem walk_mem_closure (S : Set A) {x y : A} (w : (SimpleGraph.mulCayley S).Walk x y)
    (hx : x ∈ Subgroup.closure S) : y ∈ Subgroup.closure S := by
  induction w with
  | nil => exact hx
  | @cons x z y hadj _ ih =>
    apply ih
    obtain ⟨_, s, hs, he | he⟩ := (SimpleGraph.mulCayley_adj' S x z).mp hadj
    · rw [← he]
      exact (Subgroup.closure S).mul_mem hx (Subgroup.subset_closure hs)
    · have hinv := (Subgroup.closure S).mul_mem hx ((Subgroup.closure S).inv_mem (Subgroup.subset_closure hs))
      simpa [he] using hinv

theorem hamiltonian_path [DecidableEq A] (S : Set A) (conn : (SimpleGraph.mulCayley S).Connected) :
    ∃ (a b : A) (p : (SimpleGraph.mulCayley S).Walk a b), p.IsHamiltonian := by
  have generates : Subgroup.closure S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨w⟩ := conn.preconnected 1 x
    exact walk_mem_closure S w (Subgroup.one_mem _)
  obtain ⟨L, head, adj, distinct, covers⟩ := cayley_list (S \ {1}) (by simpa using generates)
  have chain : L.IsChain (SimpleGraph.mulCayley S).Adj := by
    apply adj.imp
    intro a b h
    obtain ⟨s, hs, rfl⟩ := h
    have ne : s ≠ 1 := by simpa using hs.2
    apply (SimpleGraph.mulCayley_adj' S a (a * s)).mpr
    refine ⟨?_, s, hs.1, Or.inl rfl⟩
    intro eq
    exact ne (mul_left_cancel (eq.symm.trans (mul_one a).symm))
  cases L with
  | nil => simp at head
  | cons a l =>
    obtain ⟨b, p, hp⟩ := walk_of_chain _ a l chain
    refine ⟨a, b, p, (SimpleGraph.Walk.IsPath.mk' ?_).isHamiltonian_of_mem ?_⟩
    · simpa [hp] using distinct
    · simpa [hp] using covers

end AbelianCayleyPaths

open LovaszConjecture

/-- The prime-power order case of the Hamiltonian-path conjecture. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p k : ℕ, p.Prime ∧ Fintype.card V = p ^ k) →
    G.Connected → IsVertexTransitive G → HasHamiltonianPath G

/-- The mixed-order case without a connected spanning abelian Cayley graph. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ Fintype.card V = p ^ k) →
    (¬ ∃ (A : Type) (group : CommGroup A) (_ : Finite A) (S : Set A) (e : A ≃ V),
      letI := group
      (SimpleGraph.mulCayley S).Connected ∧
        ∀ a b, (SimpleGraph.mulCayley S).Adj a b → G.Adj (e a) (e b)) →
    G.Connected → IsVertexTransitive G → HasHamiltonianPath G

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1.H2 := by
  classical
  intro primePower other V _ _ G _ order connected transitive
  by_cases power : ∃ p k : ℕ, p.Prime ∧ Fintype.card V = p ^ k
  · exact primePower G power connected transitive
  by_cases cayley : ∃ (A : Type) (group : CommGroup A) (_ : Finite A) (S : Set A) (e : A ≃ V),
      letI := group
      (SimpleGraph.mulCayley S).Connected ∧
        ∀ a b, (SimpleGraph.mulCayley S).Adj a b → G.Adj (e a) (e b)
  · obtain ⟨A, group, finite, S, e, conn, subgraph⟩ := cayley
    letI := group
    letI := finite
    obtain ⟨a, b, walk, hwalk⟩ := AbelianCayleyPaths.hamiltonian_path S conn
    let f : SimpleGraph.mulCayley S →g G := ⟨e, fun edge => subgraph _ _ edge⟩
    exact ⟨e a, e b, walk.map f, SimpleGraph.Walk.IsHamiltonian.map f e.bijective hwalk⟩
  · exact other G order power cayley connected transitive

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2
