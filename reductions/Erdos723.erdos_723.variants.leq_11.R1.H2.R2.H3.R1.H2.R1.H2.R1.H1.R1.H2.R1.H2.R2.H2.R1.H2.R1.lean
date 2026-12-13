import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

-- Geometric definitions and basic lemmas adapted from the parent reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.lean
namespace LTS723V26H2Bridge
open Finset
open scoped BigOperators
private def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
private def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1
private abbrev Vertex := ↥vertices
private abbrev Cliques := Fin 111 → Finset Vertex
private def seed : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988}, {240,257,516,3072,8194,53256}, {20,264,5120,10305,17026,32800}}
private def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
private def mask (v : Vertex) : Nat := code v.val
private def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)
private def Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b
private def Case (r : Nat) : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ Seeded P K ∧
    ∃ p ∈ P, ({15, 576, r} : Finset Nat) ⊆ (K p).image mask
private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h
private theorem vertex_size (v : Vertex) :
    v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
  by_cases hv : v.val ∈ stars
  · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
      simp only [stars, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [hv] using size _ hv
  · have row := (mem_union.mp v.property).resolve_left hv
    simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2
private theorem covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
  have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
    intro x hx y hy ne
    exact (h.2.2.2 x y ne).2 p hp hx hy
  have weight := h.2.2.1 p hp
  have total : ((K p).biUnion Subtype.val).card = 16 := by
    rw [card_biUnion disjoint]
    simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul]
    omega
  have all : (K p).biUnion Subtype.val = Finset.univ := by
    apply eq_univ_of_card
    simpa using total
  exact mem_biUnion.mp (all ▸ mem_univ i)
private def vertexUniverse : List Nat := [15, 17, 18, 20, 24, 33, 34, 36, 40, 66, 68, 72, 129, 132, 136, 240, 257, 258, 260, 264, 320, 384, 513, 516, 520, 544, 576, 1025, 1026, 1032, 1056, 1088, 1152, 1808, 2050, 2052, 2056, 2064, 2176, 2560, 3072, 4097, 4098, 4100, 4112, 4160, 4224, 4608, 5120, 6432, 8194, 8200, 8208, 8224, 8320, 8448, 8704, 10305, 12288, 16385, 16388, 16400, 16416, 16448, 16640, 17026, 17408, 18432, 24576, 32769, 32770, 32784, 32800, 32832, 32896, 33024, 33280, 34816, 41988, 53256]
private def maskSupport (v : Nat) : List Nat :=
  (List.range 16).filter fun i => (v / 2^i) % 2 == 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_0 (b : Fin 16) :
    (0 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({0,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({0,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({0,1} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({0,2} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({0,3} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({0,6} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({0,11} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({0,13} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_1 (b : Fin 16) :
    (1 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({1,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({1,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({1,0} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({1,2} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({1,3} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({1,7} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({1,9} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({1,14} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_2 (b : Fin 16) :
    (2 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({2,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({2,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({2,0} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({2,1} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({2,3} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({2,10} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({2,13} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({2,15} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_3 (b : Fin 16) :
    (3 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({3,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({3,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({3,0} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({3,1} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({3,2} : Finset (Fin 16)) ∩ ({0,1,2,3} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,1,2,3} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({3,12} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({3,14} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({3,15} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_4 (b : Fin 16) :
    (4 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({4,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({4,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({4,5} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({4,6} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({4,7} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({4,8} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({4,9} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({4,10} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_5 (b : Fin 16) :
    (5 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({5,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({5,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({5,4} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({5,6} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({5,7} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({5,8} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({5,11} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({5,12} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_6 (b : Fin 16) :
    (6 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({6,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({6,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({6,0} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({6,4} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({6,5} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({6,7} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({6,11} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({6,13} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_7 (b : Fin 16) :
    (7 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({7,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({7,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({7,1} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({7,4} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({7,5} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({7,6} : Finset (Fin 16)) ∩ ({4,5,6,7} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,5,6,7} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({7,9} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({7,14} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_8 (b : Fin 16) :
    (8 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({8,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({8,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({8,4} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({8,5} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({8,9} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({8,10} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({8,11} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({8,12} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_9 (b : Fin 16) :
    (9 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({9,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({9,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({9,1} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({9,4} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({9,7} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({9,8} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({9,10} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({9,14} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_10 (b : Fin 16) :
    (10 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({10,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({10,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({10,2} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({10,4} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({10,8} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({10,9} : Finset (Fin 16)) ∩ ({4,8,9,10} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({4,8,9,10} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({10,13} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({10,15} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_11 (b : Fin 16) :
    (11 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({11,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({11,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({11,0} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({11,5} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({11,6} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({11,8} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({11,12} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({11,13} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_12 (b : Fin 16) :
    (12 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({12,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({12,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({12,3} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({12,5} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({12,8} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({12,11} : Finset (Fin 16)) ∩ ({5,8,11,12} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({5,8,11,12} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({12,14} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({12,15} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_13 (b : Fin 16) :
    (13 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({13,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({13,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ hgood
    have bad : ¬ (({13,0} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({13,2} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({13,6} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({13,10} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({13,11} : Finset (Fin 16)) ∩ ({0,6,11,13} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({0,6,11,13} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro hne _
    exact (hne rfl).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({13,15} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_14 (b : Fin 16) :
    (14 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({14,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({14,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({14,1} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({14,3} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({14,7} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({14,9} : Finset (Fin 16)) ∩ ({1,7,9,14} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({1,7,9,14} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({14,12} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro hne _
    exact (hne rfl).elim
  · intro _ hgood
    have bad : ¬ (({14,15} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pair_row_15 (b : Fin 16) :
    (15 : Fin 16) ≠ b →
    (∀ s ∈ stars, (({15,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({15,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases b
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({15,2} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({15,3} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({15,10} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ _
    decide +kernel
  · intro _ hgood
    have bad : ¬ (({15,12} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({15,13} : Finset (Fin 16)) ∩ ({2,10,13,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({2,10,13,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro _ hgood
    have bad : ¬ (({15,14} : Finset (Fin 16)) ∩ ({3,12,14,15} : Finset (Fin 16))).card ≤ 1 := by decide +kernel
    exact (bad (hgood ({3,12,14,15} : Finset (Fin 16)) (by decide +kernel))).elim
  · intro hne _
    exact (hne rfl).elim
private theorem pair_forward (a b : Fin 16) :
    a ≠ b →
    (∀ s ∈ stars, (({a,b} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    code ({a,b} : Finset (Fin 16)) ∈ vertexUniverse := by
  fin_cases a
  · exact pair_row_0 b
  · exact pair_row_1 b
  · exact pair_row_2 b
  · exact pair_row_3 b
  · exact pair_row_4 b
  · exact pair_row_5 b
  · exact pair_row_6 b
  · exact pair_row_7 b
  · exact pair_row_8 b
  · exact pair_row_9 b
  · exact pair_row_10 b
  · exact pair_row_11 b
  · exact pair_row_12 b
  · exact pair_row_13 b
  · exact pair_row_14 b
  · exact pair_row_15 b
private theorem code_forward (v : Finset (Fin 16)) (hv : v ∈ vertices) :
    code v ∈ vertexUniverse := by
  rcases mem_union.mp hv with h | h
  · simp only [stars, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp h).1).2
    have hgood := (mem_filter.mp h).2
    rw [heq] at hgood ⊢
    exact pair_forward a b hab hgood
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_15 : 15 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,1,2,3} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_17 : 17 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,4} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_18 : 18 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,4} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_20 : 20 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,4} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_24 : 24 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,4} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_33 : 33 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,5} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_34 : 34 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,5} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_36 : 36 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,5} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_40 : 40 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,5} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_66 : 66 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,6} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_68 : 68 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,6} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_72 : 72 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,6} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_129 : 129 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,7} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_132 : 132 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,7} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_136 : 136 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,7} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_240 : 240 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,5,6,7} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_257 : 257 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_258 : 258 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_260 : 260 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_264 : 264 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_320 : 320 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_384 : 384 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,8} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_513 : 513 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,9} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_516 : 516 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,9} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_520 : 520 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,9} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_544 : 544 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,9} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_576 : 576 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,9} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1025 : 1025 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1026 : 1026 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1032 : 1032 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1056 : 1056 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1088 : 1088 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1152 : 1152 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_1808 : 1808 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,8,9,10} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2050 : 2050 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2052 : 2052 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2056 : 2056 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2064 : 2064 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2176 : 2176 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_2560 : 2560 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({9,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_3072 : 3072 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({10,11} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4097 : 4097 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4098 : 4098 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4100 : 4100 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4112 : 4112 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4160 : 4160 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4224 : 4224 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_4608 : 4608 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({9,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_5120 : 5120 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({10,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_6432 : 6432 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,8,11,12} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8194 : 8194 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8200 : 8200 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8208 : 8208 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8224 : 8224 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8320 : 8320 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8448 : 8448 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({8,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_8704 : 8704 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({9,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_10305 : 10305 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,6,11,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_12288 : 12288 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({12,13} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16385 : 16385 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16388 : 16388 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16400 : 16400 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16416 : 16416 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16448 : 16448 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_16640 : 16640 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({8,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_17026 : 17026 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,7,9,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_17408 : 17408 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({10,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_18432 : 18432 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({11,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_24576 : 24576 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({13,14} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32769 : 32769 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({0,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32770 : 32770 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({1,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32784 : 32784 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({4,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32800 : 32800 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({5,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32832 : 32832 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({6,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_32896 : 32896 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({7,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_33024 : 33024 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({8,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_33280 : 33280 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({9,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_34816 : 34816 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({11,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide +kernel⟩, ?_⟩
    intro s hs
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_41988 : 41988 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({2,10,13,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_53256 : 53256 ∈ vertices.image code := by
  refine mem_image.mpr ⟨({3,12,14,15} : Finset (Fin 16)), ?_, ?_⟩
  ·
    exact mem_union.mpr (Or.inl (by decide +kernel))
  · decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem code_backward (n : Nat) (hn : n ∈ vertexUniverse) :
    n ∈ vertices.image code := by
  simp only [vertexUniverse, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact code_15
  · exact code_17
  · exact code_18
  · exact code_20
  · exact code_24
  · exact code_33
  · exact code_34
  · exact code_36
  · exact code_40
  · exact code_66
  · exact code_68
  · exact code_72
  · exact code_129
  · exact code_132
  · exact code_136
  · exact code_240
  · exact code_257
  · exact code_258
  · exact code_260
  · exact code_264
  · exact code_320
  · exact code_384
  · exact code_513
  · exact code_516
  · exact code_520
  · exact code_544
  · exact code_576
  · exact code_1025
  · exact code_1026
  · exact code_1032
  · exact code_1056
  · exact code_1088
  · exact code_1152
  · exact code_1808
  · exact code_2050
  · exact code_2052
  · exact code_2056
  · exact code_2064
  · exact code_2176
  · exact code_2560
  · exact code_3072
  · exact code_4097
  · exact code_4098
  · exact code_4100
  · exact code_4112
  · exact code_4160
  · exact code_4224
  · exact code_4608
  · exact code_5120
  · exact code_6432
  · exact code_8194
  · exact code_8200
  · exact code_8208
  · exact code_8224
  · exact code_8320
  · exact code_8448
  · exact code_8704
  · exact code_10305
  · exact code_12288
  · exact code_16385
  · exact code_16388
  · exact code_16400
  · exact code_16416
  · exact code_16448
  · exact code_16640
  · exact code_17026
  · exact code_17408
  · exact code_18432
  · exact code_24576
  · exact code_32769
  · exact code_32770
  · exact code_32784
  · exact code_32800
  · exact code_32832
  · exact code_32896
  · exact code_33024
  · exact code_33280
  · exact code_34816
  · exact code_41988
  · exact code_53256
private theorem universe_checked : vertices.image code = vertexUniverse.toFinset := by
  ext n
  constructor
  · intro h
    obtain ⟨v,hv,heq⟩ := mem_image.mp h
    rw [← heq]
    exact List.mem_toFinset.mpr (code_forward v hv)
  · intro h
    exact code_backward n (List.mem_toFinset.mp h)
private theorem mask_in_universe (v : Vertex) : mask v ∈ vertexUniverse := by
  have h : mask v ∈ vertices.image code := mem_image.mpr ⟨v.val, v.property, rfl⟩
  rw [universe_checked] at h
  simpa using h
private theorem of_mask (n : Nat) (hn : n ∈ vertexUniverse) :
    ∃ v : Vertex, mask v = n := by
  have h : n ∈ vertices.image code := by
    rw [universe_checked]
    simpa using hn
  obtain ⟨v, hv, eq⟩ := mem_image.mp h
  exact ⟨⟨v,hv⟩, eq⟩
private theorem support_iff (v : Vertex) (i : Fin 16) :
    i.val ∈ maskSupport (mask v) ↔ i ∈ v.val := by
  have recover : (mask v).bitIndices.toFinset = v.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := v.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  calc
    i.val ∈ maskSupport (mask v) ↔ (mask v).testBit i.val = true := by
      simp [maskSupport, Nat.testBit_eq_decide_div_mod_eq, i.isLt]
    _ ↔ i.val ∈ (mask v).bitIndices := Nat.mem_bitIndices.symm
    _ ↔ i.val ∈ (mask v).bitIndices.toFinset := List.mem_toFinset.symm
    _ ↔ i ∈ v.val := by
      rw [recover]
      constructor
      · intro h
        obtain ⟨j,hj,heq⟩ := mem_image.mp h
        exact (Fin.ext heq) ▸ hj
      · intro h
        exact mem_image_of_mem Fin.val h
private theorem support_lt {a i : Nat} (h : i ∈ maskSupport a) : i < 16 := by
  exact List.mem_range.mp (List.mem_filter.mp h).1
private def GoodPair (a b : Nat) : Prop :=
  a ≠ b ∧ (∀ i ∈ maskSupport a, i ∉ maskSupport b) ∧
  (∀ s ∈ seed, ¬ (a ∈ s ∧ b ∈ s))
private def GoodBlock (B : Finset Nat) : Prop :=
  (∀ v ∈ B, v ∈ vertexUniverse) ∧
  (∀ i : Fin 16, ∃ v ∈ B, i.val ∈ maskSupport v) ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → GoodPair a b)
private structure Model (r : Nat) where
  selected : Finset Nat → Prop
  valid : ∀ B, selected B → GoodBlock B
  covers : ∀ a b, a ∈ vertexUniverse → b ∈ vertexUniverse → GoodPair a b →
    ∃ B, selected B ∧ a ∈ B ∧ b ∈ B
  unique : ∀ B C, selected B → selected C → ∀ a b : Nat, a ≠ b →
    a ∈ B → b ∈ B → a ∈ C → b ∈ C → B = C
  pivot : ∃ B, selected B ∧ 15 ∈ B ∧ 576 ∈ B ∧ r ∈ B
private def block (K : Cliques) (p : Fin 111) : Finset Nat := (K p).image mask
private theorem at_block {K : Cliques} {p : Fin 111} {v : Vertex}
    (hv : mask v ∈ block K p) : v ∈ K p := by
  obtain ⟨w, hw, eq⟩ := mem_image.mp hv
  exact mask_injective eq ▸ hw
private theorem at_block' {K : Cliques} {p : Fin 111} {v : Vertex}
    (hv : v ∈ K p) : mask v ∈ block K p := mem_image_of_mem mask hv
private theorem same_point {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p q : Fin 111} (hp : p ∈ P) (hq : q ∈ P) {a b : Nat} (ne : a ≠ b)
    (ap : a ∈ block K p) (bp : b ∈ block K p)
    (aq : a ∈ block K q) (bq : b ∈ block K q) : p = q := by
  obtain ⟨x, hx, ex⟩ := mem_image.mp ap
  obtain ⟨y, hy, ey⟩ := mem_image.mp bp
  have nxy : x ≠ y := by
    intro eq
    apply ne
    exact ex.symm.trans ((congrArg mask eq).trans ey)
  have dis := (h.2.2.2 x y nxy).2 p hp hx hy
  obtain ⟨z, _, uniq⟩ := (h.2.2.2 x y nxy).1.mp dis
  have xq : x ∈ K q := at_block (ex.symm ▸ aq)
  have yq : y ∈ K q := at_block (ey.symm ▸ bq)
  exact (uniq p ⟨hp,hx,hy⟩).trans (uniq q ⟨hq,xq,yq⟩).symm
private theorem fresh_valid {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (s : Seeded P K) {p : Fin 111} (hp : p ∈ P)
    (fresh : block K p ∉ seed) : GoodBlock (block K p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, _, eq⟩ := mem_image.mp ha
    exact eq ▸ mask_in_universe v
  · intro i
    obtain ⟨v,hv,hi⟩ := covers_coordinate h hp i
    exact ⟨mask v, at_block' hv, (support_iff v i).mpr hi⟩
  · intro a ha b hb ne
    refine ⟨ne, ?_, ?_⟩
    · intro i hi hj
      obtain ⟨x,hx,ex⟩ := mem_image.mp ha
      obtain ⟨y,hy,ey⟩ := mem_image.mp hb
      have nxy : x ≠ y := by
        intro eq
        apply ne
        exact ex.symm.trans ((congrArg mask eq).trans ey)
      let j : Fin 16 := ⟨i,support_lt hi⟩
      have xi : j ∈ x.val := (support_iff x j).mp (ex.symm ▸ hi)
      have yi : j ∈ y.val := (support_iff y j).mp (ey.symm ▸ hj)
      exact Finset.disjoint_left.mp ((h.2.2.2 x y nxy).2 p hp hx hy) xi yi
    · intro B hB hab
      obtain ⟨q,hq,eq⟩ := s B hB
      have eq' : block K q = B := eq
      have pq := same_point h hp hq ne ha hb (eq'.symm ▸ hab.1) (eq'.symm ▸ hab.2)
      apply fresh
      exact pq.symm ▸ (eq'.symm ▸ hB)
private theorem fresh_cover {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {a b : Nat} (ha : a ∈ vertexUniverse) (hb : b ∈ vertexUniverse)
    (good : GoodPair a b) :
    ∃ p ∈ P, block K p ∉ seed ∧ a ∈ block K p ∧ b ∈ block K p := by
  obtain ⟨x,ex⟩ := of_mask a ha
  obtain ⟨y,ey⟩ := of_mask b hb
  have ne : x ≠ y := by
    intro eq
    exact good.1 (ex.symm.trans ((congrArg mask eq).trans ey))
  have dis : Disjoint x.val y.val := by
    rw [Finset.disjoint_left]
    intro i hx hy
    exact good.2.1 i.val (ex ▸ (support_iff x i).mpr hx)
      (ey ▸ (support_iff y i).mpr hy)
  obtain ⟨p,⟨hp,hx,hy⟩,_⟩ := (h.2.2.2 x y ne).1.mp dis
  have ap : a ∈ block K p := ex ▸ at_block' hx
  have bp : b ∈ block K p := ey ▸ at_block' hy
  exact ⟨p,hp,fun hs => good.2.2 _ hs ⟨ap,bp⟩,ap,bp⟩
set_option maxRecDepth 8192 in
private theorem no_seed_pivot : ∀ B ∈ seed, ¬ (15 ∈ B ∧ 576 ∈ B) := by
  intro B hB
  simp only [seed, mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private def model_of_cover {r : Nat} {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (s : Seeded P K)
    (pivot : ∃ p ∈ P, ({15,576,r} : Finset Nat) ⊆ block K p) : Model r where
  selected B := B ∉ seed ∧ ∃ p ∈ P, block K p = B
  valid := by
    intro B hB
    obtain ⟨fresh,p,hp,rfl⟩ := hB
    exact fresh_valid h s hp fresh
  covers := by
    intro a b ha hb good
    obtain ⟨p,hp,fresh,ap,bp⟩ := fresh_cover h ha hb good
    exact ⟨block K p,⟨fresh,p,hp,rfl⟩,ap,bp⟩
  unique := by
    intro B C hB hC a b ne aB bB aC bC
    obtain ⟨_,p,hp,rfl⟩ := hB
    obtain ⟨_,q,hq,rfl⟩ := hC
    exact congrArg (block K) (same_point h hp hq ne aB bB aC bC)
  pivot := by
    obtain ⟨p,hp,sub⟩ := pivot
    have a : 15 ∈ block K p := sub (by simp)
    have b : 576 ∈ block K p := sub (by simp)
    have c : r ∈ block K p := sub (by simp)
    have fresh : block K p ∉ seed := fun hs => no_seed_pivot _ hs ⟨a,b⟩
    exact ⟨block K p,⟨fresh,p,hp,rfl⟩,a,b,c⟩
private theorem case_of_noModel (r : Nat) (noModel : Model r → False) : Case r := by
  rintro ⟨P,K,h,s,pivot⟩
  exact noModel (model_of_cover h s pivot)
end LTS723V26H2Bridge
namespace LTS723V26H2Enumeration
private def covered (support : Nat → List Nat) (chosen : List Nat) (c : Nat) : Bool :=
  chosen.any fun v => decide (c ∈ support v)
private def candidates (support : Nat → List Nat) (compatible : Nat → Nat → Bool)
    (universum chosen : List Nat) (c : Nat) : List Nat :=
  universum.filter fun v =>
    decide (c ∈ support v) && chosen.all (fun a => compatible a v)
private def enumerate (support : Nat → List Nat) (compatible : Nat → Nat → Bool)
    (universum : List Nat) : List Nat → List Nat → List (List Nat)
  | [], chosen => [chosen]
  | c :: cs, chosen =>
    if covered support chosen c = true then
      enumerate support compatible universum cs chosen
    else
      (candidates support compatible universum chosen c).flatMap fun v =>
        enumerate support compatible universum cs (v :: chosen)
theorem advance (support : Nat → List Nat) (target chosen todo : List Nat)
    (c a : Nat) (ha : a ∈ chosen) (hc : c ∈ support a)
    (hsub : ∀ v ∈ chosen, v ∈ target)
    (hd : ∀ u ∈ target, ∀ v ∈ target, u ≠ v →
      ∀ d ∈ support u, d ∉ support v)
    (hn : ∀ v ∈ target, v ∉ chosen → ∃ d ∈ c :: todo, d ∈ support v) :
    ∀ v ∈ target, v ∉ chosen → ∃ d ∈ todo, d ∈ support v := by
  intro v hv hnv
  obtain ⟨d, hdt, hdv⟩ := hn v hv hnv
  rcases List.mem_cons.mp hdt with h | h
  · subst d
    have ne : a ≠ v := by
      intro eq
      subst v
      exact hnv ha
    exact (hd a (hsub a ha) v hv ne c hc hdv).elim
  · exact ⟨d, h, hdv⟩
theorem enumerate_complete (support : Nat → List Nat)
    (compatible : Nat → Nat → Bool) (universum target : List Nat)
    (hu : ∀ v ∈ target, v ∈ universum)
    (hp : ∀ a ∈ target, ∀ b ∈ target, a ≠ b → compatible a b = true)
    (hd : ∀ a ∈ target, ∀ b ∈ target, a ≠ b →
      ∀ c ∈ support a, c ∉ support b)
    (todo chosen : List Nat)
    (hs : ∀ v ∈ chosen, v ∈ target)
    (hc : ∀ c ∈ todo, ∃ v ∈ target, c ∈ support v)
    (hn : ∀ v ∈ target, v ∉ chosen → ∃ c ∈ todo, c ∈ support v) :
    ∃ out ∈ enumerate support compatible universum todo chosen,
      ∀ v, v ∈ out ↔ v ∈ target := by
  induction todo generalizing chosen with
  | nil =>
      refine ⟨chosen, by simp [enumerate], ?_⟩
      intro v
      refine ⟨hs v, ?_⟩
      intro hv
      by_contra hnv
      obtain ⟨c, h, _⟩ := hn v hv hnv
      simp at h
  | cons c cs ih =>
      have hc' : ∀ d ∈ cs, ∃ v ∈ target, d ∈ support v := by
        intro d h
        exact hc d (List.mem_cons.mpr (Or.inr h))
      by_cases h : covered support chosen c = true
      · have hx : ∃ a ∈ chosen, decide (c ∈ support a) = true :=
          List.any_eq_true.mp h
        obtain ⟨a, ha, hca⟩ := hx
        have hca' : c ∈ support a := by simpa using hca
        obtain ⟨out, hout, heq⟩ := ih chosen hs hc'
          (advance support target chosen cs c a ha hca' hs hd hn)
        exact ⟨out, by simpa only [enumerate, if_pos h] using hout, heq⟩
      · obtain ⟨w, hw, hcw⟩ := hc c (by simp)
        have nw : w ∉ chosen := by
          intro hm
          apply h
          exact List.any_eq_true.mpr ⟨w, hm, decide_eq_true hcw⟩
        have hw' : w ∈ candidates support compatible universum chosen c := by
          unfold candidates
          apply List.mem_filter.mpr
          refine ⟨hu w hw, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hcw, List.all_eq_true.mpr ?_⟩
          intro a ha
          apply hp a (hs a ha) w hw
          intro eq
          subst a
          exact nw ha
        have hs' : ∀ v ∈ w :: chosen, v ∈ target := by
          intro v hv
          rcases List.mem_cons.mp hv with eq | hv
          · subst v
            exact hw
          · exact hs v hv
        have hn' : ∀ v ∈ target, v ∉ w :: chosen →
            ∃ d ∈ c :: cs, d ∈ support v := by
          intro v hv hv'
          exact hn v hv (fun hm => hv' (List.mem_cons.mpr (Or.inr hm)))
        obtain ⟨out, hout, heq⟩ := ih (w :: chosen) hs' hc'
          (advance support target (w :: chosen) cs c w (by simp) hcw hs' hd hn')
        refine ⟨out, ?_, heq⟩
        simp only [enumerate, if_neg h]
        exact List.mem_flatMap.mpr ⟨w, hw', hout⟩
private def vertexUniverse : List Nat := [15, 17, 18, 20, 24, 33, 34, 36, 40, 66, 68, 72, 129, 132, 136, 240, 257, 258, 260, 264, 320, 384, 513, 516, 520, 544, 576, 1025, 1026, 1032, 1056, 1088, 1152, 1808, 2050, 2052, 2056, 2064, 2176, 2560, 3072, 4097, 4098, 4100, 4112, 4160, 4224, 4608, 5120, 6432, 8194, 8200, 8208, 8224, 8320, 8448, 8704, 10305, 12288, 16385, 16388, 16400, 16416, 16448, 16640, 17026, 17408, 18432, 24576, 32769, 32770, 32784, 32800, 32832, 32896, 33024, 33280, 34816, 41988, 53256]
private def seed : List (List Nat) := [[34, 132, 1808, 10305, 53256], [17, 72, 6432, 17026, 41988], [15, 240, 5120, 8704, 18432, 33024], [15, 1808, 4224, 8224, 16448, 34816], [15, 1088, 6432, 8320, 16400, 33280], [240, 513, 2056, 4098, 16640, 41988], [240, 257, 516, 3072, 8194, 53256], [20, 264, 5120, 10305, 17026, 32800]]
private def maskSupport (v : Nat) : List Nat :=
  (List.range 16).filter fun i => (v / 2^i) % 2 == 1
private def maskCompatible (a b : Nat) : Bool :=
  (maskSupport a).all (fun c => decide (c ∉ maskSupport b)) &&
    seed.all (fun s => decide (¬ (a ∈ s ∧ b ∈ s)))
private def pivotRows : List (List Nat) := [[12288, 16640, 32896, 1056, 2064, 15, 576], [12288, 17408, 384, 32800, 2064, 15, 576], [12288, 16640, 1152, 32800, 2064, 15, 576], [3072, 8448, 32896, 16416, 4112, 15, 576], [24576, 3072, 384, 32800, 4112, 15, 576], [17408, 8448, 2176, 32800, 4112, 15, 576], [12288, 16640, 2176, 1056, 32784, 15, 576], [12288, 3072, 384, 16416, 32784, 15, 576]]
end LTS723V26H2Enumeration
namespace LTS723V26H2Fast
open LTS723V26H2Enumeration
private def availableFor (compatible : Nat → Nat → Bool)
    (universum chosen : List Nat) : List Nat :=
  universum.filter fun v => chosen.all (fun a => compatible a v)
private def enumerateFast (support : Nat → List Nat) (compatible : Nat → Nat → Bool) :
    List Nat → List Nat → List Nat → List (List Nat)
  | [], chosen, _ => [chosen]
  | c :: cs, chosen, available =>
    if covered support chosen c = true then
      enumerateFast support compatible cs chosen available
    else
      (available.filter fun v => decide (c ∈ support v)).flatMap fun v =>
        enumerateFast support compatible cs (v :: chosen)
          (available.filter fun w => compatible v w)
theorem candidates_eq (support : Nat → List Nat) (compatible : Nat → Nat → Bool)
    (universum chosen : List Nat) (c : Nat) :
    (availableFor compatible universum chosen).filter (fun v => decide (c ∈ support v)) =
      candidates support compatible universum chosen c := by
  simp [availableFor, candidates, List.filter_filter, Bool.and_comm]
theorem available_cons (compatible : Nat → Nat → Bool)
    (universum chosen : List Nat) (v : Nat) :
    availableFor compatible universum (v :: chosen) =
      (availableFor compatible universum chosen).filter (fun w => compatible v w) := by
  simp [availableFor, List.filter_filter, Bool.and_comm]
theorem enumerateFast_eq (support : Nat → List Nat) (compatible : Nat → Nat → Bool)
    (universum todo chosen : List Nat) :
    enumerateFast support compatible todo chosen (availableFor compatible universum chosen) =
      enumerate support compatible universum todo chosen := by
  induction todo generalizing chosen with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : covered support chosen c = true
      · simp only [enumerateFast, enumerate, if_pos h]
        exact ih chosen
      · simp only [enumerateFast, enumerate, if_neg h]
        rw [candidates_eq]
        apply congrArg (fun f => (candidates support compatible universum chosen c).flatMap f)
        funext v
        rw [← available_cons compatible universum chosen v]
        exact ih (v :: chosen)
end LTS723V26H2Fast
namespace LTS723V26H2Enumeration
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem pivot_checked :
    enumerate maskSupport maskCompatible vertexUniverse (List.range 16) [15,576] =
      pivotRows := by
  rw [← LTS723V26H2Fast.enumerateFast_eq maskSupport maskCompatible vertexUniverse (List.range 16) [15,576]]
  decide +kernel
theorem pivot_complete (target : List Nat)
    (hu : ∀ v ∈ target, v ∈ vertexUniverse)
    (hp : ∀ a ∈ target, ∀ b ∈ target, a ≠ b → maskCompatible a b = true)
    (hd : ∀ a ∈ target, ∀ b ∈ target, a ≠ b →
      ∀ c ∈ maskSupport a, c ∉ maskSupport b)
    (h15 : 15 ∈ target) (h576 : 576 ∈ target)
    (hc : ∀ c ∈ List.range 16, ∃ v ∈ target, c ∈ maskSupport v)
    (hn : ∀ v ∈ target, ∃ c ∈ List.range 16, c ∈ maskSupport v) :
    ∃ out ∈ pivotRows, ∀ v, v ∈ out ↔ v ∈ target := by
  have hs : ∀ v ∈ ([15,576] : List Nat), v ∈ target := by
    intro v hv
    have h : v = 15 ∨ v = 576 := by simpa using hv
    rcases h with rfl | rfl
    · exact h15
    · exact h576
  obtain ⟨out, hout, heq⟩ := enumerate_complete maskSupport maskCompatible
    vertexUniverse target hu hp hd (List.range 16) [15,576] hs hc
    (fun v hv _ => hn v hv)
  exact ⟨out, pivot_checked ▸ hout, heq⟩
end LTS723V26H2Enumeration
namespace LTS723V26H2Bridge
open Finset
private theorem seed_list_checked :
    LTS723V26H2Enumeration.seed.toFinset.image (fun s : List Nat => s.toFinset) = seed := by
  decide
private theorem compatible_of_good {a b : Nat} (h : GoodPair a b) :
    LTS723V26H2Enumeration.maskCompatible a b = true := by
  change ((maskSupport a).all (fun c => decide (c ∉ maskSupport b)) &&
    LTS723V26H2Enumeration.seed.all (fun s => decide (¬ (a ∈ s ∧ b ∈ s)))) = true
  simp only [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro c hc
    exact decide_eq_true (h.2.1 c hc)
  · intro s hs
    apply decide_eq_true
    intro hab
    have hb : s.toFinset ∈ seed := by
      rw [← seed_list_checked]
      exact mem_image.mpr ⟨s,by simpa using hs,rfl⟩
    exact h.2.2 _ hb ⟨by simpa using hab.1,by simpa using hab.2⟩
private theorem nonempty_checked : vertexUniverse.all (fun v =>
    (List.range 16).any (fun i => decide (i ∈ maskSupport v))) = true := by
  decide
private theorem nonempty_support (v : Nat) (hv : v ∈ vertexUniverse) :
    ∃ i ∈ List.range 16, i ∈ maskSupport v := by
  obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp ((List.all_eq_true.mp nonempty_checked) v hv)
  exact ⟨i,hi,by simpa using hm⟩
private def localCandidates (a b : Nat) : List (List Nat) :=
  LTS723V26H2Enumeration.enumerate LTS723V26H2Enumeration.maskSupport
    LTS723V26H2Enumeration.maskCompatible LTS723V26H2Enumeration.vertexUniverse (List.range 16) [a,b]
theorem selected_enumerated {r : Nat} (m : Model r) (B : Finset Nat)
    (hB : m.selected B) {a b : Nat} (ha : a ∈ B) (hb : b ∈ B) :
    ∃ out ∈ localCandidates a b, out.toFinset = B := by
  have good := m.valid B hB
  have hu : ∀ v ∈ B.toList, v ∈ LTS723V26H2Enumeration.vertexUniverse := by
    intro v hv
    exact good.1 v (by simpa using hv)
  have hp : ∀ u ∈ B.toList, ∀ v ∈ B.toList, u ≠ v →
      LTS723V26H2Enumeration.maskCompatible u v = true := by
    intro u hu v hv ne
    exact compatible_of_good (good.2.2 u (by simpa using hu) v (by simpa using hv) ne)
  have hd : ∀ u ∈ B.toList, ∀ v ∈ B.toList, u ≠ v →
      ∀ c ∈ LTS723V26H2Enumeration.maskSupport u, c ∉ LTS723V26H2Enumeration.maskSupport v := by
    intro u hu v hv ne
    exact (good.2.2 u (by simpa using hu) v (by simpa using hv) ne).2.1
  have hs : ∀ v ∈ ([a,b] : List Nat), v ∈ B.toList := by
    intro v hv
    have h : v = a ∨ v = b := by simpa using hv
    rcases h with rfl | rfl
    · simpa using ha
    · simpa using hb
  have hc : ∀ c ∈ List.range 16, ∃ v ∈ B.toList,
      c ∈ LTS723V26H2Enumeration.maskSupport v := by
    intro c h
    let i : Fin 16 := ⟨c,List.mem_range.mp h⟩
    obtain ⟨v,hv,hm⟩ := good.2.1 i
    exact ⟨v,by simpa using hv,hm⟩
  have hn : ∀ v ∈ B.toList, v ∉ ([a,b] : List Nat) →
      ∃ c ∈ List.range 16, c ∈ LTS723V26H2Enumeration.maskSupport v := by
    intro v hv _
    exact nonempty_support v (good.1 v (by simpa using hv))
  obtain ⟨out,hout,heq⟩ := LTS723V26H2Enumeration.enumerate_complete
    LTS723V26H2Enumeration.maskSupport LTS723V26H2Enumeration.maskCompatible
    LTS723V26H2Enumeration.vertexUniverse B.toList hu hp hd (List.range 16) [a,b] hs hc hn
  refine ⟨out,hout,?_⟩
  ext v
  simpa using heq v
theorem candidate_cover {r : Nat} (m : Model r) {a b : Nat}
    (ha : a ∈ vertexUniverse) (hb : b ∈ vertexUniverse) (h : GoodPair a b) :
    ∃ out ∈ localCandidates a b, m.selected out.toFinset := by
  obtain ⟨B,hB,ab,bb⟩ := m.covers a b ha hb h
  obtain ⟨out,hout,eq⟩ := selected_enumerated m B hB ab bb
  exact ⟨out,hout,eq.symm ▸ hB⟩
theorem candidate_pivot {r : Nat} (m : Model r) :
    ∃ out ∈ LTS723V26H2Enumeration.pivotRows, m.selected out.toFinset ∧ r ∈ out := by
  obtain ⟨B,hB,a,b,hr⟩ := m.pivot
  obtain ⟨out,hout,eq⟩ := selected_enumerated m B hB a b
  have hrows : localCandidates 15 576 = LTS723V26H2Enumeration.pivotRows :=
    LTS723V26H2Enumeration.pivot_checked
  rw [hrows] at hout
  have rs : r ∈ out.toFinset := eq.symm ▸ hr
  exact ⟨out,hout,eq.symm ▸ hB,by simpa using rs⟩
theorem selected_conflict {r : Nat} (m : Model r) {B C : Finset Nat}
    (hB : m.selected B) (hC : m.selected C) (different : B ≠ C)
    {a b : Nat} (ne : a ≠ b) (aB : a ∈ B) (bB : b ∈ B)
    (aC : a ∈ C) (bC : b ∈ C) : False :=
  different (m.unique B C hB hC a b ne aB bB aC bC)
end LTS723V26H2Bridge
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

open LTS723V26H2Bridge

def H1 : Prop :=
  ¬ ∃ (P : Finset (Fin 111))
      (K : LTS723V26H2Bridge.Cliques),
    LTS723V26H2Bridge.Cover P K ∧
    LTS723V26H2Bridge.Seeded P K ∧
    ∃ p ∈ P, LTS723V26H2Bridge.block K p =
      ({12288, 17408, 384, 32800, 2064, 15, 576} : Finset Nat)

def H2 : Prop :=
  ¬ ∃ (P : Finset (Fin 111))
      (K : LTS723V26H2Bridge.Cliques),
    LTS723V26H2Bridge.Cover P K ∧
    LTS723V26H2Bridge.Seeded P K ∧
    ∃ p ∈ P, LTS723V26H2Bridge.block K p =
      ({12288, 16640, 1152, 32800, 2064, 15, 576} : Finset Nat)

def H3 : Prop :=
  ¬ ∃ (P : Finset (Fin 111))
      (K : LTS723V26H2Bridge.Cliques),
    LTS723V26H2Bridge.Cover P K ∧
    LTS723V26H2Bridge.Seeded P K ∧
    ∃ p ∈ P, LTS723V26H2Bridge.block K p =
      ({24576, 3072, 384, 32800, 4112, 15, 576} : Finset Nat)

def H4 : Prop :=
  ¬ ∃ (P : Finset (Fin 111))
      (K : LTS723V26H2Bridge.Cliques),
    LTS723V26H2Bridge.Cover P K ∧
    LTS723V26H2Bridge.Seeded P K ∧
    ∃ p ∈ P, LTS723V26H2Bridge.block K p =
      ({17408, 8448, 2176, 32800, 4112, 15, 576} : Finset Nat)

theorem selectedPivotRows :
    LTS723V26H2Enumeration.pivotRows.filter
      (fun xs => decide (32800 ∈ xs)) =
    [[12288, 17408, 384, 32800, 2064, 15, 576], [12288, 16640, 1152, 32800, 2064, 15, 576], [24576, 3072, 384, 32800, 4112, 15, 576], [17408, 8448, 2176, 32800, 4112, 15, 576]] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  change LTS723V26H2Bridge.Case 32800
  rintro ⟨P,K,h,s,pivot⟩
  let m : LTS723V26H2Bridge.Model 32800 :=
    LTS723V26H2Bridge.model_of_cover h s pivot
  obtain ⟨row,hrow,hs,hr⟩ :=
    LTS723V26H2Bridge.candidate_pivot m
  have hm : row ∈
      LTS723V26H2Enumeration.pivotRows.filter
        (fun xs => decide (32800 ∈ xs)) :=
    List.mem_filter.mpr
      ⟨hrow,decide_eq_true hr⟩
  rw [selectedPivotRows] at hm
  change row.toFinset ∉ LTS723V26H2Bridge.seed ∧
    ∃ q ∈ P, LTS723V26H2Bridge.block K q =
      row.toFinset at hs
  obtain ⟨_,q,hq,heq⟩ := hs
  simp only [List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with e1 | e2 | e3 | e4
  · apply h1
    refine ⟨P,K,h,s,q,hq,?_⟩
    rw [heq,e1]
    decide +kernel
  · apply h2
    refine ⟨P,K,h,s,q,hq,?_⟩
    rw [heq,e2]
    decide +kernel
  · apply h3
    refine ⟨P,K,h,s,q,hq,?_⟩
    rw [heq,e3]
    decide +kernel
  · apply h4
    refine ⟨P,K,h,s,q,hq,?_⟩
    rw [heq,e4]
    decide +kernel

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
