import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2
import Mathlib

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2

-- Count the edges from a fixed independent triple to its complement.
-- With five vertices outside and at most nine such edges, some outside
-- vertex adds at most one edge.
private theorem extendThree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : Fintype.card V = 8)
    (hd : ∀ v, ((univ : Finset V).filter (G.Adj v)).card ≤ 3)
    (I : Finset V) (hi : I.card = 3) :
    ∃ v ∉ I, (I.filter (G.Adj v)).card ≤ 1 := by
  have hc : Iᶜ.card = 5 := by rw [card_compl,hi,hn]
  have he : (∑ v ∈ Iᶜ, (I.filter (G.Adj v)).card) =
      ∑ u ∈ I, (Iᶜ.filter (G.Adj u)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm]
  by_contra! h
  have bad : (10:ℕ) ≤ 9 := calc
    10 = ∑ _v ∈ Iᶜ, (2 : ℕ) := by simp [hc]
    _ ≤ ∑ v ∈ Iᶜ, (I.filter (G.Adj v)).card :=
      sum_le_sum fun v hv => h v (mem_compl.mp hv)
    _ = ∑ u ∈ I, (Iᶜ.filter (G.Adj u)).card := he
    _ ≤ ∑ _u ∈ I, (3 : ℕ) := sum_le_sum fun u _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd u)
    _ = 9 := by simp [hi]
  omega

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R2.H1 := by
  intro V _ G hcf hn hlo _ _ hα _
  classical
  have hd (v : V) : ((univ : Finset V).filter (G.Adj v)).card ≤ 3 := by
    let N := (univ : Finset V).filter (G.Adj v)
    have hN : G.IsIndepSet (N : Set V) := by
      intro x hx y hy _
      exact nbhd_indep G hcf v x hx y hy
    have h := hα _ hN
    rw [Set.ncard_coe_finset] at h
    change N.card ≤ 3
    omega
  rcases hn with h8 | h10
  · obtain ⟨I,hi,hI⟩ := indep_three G hcf (by omega)
    obtain ⟨v,hv,hadd⟩ := extendThree G h8 hd I hi
    have hdis : Disjoint I ({v} : Finset V) := by simpa using hv
    have hfree : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      intro x hx y hy
      by_cases e : x = y
      · subst x; simp
      exact hI x hx y hy e
    refine ⟨↑(I ∪ ({v} : Finset V)), ?_, ?_⟩
    · rw [Set.ncard_coe_finset,card_union_of_disjoint hdis,hi,card_singleton,h8]
      decide
    · have h := two_mul_induce G (I ∪ ({v} : Finset V))
      rw [D_union G I {v} hdis hfree] at h
      have hh : ({v} : Finset V).filter (G.Adj v) = ∅ := by simp
      simp only [sum_singleton,hh,card_empty,zero_add] at h
      rw [h8]
      omega
  · have hsum : 2 * G.edgeSet.ncard ≤ 30 := calc
      _ = ∑ v : V, ((univ : Finset V).filter (G.Adj v)).card := (deg_sum_univ G).symm
      _ ≤ ∑ _v : V, (3 : ℕ) := sum_le_sum fun v _ => hd v
      _ = 30 := by simp [h10]
    rw [h10] at hlo
    omega
