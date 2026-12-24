import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count each edge twice and bound the combined weight at its two endpoints. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P m q s
  classical
  dsimp only
  let R : Set V := ↑P
  let r := R.ncard
  let d (p : V) := (G.neighborSet p).ncard
  let g (p : V) := (G.neighborSet p ∩ R).ncard
  let f (p : V) := m * d p + q * g p
  let C := (m - q) * s + q * (2 * (r - 1))
  intro hroom hmax
  have hlocal (p z : V) (hp : p ∈ P) (hz : z ∈ P) (ha : G.Adj p z) :
      f p + f z ≤ C := by
    have hd : d p + d z ≤ s := hmax p z ha
    have hpR : d p + g p < r := hroom p hp
    have hzR : d z + g z < r := hroom z hz
    have hcap : d p + d z + (g p + g z) ≤ 2 * (r - 1) := by omega
    calc
      f p + f z = m * (d p + d z) + q * (g p + g z) := by dsimp [f]; ring
      _ ≤ ((m - q) + q) * (d p + d z) + q * (g p + g z) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = (m - q) * (d p + d z) + q * (d p + d z + (g p + g z)) := by ring
      _ ≤ C := Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hcap)
  have hg (p : V) : g p = #(P.filter (G.Adj p)) := by
    have hset : (↑(P.filter (G.Adj p)) : Set V) = G.neighborSet p ∩ R := by
      ext z
      simp [R, SimpleGraph.mem_neighborSet, and_comm]
    rw [← Set.ncard_coe_finset, hset]
  have hswap :
      (∑ p ∈ P, ∑ z ∈ P.filter (G.Adj p), f z) =
        ∑ p ∈ P, ∑ _z ∈ P.filter (G.Adj p), f p := by
    simp only [sum_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun z _ => by simp only [G.adj_comm]
  have hsum :
      (∑ p ∈ P, ∑ z ∈ P.filter (G.Adj p), (f p + f z)) =
        2 * (∑ p ∈ P, g p * f p) := by
    simp only [sum_add_distrib, hswap, sum_const, nsmul_eq_mul, Nat.cast_id, ← hg, two_mul]
  have hcount : (∑ p ∈ P, ∑ _z ∈ P.filter (G.Adj p), C) =
      2 * ((G.induce R).edgeSet.ncard * C) := by
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← sum_mul]
    rw [← two_mul_induce_edgeSet_ncard G P]
    exact Nat.mul_assoc _ _ _
  have hle :
      (∑ p ∈ P, ∑ z ∈ P.filter (G.Adj p), (f p + f z)) ≤
        ∑ p ∈ P, ∑ _z ∈ P.filter (G.Adj p), C := by
    exact sum_le_sum fun p hp => sum_le_sum fun z hz =>
      hlocal p z hp (mem_filter.mp hz).1 (mem_filter.mp hz).2
  rw [hsum, hcount] at hle
  change (∑ p ∈ P, g p * f p) ≤ (G.induce R).edgeSet.ncard * C
  omega
