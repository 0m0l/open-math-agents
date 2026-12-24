import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count edges between independent parts and sum the available degrees. -/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ U W A M hUW hSA hUi hWi hAi hcap E
  classical
  let X := U.toFinset
  let Y := W.toFinset
  let S := X ∪ Y
  let Z := A.toFinset
  let K (I J : Finset V) := ∑ x ∈ I, #(J.filter (G.Adj x))
  have hXY : Disjoint X Y := by
    simpa only [X, Y, ← Finset.disjoint_coe, Set.coe_toFinset] using hUW
  have coS : (S : Set V) = U∪W := by simp [S, X, Y]
  have coSZ : ((S∪Z : Finset V) : Set V) = (U∪W)∪A := by simp [coS, Z]
  have hSZ : Disjoint S Z := by
    simpa only [← Finset.disjoint_coe, coS, Z, Set.coe_toFinset] using hSA
  have symm (I J : Finset V) : K I J = K J I := by
    simp only [K, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [G.adj_comm]
  have left (I J T : Finset V) (h : Disjoint I J) :
      K (I ∪ J) T = K I T + K J T := Finset.sum_union h
  have right (I J T : Finset V) (h : Disjoint J T) :
      K I (J ∪ T) = K I J + K I T := by
    rw [symm I, left _ _ _ h, symm J I, symm T I]
  have zero (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : K I I = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hxy => hi hx hy hxy.ne hxy
  have hX : K X X = 0 := zero X (by simpa only [X, Set.coe_toFinset] using hUi)
  have hY : K Y Y = 0 := zero Y (by simpa only [Y, Set.coe_toFinset] using hWi)
  have hZ : K Z Z = 0 := zero Z (by simpa only [Z, Set.coe_toFinset] using hAi)
  have expand (I J : Finset V) (h : Disjoint I J) :
      K (I ∪ J) (I ∪ J) = K I I + K J J + 2*K I J := by
    rw [left _ _ _ h, right _ _ _ h, right _ _ _ h, symm J I]
    omega
  have count (I : Finset V) : 2*E ↑I = K I I :=
    two_mul_induce_edgeSet_ncard G I
  have hS := count S
  have hT := count (S∪Z)
  rw [coS] at hS
  rw [coSZ, expand _ _ hSZ, hZ] at hT
  have hprod : K X Y ≤ U.ncard*W.ncard := by
    calc
      K X Y ≤ ∑ x ∈ X, #Y :=
        Finset.sum_le_sum (fun x _ => Finset.card_filter_le _ _)
      _ = _ := by simp [X, Y, Set.ncard_eq_toFinset_card']
  have hrow : K S (S∪Z) ≤ (U∪W).ncard*M := by
    calc
      K S (S∪Z) ≤ ∑ z ∈ S, M := by
        apply Finset.sum_le_sum
        intro z hz
        have hf : (S∪Z).filter (G.Adj z) =
            (G.neighborSet z ∩ ((U∪W)∪A)).toFinset := by
          ext x
          rw [Finset.mem_filter, ← Finset.mem_coe, coSZ, Set.mem_toFinset]
          exact and_comm
        rw [hf, ← Set.ncard_eq_toFinset_card']
        exact hcap z (by rw [← coS]; exact Finset.mem_coe.mpr hz)
      _ = _ := by
        have hcard : #S = (U∪W).ncard := by rw [← coS, Set.ncard_coe_finset]
        simp [hcard]
  rw [right _ _ _ hSZ] at hrow
  constructor
  · rw [show S = X∪Y from rfl, expand _ _ hXY, hX, hY] at hS
    omega
  · omega
