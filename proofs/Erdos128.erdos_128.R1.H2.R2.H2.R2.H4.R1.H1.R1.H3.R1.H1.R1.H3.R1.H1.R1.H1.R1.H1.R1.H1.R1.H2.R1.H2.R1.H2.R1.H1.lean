import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Count the edges of the three blocks and bound the edges incident to one block. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ A D M hAD hAi hDi hdeg E S
  classical
  let X := A.toFinset
  let Y := D.toFinset
  let Z := S.toFinset
  let K (I J : Finset V) := ∑ x ∈ I, #(J.filter (G.Adj x))
  have hXY : Disjoint X Y := by
    simpa only [X, Y, ← Finset.disjoint_coe, Set.coe_toFinset] using hAD
  have hZX : Disjoint Z X := by
    rw [← Finset.disjoint_coe, show (Z : Set V) = S from Set.coe_toFinset _,
      show (X : Set V) = A from Set.coe_toFinset _]
    exact Set.disjoint_left.mpr fun _ hz hx => hz (Or.inl hx)
  have hZY : Disjoint Z Y := by
    rw [← Finset.disjoint_coe, show (Z : Set V) = S from Set.coe_toFinset _,
      show (Y : Set V) = D from Set.coe_toFinset _]
    exact Set.disjoint_left.mpr fun _ hz hy => hz (Or.inr hy)
  have hZXY : Disjoint Z (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hZX, hZY⟩
  have hAll : Z ∪ (X ∪ Y) = univ := by
    ext z
    simp [X, Y, Z, S]
    tauto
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
  have hX : K X X = 0 := zero X (by simpa only [X, Set.coe_toFinset] using hAi)
  have hY : K Y Y = 0 := zero Y (by simpa only [Y, Set.coe_toFinset] using hDi)
  have expand (I J : Finset V) (h : Disjoint I J) :
      K (I ∪ J) (I ∪ J) = K I I + K J J + 2*K I J := by
    rw [left _ _ _ h, right _ _ _ h, right _ _ _ h, symm J I]
    omega
  have count (I : Finset V) : 2*E ↑I = K I I :=
    two_mul_induce_edgeSet_ncard G I
  have hAcount := count (Z ∪ X)
  have hDcount := count (Z ∪ Y)
  have hADcount := count (X ∪ Y)
  have hScount := count Z
  have hTot := count (Z ∪ (X ∪ Y))
  rw [expand _ _ hZX, hX] at hAcount
  rw [expand _ _ hZY, hY] at hDcount
  rw [expand _ _ hXY, hX, hY] at hADcount
  rw [expand _ _ hZXY, expand _ _ hXY, right _ _ _ hXY, hX, hY] at hTot
  have hU : E ↑(Z ∪ (X ∪ Y)) = G.edgeSet.ncard := by
    rw [hAll, Finset.coe_univ]
    exact Set.ncard_congr' G.induceUnivIso.mapEdgeSet
  rw [hU] at hTot
  simp only [Finset.coe_union, X, Y, Z, Set.coe_toFinset] at hAcount hDcount hADcount hScount
  have hRow : K Y univ ≤ D.ncard*M := by
    calc
      K Y univ ≤ ∑ z ∈ Y, M := by
        apply Finset.sum_le_sum
        intro z hz
        have hzD : z ∈ D := Set.mem_toFinset.mp hz
        have hzCap := hdeg z hzD
        rw [Set.ncard_eq_toFinset_card'] at hzCap
        have hNeighbors : (G.neighborSet z).toFinset = univ.filter (G.Adj z) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Set.mem_toFinset
        simpa only [hNeighbors] using hzCap
      _ = D.ncard*M := by simp [Y, Set.ncard_eq_toFinset_card']
  rw [← hAll, right _ _ _ hZXY, right _ _ _ hXY, symm Y Z, symm Y X, hY] at hRow
  simp only [X, Y, Z] at hTot hRow
  constructor <;> omega
