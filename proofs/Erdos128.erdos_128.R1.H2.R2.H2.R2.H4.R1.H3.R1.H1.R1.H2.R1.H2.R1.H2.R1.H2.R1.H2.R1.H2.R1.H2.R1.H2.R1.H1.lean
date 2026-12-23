import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Count adjacent ordered pairs across the two independent sets and their common fill set. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G A B U
  dsimp only
  intro hA hB hAB hAU hBU
  classical
  let P := A.toFinset
  let Q := B.toFinset
  let W := U.toFinset
  have hP : (P : Set V) = A := Set.coe_toFinset A
  have hQ : (Q : Set V) = B := Set.coe_toFinset B
  have hW : (W : Set V) = U := Set.coe_toFinset U
  have hPQ : Disjoint P Q := by rwa [← Finset.disjoint_coe, hP, hQ]
  have hPW : Disjoint P W := by rwa [← Finset.disjoint_coe, hP, hW]
  have hQW : Disjoint Q W := by rwa [← Finset.disjoint_coe, hQ, hW]
  let edgeCount (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  let cross (S T : Finset V) : ℕ := ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0
  have cross_left (S T L : Finset V) (hST : Disjoint S T) :
      cross (S ∪ T) L = cross S L + cross T L := Finset.sum_union hST
  have cross_right (L S T : Finset V) (hST : Disjoint S T) :
      cross L (S ∪ T) = cross L S + cross L T := by
    simp only [cross, Finset.sum_union hST, Finset.sum_add_distrib]
  have cross_self (S : Finset V) : cross S S = 2 * edgeCount S := by
    simpa only [cross, edgeCount, Finset.card_filter] using
      (two_mul_induce_edgeSet_ncard G S).symm
  have pair (S T : Finset V) (hST : Disjoint S T) :
      2 * edgeCount (S ∪ T) = 2 * edgeCount S + 2 * edgeCount T + cross S T + cross T S := by
    rw [← cross_self (S ∪ T), cross_left S T (S ∪ T) hST, cross_right S S T hST,
      cross_right T S T hST, cross_self S, cross_self T]
    omega
  have whole := pair (P ∪ Q) W (Finset.disjoint_union_left.mpr ⟨hPW, hQW⟩)
  rw [cross_left P Q W hPQ, cross_right W P Q hPQ] at whole
  have empty_indep (L : Finset V) (hL : G.IsIndepSet (L : Set V)) : edgeCount L = 0 := by
    have hz : cross L L = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      by_cases hxy : x = y
      · subst y
        simp
      · simp [hL hx hy hxy]
    rw [cross_self L] at hz
    omega
  have hp : edgeCount P = 0 := empty_indep P (by rwa [hP])
  have hq : edgeCount Q = 0 := empty_indep Q (by rwa [hQ])
  have pw := pair P W hPW
  have qw := pair Q W hQW
  have total : edgeCount (P ∪ W) + edgeCount (Q ∪ W) + edgeCount (P ∪ Q) =
      edgeCount ((P ∪ Q) ∪ W) + edgeCount W := by omega
  dsimp only [edgeCount] at total
  rw [Finset.coe_union P W, Finset.coe_union Q W, Finset.coe_union (P ∪ Q) W,
    Finset.coe_union P Q, hP, hQ, hW] at total
  exact total
