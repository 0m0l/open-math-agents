import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Express the edge count between disjoint sets using induced edge counts. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ A B k t
  dsimp only
  intro hi hd hk F
  classical
  let P := A.toFinset
  let Q := B.toFinset
  have hP : (P : Set V) = A := Set.coe_toFinset A
  have hQ : (Q : Set V) = B := Set.coe_toFinset B
  have hp : #P = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  have hq : #Q = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
  have hPQ : Disjoint P Q := by
    rw [← Finset.disjoint_coe, hP, hQ]
    exact hd
  let edgeCount (S : Set V) := (G.induce S).edgeSet.ncard
  let cross (S T : Finset V) : ℕ := ∑ x ∈ S, #(T.filter (G.Adj x))
  have cross_ite (S T : Finset V) :
      cross S T = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    simp only [cross, Finset.card_filter]
  have cross_comm (S T : Finset V) : cross S T = cross T S := by
    rw [cross_ite, cross_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have cross_union (S T U : Finset V) (hST : Disjoint S T) :
      cross (S ∪ T) U = cross S U + cross T U := by
    simp only [cross, Finset.sum_union hST]
  have cross_self (S : Finset V) : cross S S = 2 * edgeCount S :=
    (two_mul_induce_edgeSet_ncard G S).symm
  have hzero : cross P P = 0 := by
    rw [cross_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hxA : x ∈ A := by rw [← hP]; exact hx
    have hyA : y ∈ A := by rw [← hP]; exact hy
    by_cases hxy : x = y
    · subst y
      simp
    · simp [hi hxA hyA hxy]
  have hA : edgeCount A = 0 := by
    have h := cross_self P
    rw [hzero, hP] at h
    omega
  have hcross : cross P Q + edgeCount B = edgeCount (A ∪ B) := by
    have h := cross_self (P ∪ Q)
    rw [cross_union P Q _ hPQ, cross_comm P (P ∪ Q), cross_comm Q (P ∪ Q),
      cross_union P Q _ hPQ, cross_union P Q _ hPQ, hzero, cross_comm Q P,
      cross_self Q, Finset.coe_union, hP, hQ] at h
    omega
  have h := F P Q hPQ (by rwa [hp, hq])
  change _ ≤ _ * edgeCount P + _ * cross P Q + _ * edgeCount Q at h
  rw [hp, hq, hP, hQ, hA, mul_zero, zero_add] at h
  let m := max 1 B.ncard
  let s := k - A.ncard
  have hs : s ≤ m := by
    have hm := le_max_right 1 B.ncard
    dsimp only [s, m]
    omega
  change t * m^2 ≤ m*s*cross P Q + s^2*edgeCount B at h
  change t * m^2 + s*(m-s)*edgeCount B ≤ m*s*edgeCount (A ∪ B)
  calc
    _ ≤ m*s*cross P Q + s^2*edgeCount B + s*(m-s)*edgeCount B :=
      Nat.add_le_add_right h _
    _ = m*s*edgeCount (A ∪ B) := by
      have hsum : m - s + s = m := Nat.sub_add_cancel hs
      calc
        _ = m*s*cross P Q + (m-s+s)*s*edgeCount B := by ring
        _ = _ := by rw [hsum, ← hcross]; ring
