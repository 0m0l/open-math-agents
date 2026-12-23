import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Give full weight to both roots and their common nonneighbors. Fill any
remaining mass uniformly from one root neighborhood after removing the other root.
The fill set is independent, so the new cost is linear in its weight.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) (k t : ℕ),
    Disjoint P Q → (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) → k ≤ #P+#Q →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → (k : ℚ) ≤ ∑ x, w x →
      (50*t : ℚ) ≤ 25 * ∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
    t*#Q ≤ #Q*(G.induce (P : Set V)).edgeSet.ncard +
      (k-#P)*(∑ x ∈ P, #(Q.filter (G.Adj x)))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x : V => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 28 ≤ n → n ≠ 31 → n ≠ 33 → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E R < 43 * n^2 →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (16 ≤ n → ∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    11 * n < 20 * S.ncard → 5 * S.ncard ≤ 3 * n → 91 * n^2 < 30000 * E R →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    e ≤ E (Set.univ \ N u) + d u*d v →
    e ≤ E (Set.univ \ N v) + d u*d v →
    (n/2 ≤ R.ncard+2 → n^2/50+1 ≤ E R+1) →
    (∀ p, p=u ∨ p=v → (n^2/50+1)*(d p-1) ≤
      (d p-1)*(E R+1)+(n/2-(R.ncard+2))*(E (N p ∪ R)-E R+(d p-1))) →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      ((50 * (n^2/50+1) : ℕ) : ℚ) ≤ 25 * ∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _ u v a b c
  dsimp only
  intro hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem hUbudget hVbudget hRoot F
  classical
  let crossEdges (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
  have crossEdges_eq_sum_ite
      (A B : Finset V) :
      crossEdges A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [crossEdges, Finset.card_filter]

  have crossEdges_comm
      (A B : Finset V) : crossEdges A B = crossEdges B A := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]

  have crossEdges_self_eq_two_mul_induce (S : Finset V) :
      crossEdges S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm

  have crossEdges_union_left
      {A B C : Finset V} (hAB : Disjoint A B) :
      crossEdges (A ∪ B) C = crossEdges A C + crossEdges B C := by
    simp only [crossEdges, Finset.sum_union hAB]

  have crossEdges_union_right
      {A B C : Finset V} (hBC : Disjoint B C) :
      crossEdges A (B ∪ C) = crossEdges A B + crossEdges A C := by
    rw [crossEdges_comm, crossEdges_union_left hBC, crossEdges_comm, crossEdges_comm C A]

  have strengthen (u v : V) (huv : G.Adj u v)
      (hbound : 8*(G.neighborSet v).ncard < 3*Fintype.card V) :
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      let E := fun X : Set V => (G.induce X).edgeSet.ncard
      let a := (G.neighborSet u).ncard
      (Fintype.card V^2/50+1)*(a-1) ≤ (a-1)*(E R+1) +
        (Fintype.card V/2-(R.ncard+2))*(E (G.neighborSet u ∪ R)-E R+(a-1)) := by
    dsimp only
    let A := (G.neighborSet u).toFinset
    let B := (G.neighborSet v).toFinset
    let R := Finset.univ \ (A ∪ B)
    let P : Finset V := {u,v}
    let Q := A.erase v
    let z := (G.induce (R : Set V)).edgeSet.ncard
    have hA : (A : Set V) = G.neighborSet u := by simp [A]
    have hB : (B : Set V) = G.neighborSet v := by simp [B]
    have hR : (R : Set V) = Set.univ \ (G.neighborSet u ∪ G.neighborSet v) := by
      simp [R, hA, hB]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      exact not_adj_of_cliqueFree_three hTF huv (by simpa [B] using hjB) (by simpa [A] using hjA)
    have hSR : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
    have hAR : Disjoint A R := hSR.mono_left (fun _ h => Finset.mem_union_left B h)
    have hfull : (A ∪ B) ∪ R = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hcard : #A+#B+#R = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hSR, hfull, Finset.card_univ]
    have ha : (G.neighborSet u).ncard = #A := Set.ncard_eq_toFinset_card' _
    have hb : (G.neighborSet v).ncard = #B := Set.ncard_eq_toFinset_card' _
    have hvA : v ∈ A := by simpa [A] using huv
    have huB : u ∈ B := by simpa [B] using huv.symm
    have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact not_adj_of_cliqueFree_three hTF (by simpa [A] using hx) hxy (by simpa [A] using hy)
    have hAi' : crossEdges A A = 0 := by
      rw [crossEdges_eq_sum_ite]
      exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hAi x hx y hy)
    have hPR : Disjoint P R := by
      apply hSR.mono_left
      intro j hj
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_union_right A huB
      · exact Finset.mem_union_left B hvA
    have hPQ : Disjoint (P ∪ R) Q := by
      apply Finset.disjoint_left.mpr
      intro j hj hjQ
      have hjA := Finset.mem_of_mem_erase hjQ
      rcases Finset.mem_union.mp hj with hj | hj
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.disjoint_left.mp hAB hjA huB
        · exact Finset.notMem_erase _ _ hjQ
      · exact Finset.disjoint_left.mp hAR hjA hj
    have hvR : ∀ j ∈ R, ¬ G.Adj u j ∧ ¬ G.Adj v j := by
      intro j hj
      have hmem : j ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v) :=
        hR ▸ (show j ∈ (R : Set V) from hj)
      exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
    have hzero : crossEdges P R = 0 := by
      rw [crossEdges_eq_sum_ite]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact if_neg (hvR l hl).1
      · exact if_neg (hvR l hl).2
    have htwo : crossEdges P P = 2 := by
      rw [crossEdges_eq_sum_ite]
      simp only [P, Finset.sum_pair huv.ne, G.loopless.irrefl, if_false, huv, huv.symm, if_true]
      decide
    have hPedge : (G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard = z+1 := by
      have h := crossEdges_self_eq_two_mul_induce (P ∪ R)
      rw [crossEdges_union_left hPR, crossEdges_union_right (A := P) hPR,
        crossEdges_union_right (A := R) hPR, crossEdges_comm R P, hzero, htwo,
        crossEdges_self_eq_two_mul_induce R] at h
      dsimp only [z]
      omega
    have hPcard : #(P ∪ R) = #R+2 := by
      rw [Finset.card_union_of_disjoint hPR]
      have h : #P = 2 := by simp [P, huv.ne]
      omega
    have hQcard : #Q = #A-1 := Finset.card_erase_of_mem hvA
    have hRA : crossEdges R Q = crossEdges R A := by
      have h := Finset.sum_erase_add A (fun j => #(R.filter (G.Adj j))) hvA
      have hfilter : R.filter (G.Adj v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => (hvR j hj).2
      rw [hfilter, Finset.card_empty, add_zero] at h
      rw [crossEdges_comm R Q, crossEdges_comm R A]
      exact h
    have hrootQ : crossEdges P Q = #Q := by
      have hu : Q.filter (G.Adj u) = Q := Finset.filter_eq_self.mpr (by
        intro j hj
        simpa [A] using Finset.mem_of_mem_erase hj)
      have hv : Q.filter (G.Adj v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => hAi v hvA j (Finset.mem_of_mem_erase hj)
      simp [crossEdges, P, Finset.sum_pair huv.ne, hu, hv]
    have hAedge : crossEdges R A = (G.induce (↑(A ∪ R) : Set V)).edgeSet.ncard - z := by
      have h := crossEdges_self_eq_two_mul_induce (A ∪ R)
      rw [crossEdges_union_left hAR, crossEdges_union_right (A := A) hAR,
        crossEdges_union_right (A := R) hAR, crossEdges_comm A R, hAi',
        crossEdges_self_eq_two_mul_induce R] at h
      dsimp only [z]
      omega
    have hAQ : (↑(A ∪ R) : Set V) = G.neighborSet u ∪
        (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)) := by simp [hA, hR]
    have hmass : Fintype.card V/2 ≤ #(P ∪ R)+#Q := by
      rw [hPcard,hQcard]
      rw [hb] at hbound
      omega
    have hx := h1 V G (P ∪ R) Q (Fintype.card V/2) (Fintype.card V^2/50+1)
      hPQ (fun x hx y hy => hAi x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) hmass
      (fun w hw hm => by exact_mod_cast F w hw hm)
    change _ ≤ #Q*(G.induce (↑(P ∪ R) : Set V)).edgeSet.ncard +
      (Fintype.card V/2-#(P ∪ R))*crossEdges (P ∪ R) Q at hx
    rw [crossEdges_union_left hPR, hrootQ, hRA, hAedge, hPedge, hPcard, hQcard, hAQ] at hx
    dsimp only [z] at hx
    rw [hR] at hx
    rw [ha]
    rw [← Set.ncard_coe_finset R, hR] at hx
    rw [Nat.add_comm (#A-1)] at hx
    exact hx
  have indep (w : V) : G.IsIndepSet (G.neighborSet w) := by
    intro x hx y hy _ hxy
    exact not_adj_of_cliqueFree_three hTF hx hxy hy
  have hu := strengthen u v huv (hind _ (indep v))
  have hv := strengthen v u huv.symm (hind _ (indep u))
  rw [Set.union_comm (G.neighborSet v) (G.neighborSet u)] at hv
  refine h2 V G u v a b c hTF hn hn31 hn33 heLo heHi hmom hmom' hind hC5 hpair hquad
    hcub hcompl hdeg hmin hheavy huv hmax hR hab hac hbc hT hDT hDS hC4 hlo hhi hRlo hrem
    hUbudget hVbudget hRoot ?_ F
  intro p hp
  rcases hp with rfl | rfl
  · exact hu
  · exact hv

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
