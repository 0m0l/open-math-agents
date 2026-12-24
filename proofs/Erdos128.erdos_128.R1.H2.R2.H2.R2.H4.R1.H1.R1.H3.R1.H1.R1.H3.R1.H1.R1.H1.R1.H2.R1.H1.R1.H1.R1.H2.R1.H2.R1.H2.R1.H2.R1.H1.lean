import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Count the anchor and complement edges using the same ordered block counts. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ B P Q W S E F htf hB hP hQ hBP hBQ hPQ
  classical
  have flip (X Y : Set V) : F X Y = F Y X := by
    simp only [F, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [G.adj_comm]
  have addL (X Y Z : Set V) (h : Disjoint X Y) :
      F (X ∪ Y) Z = F X Z + F Y Z := by
    have hf : Disjoint X.toFinset Y.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using h
    dsimp only [F]
    have hu : (X∪Y).toFinset = X.toFinset ∪ Y.toFinset := by
      ext x
      simp only [Set.mem_toFinset, Finset.mem_union, Set.mem_union]
    -- The union finset has the same elements for either subtype enumeration.
    convert (congrArg (fun I : Finset V => ∑ x ∈ I, #(Z.toFinset.filter (G.Adj x)))
      hu).trans (Finset.sum_union hf) using 2
    ext x
    simp only [Set.mem_toFinset]
  have twice (X : Set V) : 2 * E X = F X X := by
    have h := two_mul_induce_edgeSet_ncard G X.toFinset
    rw [show (X.toFinset : Set V) = X from Set.coe_toFinset X] at h
    exact h
  have edges (X Y : Set V) (h : Disjoint X Y) :
      E (X ∪ Y) = E X + E Y + F X Y := by
    have hcount := twice (X ∪ Y)
    rw [addL _ _ _ h, flip X (X ∪ Y), flip Y (X ∪ Y),
      addL _ _ _ h, addL _ _ _ h, ← twice X, ← twice Y, flip Y X] at hcount
    omega
  have zero (X : Set V) (h : G.IsIndepSet X) : F X X = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy ha => h (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) ha.ne ha
  have edgeZero (X : Set V) (h : G.IsIndepSet X) : E X = 0 := by
    have hc := twice X
    rw [zero X h] at hc
    omega
  have hQW : Disjoint Q W :=
    Set.disjoint_left.mpr fun _ hx hy => hy (Or.inl (Or.inr hx))
  have hS : S = Q∪W := by
    ext x
    have hqb : x ∈ Q → x ∉ B := fun hq hb => Set.disjoint_left.mp hBQ hb hq
    have hqp : x ∈ Q → x ∉ P := fun hq hp => Set.disjoint_left.mp hPQ hp hq
    simp only [S, W, Set.mem_compl_iff, Set.mem_union]
    tauto
  refine ⟨flip, zero B hB, zero P hP, zero Q hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [edges P Q hPQ, edgeZero P hP, edgeZero Q hQ, zero_add, zero_add]
  · rw [addL P Q B hPQ, flip P B, flip Q B]
  · rw [hS, Set.ncard_union_eq hQW]
  · have h := Set.ncard_add_ncard_compl (P∪B)
    rw [Set.ncard_union_eq hBP.symm, Nat.card_eq_fintype_card, add_comm P.ncard B.ncard] at h
    exact h
  · rw [hS, edges Q W hQW, edgeZero Q hQ, zero_add, add_comm]
  · have hD : (G.induce W).CliqueFree 3 :=
      htf.comap ⟨SimpleGraph.Copy.induce G W⟩
    have hb := hD.card_edgeFinset_le (r := 2)
    have he : #(G.induce W).edgeFinset = E W :=
      (Set.ncard_eq_toFinset_card' _).symm
    rw [he, Set.fintypeCard_eq_ncard W] at hb
    have hmod := Nat.mod_lt W.ncard (by decide : 0 < 2)
    have hchoose : (W.ncard % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt hmod
    norm_num [hchoose] at hb
    have hbound := Nat.sub_le (W.ncard ^ 2) ((W.ncard % 2) ^ 2)
    omega
