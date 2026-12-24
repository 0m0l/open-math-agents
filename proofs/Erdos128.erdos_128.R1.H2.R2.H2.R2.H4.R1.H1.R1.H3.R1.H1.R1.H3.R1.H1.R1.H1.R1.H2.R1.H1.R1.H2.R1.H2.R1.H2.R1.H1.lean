import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Apply edge additivity to the two anchor complements and their overlap. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ B U W A D E F htf hB hU hW hBU hBW hUW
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
  have zero (X : Set V) (h : G.IsIndepSet X) : E X = 0 := by
    have hcount := twice X
    have hz : F X X = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun y hy ha => h (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) ha.ne ha
    omega
  have full : E Set.univ = G.edgeSet.ncard := by
    have h := twice Set.univ
    simp only [F, Set.toFinset_univ, ← ncard_neighborSet_eq_card_filter,
      ← two_mul_edgeSet_ncard G] at h
    omega
  have hAD : Disjoint (A∪B) D := disjoint_compl_right
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hx hb => by
    rcases hx with hu | hw
    · exact Set.disjoint_left.mp hBU hb hu
    · exact Set.disjoint_left.mp hBW hb hw
  have hUD : Disjoint U D := hAD.mono_left fun _ h => Or.inl (Or.inl h)
  have hWD : Disjoint W D := hAD.mono_left fun _ h => Or.inl (Or.inr h)
  have hpartition : (A∪B)∪D = Set.univ := Set.union_compl_self _
  have hSv : (B∪U)ᶜ = W∪D := by
    ext x
    have hbu : ¬(x ∈ B ∧ x ∈ U) := fun h => Set.disjoint_left.mp hBU h.1 h.2
    have hbw : ¬(x ∈ B ∧ x ∈ W) := fun h => Set.disjoint_left.mp hBW h.1 h.2
    have huw : ¬(x ∈ U ∧ x ∈ W) := fun h => Set.disjoint_left.mp hUW h.1 h.2
    simp only [A, D, Set.mem_compl_iff, Set.mem_union]
    tauto
  have hSz : (B∪W)ᶜ = U∪D := by
    ext x
    have hbu : ¬(x ∈ B ∧ x ∈ U) := fun h => Set.disjoint_left.mp hBU h.1 h.2
    have hbw : ¬(x ∈ B ∧ x ∈ W) := fun h => Set.disjoint_left.mp hBW h.1 h.2
    have huw : ¬(x ∈ U ∧ x ∈ W) := fun h => Set.disjoint_left.mp hUW h.1 h.2
    simp only [A, D, Set.mem_compl_iff, Set.mem_union]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · rw [hSv, hSz, edges W D hWD, edges U D hUD, zero U hU, zero W hW]
    have h := edges (A∪B) D hAD
    rw [hpartition, full, edges A B hAB, zero B hB, addL A B D hAB,
      show F A D = F U D + F W D from addL U W D hUW, flip B D] at h
    omega
  · change F (U∪W) B = _
    rw [addL U W B hUW, flip U B, flip W B]
  · have hD : (G.induce D).CliqueFree 3 :=
      htf.comap ⟨SimpleGraph.Copy.induce G D⟩
    have hb := hD.card_edgeFinset_le (r := 2)
    have he : #(G.induce D).edgeFinset = E D :=
      (Set.ncard_eq_toFinset_card' _).symm
    rw [he, Set.fintypeCard_eq_ncard D] at hb
    have hmod := Nat.mod_lt D.ncard (by decide : 0 < 2)
    have hchoose : (D.ncard % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt hmod
    norm_num [hchoose] at hb
    have hbound := Nat.sub_le (D.ncard ^ 2) ((D.ncard % 2) ^ 2)
    omega
