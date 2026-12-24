import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Flip the components that have no neighbor in the second part, then
exchange the outside independent set for its neighbors in the new first part.
-/

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  classical
  intro V _ G I K S
  dsimp only
  intro hI hK hd hopt hST hS
  let U : Set V := {a | ∃ p q : (I ∪ K : Set V), p.val = a ∧ q.val ∈ K ∧
    (∃ s ∈ S, G.Adj s q.val) ∧ (G.induce (I ∪ K)).Reachable p q}
  have closed {x y : V} (hx : x ∈ U) (hy : y ∈ I ∪ K) (hxy : G.Adj x y) :
      y ∈ U := by
    obtain ⟨p, q, hp, hq, hSQ, hr⟩ := hx
    have hstep : (G.induce (I ∪ K)).Adj ⟨y, hy⟩ p := by
      change G.Adj y p.val
      rw [hp]
      exact hxy.symm
    exact ⟨⟨y, hy⟩, q, rfl, hq, hSQ, hstep.reachable.trans hr⟩
  let A := (I ∩ U) ∪ (K \ U)
  let B := (K ∩ U) ∪ (I \ U)
  have flip {P Q : Set V} (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q)
      (hPQ : P ⊆ I ∪ K) (hQP : Q ⊆ I ∪ K) :
      G.IsIndepSet ((P ∩ U) ∪ (Q \ U)) := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hP hx.1 hy.1 hne hxy
    · exact hy.2 (closed hx.2 (hQP hy.1) hxy)
    · exact hx.2 (closed hy.2 (hQP hx.1) hxy.symm)
    · exact hQ hx.1 hy.1 hne hxy
  have hA : G.IsIndepSet A := flip hI hK Set.subset_union_left Set.subset_union_right
  have hB : G.IsIndepSet B := flip hK hI Set.subset_union_right Set.subset_union_left
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp hd hx.1 hy.1
    · exact hy.2 hx.2
    · exact hx.2 hy.2
    · exact Set.disjoint_left.mp hd hy.1 hx.1
  have hcover : A ∪ B = I ∪ K := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases hx : x ∈ U <;> simp [hx, or_comm]
  have hcard : A.ncard + B.ncard = I.ncard + K.ncard := by
    rw [← Set.ncard_union_eq hAB, hcover, Set.ncard_union_eq hd]
  let N := {y ∈ A | ∃ s ∈ S, G.Adj s y}
  have hN : N = {y ∈ I | (∃ x ∈ S, G.Adj x y) ∧ y ∈ U} := by
    ext y
    constructor
    · rintro ⟨hy, hSy⟩
      rcases hy with hy | hy
      · exact ⟨hy.1, hSy, hy.2⟩
      · let z : (I ∪ K : Set V) := ⟨y, Or.inr hy.1⟩
        exact (hy.2 ⟨z, z, rfl, hy.1, hSy, SimpleGraph.Reachable.refl z⟩).elim
    · rintro ⟨hy, hSy, hU⟩
      exact ⟨Or.inl ⟨hy, hU⟩, hSy⟩
  have houtside : Disjoint S (A ∪ B) := by
    rw [hcover]
    exact Set.disjoint_left.mpr fun _ hx hy => hST hx hy
  have hSA : Disjoint S A := houtside.mono_right Set.subset_union_left
  have hSB : Disjoint S B := houtside.mono_right Set.subset_union_right
  have hNA : N ⊆ A := fun _ hy => hy.1
  let L := (A \ N) ∪ S
  have hL : G.IsIndepSet L := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA hx.1 hy.1 hne hxy
    · exact hx.2 ⟨hx.1, y, hy, hxy.symm⟩
    · exact hy.2 ⟨hy.1, x, hx, hxy⟩
    · exact hS hx hy hne hxy
  have hLB : Disjoint L B :=
    Set.disjoint_union_left.mpr ⟨hAB.mono_left Set.sdiff_subset, hSB⟩
  have hnone : Disjoint (A \ N) S := hSA.symm.mono_left Set.sdiff_subset
  have hbound := hopt L B hL hB hLB
  change ((A \ N) ∪ S).ncard + B.ncard ≤ I.ncard + K.ncard at hbound
  rw [Set.ncard_union_eq hnone, ← hcard] at hbound
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hNA
  change S.ncard ≤ ({y ∈ I | (∃ x ∈ S, G.Adj x y) ∧ y ∈ U} : Set V).ncard
  rw [← hN]
  omega
