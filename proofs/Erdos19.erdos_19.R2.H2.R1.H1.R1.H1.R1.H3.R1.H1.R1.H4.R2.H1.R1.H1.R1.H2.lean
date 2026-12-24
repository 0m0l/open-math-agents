import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1

/-!
# The low support interval for the 13-point Erdős–Faber–Lovász reduction

Proof by @sturdy4days for Erdős Problem 19. The case is from @wqty123
in PR #284168. This proves H2 directly, including all four subintervals
of the split in PR #284054. The initial family covers twelve points. Removing
one member can lose at most five of them. This rules out the full H2 interval
before any computation with the remainder of the classification key.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H2
  intro key q M V D
  refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
  rintro G hV hD ⟨x, hx, -, -, hlt⟩
  have hx5 : x.card ≤ 5 := (hV.1 x hx.1).2
  have h12 : (G.biUnion id).card = 12 := hD.2.2
  have hsub : G.biUnion id ⊆ (G.erase x).biUnion id ∪ x := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
    apply Finset.mem_union.mpr
    by_cases h : a = x
    · subst a
      exact Or.inr hva
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hva⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hprefix : 112 ≤ ((G.erase x).biUnion id).card * 16 + (G.erase x).card := by
    omega
  have hkey : 112 * 2 ^ 64 ≤ key (G.erase x) :=
    (Nat.mul_le_mul_right _ hprefix).trans (Nat.le_add_right _ _)
  exact (not_lt_of_ge (le_trans (by decide : 1863122820415436277688 ≤ 112 * 2 ^ 64)
    hkey) hlt).elim
