import OMAReductions.R_arxiv_2501_07319_R1_H2_R1

-- Credit: @ilpoli, using the support-size observation in @MBimrose's reduction.
open OMA.S_arxiv_2501_07319

private theorem shiftIdeal_eq_bot_of_lt {n i : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (hi : n < i) : shiftIdeal J i = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro f ⟨a, ⟨z, hz, _, hnonboundary⟩, _⟩
  exfalso
  apply hnonboundary
  have hz0 (S : Support n) : z S = 0 := by
    by_contra h
    have hcard := (hz S h).1
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro S h
    exact (h rfl).elim
  · intro S
    simp [boundary, hz0 S]

theorem OMA.solution : OMA.R_arxiv_2501_07319_R1_H2_R1.H1 := by
  intro n K _ G i k _ hi _ _
  rw [shiftIdeal_eq_bot_of_lt _ hi, shiftIdeal_eq_bot_of_lt _ hi]
