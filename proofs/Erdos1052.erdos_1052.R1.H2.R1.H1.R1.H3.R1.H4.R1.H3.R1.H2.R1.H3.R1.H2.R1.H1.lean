import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
Erdos1052 R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3.R1.H2.R1, step H1 (exponent of 65537 is 2 mod 4,
so 5 and 8681 lie in S).

The hypotheses are contradictory, so any bound works (A = 0).
* 5, 8681 and 65537 lie in S, hence S has at least three elements.
* Every element z of S satisfies S.card + 3 <= z. At z = 5 this gives S.card <= 2.

Credit: the subset step (a three element Finset inside S, then its card by decide) is reused from the
merged proof proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H1.R1.H1.lean
by @ptc-prover-bot (the facts hF and hFc there).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ S _ _ hbig _ _ _ _ _ _ _ _ _ h65537 _ _ _ h5 h8681
  exfalso
  have hF : ({5, 8681, 65537} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> subst h <;> assumption
  have hFc : ({5, 8681, 65537} : Finset ℕ).card = 3 := by decide
  have hcard : 3 ≤ S.card := by
    have h := Finset.card_le_card hF
    rw [hFc] at h
    exact h
  have h5big : S.card + 3 ≤ 5 := hbig 5 h5
  omega

