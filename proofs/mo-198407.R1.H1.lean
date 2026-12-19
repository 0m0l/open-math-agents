import OMAReductions.R_mo_198407_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.P_mo_198407_R1_H1
open OMA.S_mo_198407
lemma rank_equiv_case : ∀ (n : ℕ) (M Q : Mat n), binary M → (balanced M Q ↔
      binary Q ∧ (∀ i j, Q i j ≤ M i j) ∧
      Nonempty (LinearMap.range Q.mulVecLin ≃ₗ[ℝ] LinearMap.range (M-Q).mulVecLin)) := by
  intro n M Q hM
  constructor
  · rintro ⟨hQ, hD, hr⟩
    refine ⟨hQ, ?_, ?_⟩
    · intro i j
      rcases hD i j with h | h <;> change M i j - Q i j = _ at h <;> linarith
    · exact (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq).2 hr
  · rintro ⟨hQ, hle, he⟩
    refine ⟨hQ, ?_, ?_⟩
    · intro i j
      rcases hM i j with hm | hm <;> rcases hQ i j with hq | hq <;>
        change M i j - Q i j = 0 ∨ M i j - Q i j = 1 <;>
        have := hle i j <;> simp only [hm, hq] at this ⊢ <;> norm_num at *
    · exact (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq).1 he
end OMA.P_mo_198407_R1_H1

theorem OMA.solution : OMA.R_mo_198407_R1.H1 :=
  OMA.P_mo_198407_R1_H1.rank_equiv_case
