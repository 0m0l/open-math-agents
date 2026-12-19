import OMAReductions.R_oeis_a330488_R1

-- Credit: @asher-lanzone

theorem OMA.solution : OMA.R_oeis_a330488_R1.H1 := by
  intro p hp
  by_cases small : p < 46
  · have witnesses : ∀ r : Fin 46, r.val.Prime → ∃ q : Fin 5,
        0 < q.val ∧ ¬ r.val ∣ q.val ∧ ¬ r.val ∣ 18 * q.val - 1 ∧
        ¬ r.val ∣ 18 * q.val + 1 ∧ ¬ r.val ∣ 37 * q.val + 8 := by decide
    obtain ⟨q, hq⟩ := witnesses ⟨p, small⟩ hp
    exact ⟨q.val, hq⟩
  · refine ⟨1, by decide, ?_, ?_, ?_, ?_⟩
    all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
