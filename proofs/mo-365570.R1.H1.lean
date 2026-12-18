import OMAReductions.R_mo_365570_R1

-- Credit: @vavo
open OMA.S_mo_365570

theorem OMA.solution : OMA.R_mo_365570_R1.H1 := by
  intro l i j hij
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hij.eq_or_lt with he | lt
    · subst j
      refine ⟨1, ?_, by simp⟩
      intro k
      simp only [Equiv.Perm.one_apply]
      split_ifs <;> omega
    let p : Fin l := ⟨j.val - 1, by omega⟩
    have hp : p.val = j.val - 1 := rfl
    have pj : p < j := by omega
    obtain ⟨σ,hs,sg⟩ := ih p pj (by omega)
    refine ⟨σ * Equiv.swap p j, ?_, ?_⟩
    · intro k
      rw [Equiv.Perm.mul_apply]
      by_cases h : k = j
      · subst k
        rw [Equiv.swap_apply_right, hs]
        split_ifs <;> omega
      by_cases e : k = p
      · subst k
        rw [Equiv.swap_apply_left, hs]
        split_ifs <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne e h, hs]
      split_ifs <;> omega
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap pj.ne,
        show j.val - i.val = p.val - i.val + 1 by omega, pow_succ]
      simp [sg]
