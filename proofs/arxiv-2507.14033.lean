import OMAStatements.S_arxiv_2507_14033

-- Problem: Shape and class of Bruhat Intervals
-- Upstream: formal-conjectures statements/arxiv-2507.14033.lean:0 (declaration OMA.S_arxiv_2507_14033.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  constructor
  · intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : IsMin x
      · have h1 : IsMin (grade ℕ x) := hx.grade ℕ
        have h2 : IsMin (grade ℕ (e x)) := ((e.isMin_apply).mpr hx).grade ℕ
        rw [isMin_iff_eq_bot] at h1 h2
        rw [h1, h2]
      · rw [not_isMin_iff] at hx
        obtain ⟨y, hy⟩ := hx
        obtain ⟨z, -, hz⟩ := exists_le_covBy_of_lt hy
        have h1 := hz.grade ℕ
        have h2 := ((apply_covBy_apply_iff e).mpr hz).grade ℕ
        rw [Nat.covBy_iff_add_one_eq] at h1 h2
        rw [← h1, ← h2, ih z hz.lt]
  · apply Nat.card_congr
    refine e.toEquiv.subtypeEquiv ?_
    intro x
    have : (e.toEquiv x) = e x := rfl
    rw [this, ← e.map_top, apply_covBy_apply_iff]
