import OMAStatements.S_arxiv_2609_15157

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum v
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2 with hμ
  have hv : v = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := by
    have hexp : ∀ p : ℕ, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 =
        (p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2 := by
      intro p; ring
    rw [Finset.sum_congr rfl (fun p _ => hexp p), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hμ]
    simp only [v, ← hμ]
    ring
  rw [hv]
  refine ⟨Finset.sum_nonneg (fun p _ => by positivity), ⟨fun h0 => ?_, ?_⟩⟩
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by positivity)).1 h0
    have heq : ∀ p ∈ P, (p : ℝ) = μ := by
      intro p hp
      have h1 := hz p hp
      have h2 := (hP p hp).2.2
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        linarith
    have hne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hsum
    obtain ⟨p0, hp0⟩ := hne
    refine ⟨p0, Finset.eq_singleton_iff_unique_mem.2 ⟨hp0, fun x hx => ?_⟩⟩
    have := (heq x hx).trans (heq p0 hp0).symm
    exact_mod_cast this
  · rintro ⟨p0, rfl⟩
    simp only [Finset.sum_singleton] at hsum ⊢
    rw [hμ, Finset.sum_singleton, hsum]
    ring
