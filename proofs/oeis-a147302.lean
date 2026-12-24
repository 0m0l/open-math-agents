import OMAStatements.S_oeis_a147302

open OMA.S_oeis_a147302

private theorem bestScore (c : ℕ) (hc : 2 ≤ c) :
    (∃ a ∈ splits c, merit c (radAt c a) = sequenceScore c) ∧
    ∀ x ∈ splits c, merit c (radAt c x) ≤ sequenceScore c := by
  have o : 1 ∈ splits c := ⟨by decide, by omega, Nat.coprime_one_left _⟩
  have e := (Set.nonempty_of_mem o).image (radAt c)
  obtain ⟨a, b, q⟩ := Nat.sInf_mem e
  have h : 1 < radAt c a := by
    apply Nat.one_lt_radical_iff.mpr
    obtain ⟨x, y, _⟩ := b
    have d : 0 < c - a := by omega
    have g : 0 < a * (c - a) := Nat.mul_pos x d
    nlinarith
  have s : merit c (radAt c a) = sequenceScore c := congrArg (merit c) q
  refine ⟨⟨a, b, s⟩, ?_⟩
  intro x hx
  rw [← s]
  have r : radAt c a ≤ radAt c x := q ▸ Nat.sInf_le (Set.mem_image_of_mem _ hx)
  have p : (1 : ℝ) < radAt c a := by exact_mod_cast h
  exact div_le_div_of_nonneg_left
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
    (Real.log_pos p)
    (Real.log_le_log (by linarith) (by exact_mod_cast r))

theorem OMA.solution : type_of% @OMA.S_oeis_a147302.main := by
  intro c hc
  obtain ⟨⟨a, w, e⟩, m⟩ := bestScore c hc
  constructor
  · intro h
    refine ⟨a, w, ?_, ?_⟩
    · simpa only [e] using m
    · intro t u l x y
      rw [e]
      exact ((bestScore t u).2 x y).trans_lt (h t u l)
  · rintro ⟨b, q, _, h⟩ t u l
    obtain ⟨x, y, e⟩ := (bestScore t u).1
    rw [← e]
    exact (h t u l x y).trans_le (m b q)

