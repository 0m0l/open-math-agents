import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1

-- Credit: @tobias-chapters

private lemma key (k q a v : ℕ) (hq : 1 ≤ q)
    (h1 : q ≤ (k + 1) * ((a * v) % q)) (h2 : (k + 1) * ((a * v) % q) ≤ k * q) :
    dist ((((a : ℝ) / (q : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hx : ((a : ℝ) / (q : ℝ)) * (v : ℝ) = ((a * v : ℕ) : ℝ) / (q : ℝ) := by
    push_cast; ring
  have hfr : Int.fract (((a * v : ℕ) : ℝ) / (q : ℝ)) = (((a * v) % q : ℕ) : ℝ) / (q : ℝ) :=
    Int.fract_div_natCast_eq_div_natCast_mod
  have e1 : ((q : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((a * v) % q : ℕ) : ℝ) := by exact_mod_cast h1
  have e2 : ((k + 1 : ℕ) : ℝ) * (((a * v) % q : ℕ) : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast h2
  rw [dist_zero_right, hx, UnitAddCircle.norm_eq, abs_sub_round_eq_min, hfr, ge_iff_le, le_min_iff]
  constructor
  · rw [div_le_div_iff₀ hk0 hq0]; linarith
  · rw [div_le_iff₀ hk0, sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
      div_le_iff₀ hq0]
    push_cast at e2 ⊢
    nlinarith

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1.H1 := by
  intro h k hk w h1 h2 h3 h4 h5 h6
  obtain ⟨q, a, hq, -, H⟩ := h k hk w h1 h2 h3 h4 h5 h6
  exact ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => key k q a (w i) hq (H i).1 (H i).2⟩
