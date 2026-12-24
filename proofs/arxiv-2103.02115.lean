import OMAStatements.S_arxiv_2103_02115

-- Problem: arxiv-2103.02115
-- Statement: statements/arxiv-2103.02115.lean (declaration OMA.S_arxiv_2103_02115.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hn : (0:ℝ) < n := by
    have : (0:ℤ) < n := by nlinarith [sq_nonneg t]
    exact_mod_cast this
  have ht' : (t:ℝ)^2 + 1 ≤ 4 * (n:ℝ) := by
    have : t^2 + 1 ≤ 4 * (n:ℤ) := by omega
    exact_mod_cast this
  set s := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) with hs
  have hs1 : 1 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hss : s ^ 2 = 4 * (n:ℝ) - (t:ℝ)^2 := by
    rw [hs]; exact Real.sq_sqrt (by linarith)
  have hnu : ∀ σ : ℝ, σ ^ 2 = 1 → ‖OMA.S_arxiv_2103_02115.quadraticRoot t n σ‖ = Real.sqrt n := by
    intro σ hσ
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold OMA.S_arxiv_2103_02115.quadraticRoot
    congr 1
    simp only []
    have : (σ * s / 2) * (σ * s / 2) = s^2 / 4 := by
      have : (σ * s / 2) * (σ * s / 2) = σ^2 * s^2 / 4 := by ring
      rw [this, hσ]; ring
    rw [this, hss]; ring
  have hu := hnu 1 (by norm_num)
  have hv := hnu (-1) (by norm_num)
  have hd : ‖OMA.S_arxiv_2103_02115.quadraticRoot t n 1 - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1)‖ = s := by
    have : OMA.S_arxiv_2103_02115.quadraticRoot t n 1 - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1) = (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [OMA.S_arxiv_2103_02115.quadraticRoot, hs] <;> ring
    rw [this]; simp [abs_of_nonneg (by linarith : 0 ≤ s)]
  unfold OMA.S_arxiv_2103_02115.traceFactor
  simp only []
  rw [norm_div, hd]
  have hnum : ‖OMA.S_arxiv_2103_02115.quadraticRoot t n 1 ^ (k - 1) - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1) ^ (k - 1)‖ ≤ 2 * Real.sqrt n ^ (k-1) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, hu, hv]; linarith
  have hpow : Real.sqrt n ^ (k-1) < (4 * (n:ℝ)) ^ (((k:ℝ) - 1) / 2) := by
    have e : Real.sqrt n ^ (k-1) = (n:ℝ) ^ (((k:ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    apply Real.rpow_lt_rpow hn.le (by linarith)
    have : (1:ℝ) < k := by exact_mod_cast hk
    linarith
  have hpos : 0 < s := by linarith
  calc ‖_‖ / s ≤ ‖_‖ := by
        apply div_le_self (norm_nonneg _) hs1
    _ ≤ 2 * Real.sqrt n ^ (k-1) := hnum
    _ < _ := by linarith
