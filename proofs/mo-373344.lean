import OMAStatements.S_mo_373344

open OMA.S_mo_373344 Set

theorem OMA.solution : type_of% @OMA.S_mo_373344.main := by
  let H (p : ℝ) := p - Real.sin p
  let F (t : ℝ) (x : Phase) := (x.1 + t * (1 - Real.cos x.2), x.2)
  have hH (p : ℝ) : HasDerivAt H (1 - Real.cos p) p :=
    (hasDerivAt_id p).sub (Real.hasDerivAt_sin p)
  let p (n : ℕ) := (n : ℝ) * (2 * Real.pi)
  let x (n : ℕ) : Phase := (0, p n)
  have fixed (n : ℕ) (t : ℝ) : F t (x n) = x n := by simp [F, x, p, Real.cos_nat_mul_two_pi]
  have hm (n : ℕ) : x n ∈ ends F :=
    ⟨⟨x n, rfl, fixed n 1⟩, rfl⟩
  have ha (n : ℕ) : action H F (x n) = -p n := by
    unfold action
    simp only [fixed]
    have hsin : Real.sin (p n) = 0 := by
      simpa [p] using Real.sin_nat_mul_two_pi_sub 0 n
    change (∫ t in (0 : ℝ)..1, p n * deriv (fun _ : ℝ => (0 : ℝ)) t - H (p n)) = _
    simp [H, hsin]
  have grow (B : ℝ) : ∃ n, B < p n := by
    have hpi : 0 < 2 * Real.pi := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * Real.pi))
    exact ⟨n, (div_lt_iff₀ hpi).mp hn⟩
  have hnc : ¬ IsCompact (ends F) ∧ ¬ IsCompact (action H F '' ends F) := by
    constructor
    · intro hc
      obtain ⟨B, hB⟩ := (hc.image continuous_snd).bddAbove
      obtain ⟨n, hn⟩ := grow B
      exact hn.not_ge (hB ⟨x n, hm n, rfl⟩)
    · intro hc
      obtain ⟨B, hB⟩ := hc.bddBelow
      obtain ⟨n, hn⟩ := grow (-B)
      exact (neg_lt.mp hn).not_ge (hB ⟨x n, hm n, ha n⟩)
  refine ⟨H, F, ?_, ?_, ?_, ?_, ?_, hnc.1, hnc.2⟩
  · dsimp [H]
    fun_prop
  · dsimp [F]
    fun_prop
  · intro x
    simp [F]
  · intro s t x
    simp [F, add_mul, add_left_comm, add_comm]
  · intro t x
    change HasDerivAt (fun s => (x.1 + s * (1 - Real.cos x.2), x.2))
      (deriv H x.2, 0) t
    rw [(hH _).deriv]
    simpa using (((hasDerivAt_id t).mul_const (1 - Real.cos x.2)).const_add x.1).prodMk
      (hasDerivAt_const t x.2)
