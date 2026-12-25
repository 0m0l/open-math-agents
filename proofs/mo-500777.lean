import OMAStatements.S_mo_500777

theorem OMA.solution : type_of% @OMA.S_mo_500777.main := by
  let u : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
  refine ⟨⊤, Subgroup.zpowers u, ?_, ?_, ?_⟩
  · intro h
    have hmem : (-1 : ℝˣ) ∈ Subgroup.zpowers u := by
      rw [← h]
      trivial
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, hn⟩
    have hval : ((u ^ n : ℝˣ) : ℝ) = ((-1 : ℝˣ) : ℝ) := congrArg Units.val hn
    have h2 : (2 : ℝ) ^ n = -1 := by
      simpa [u] using hval
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
    linarith
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h2 := hx u trivial
      have : (2 : ℝ) * x = x := by simpa [u] using h2
      linarith
    · rintro rfl a _
      simp
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h2 := hx u (Subgroup.mem_zpowers u)
      have : (2 : ℝ) * x = x := by simpa [u] using h2
      linarith
    · rintro rfl a _
      simp
