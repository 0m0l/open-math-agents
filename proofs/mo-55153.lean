import OMAStatements.S_mo_55153

theorem OMA.solution : type_of% @OMA.S_mo_55153.main := by
  rintro ⟨ε, hε, π, hπ_cont, hπ_id⟩
  set y : ℂ := ((2 / ε : ℝ) : ℂ)
  -- Define the continuous path γ : [0, ε/2] → tubularNeighborhood ε, t ↦ (t, 2/ε)
  have hmem : ∀ t : Set.Icc (0 : ℝ) (ε / 2),
      (((t : ℝ) : ℂ), y) ∈ OMA.S_mo_55153.tubularNeighborhood ε := by
    intro t
    refine Set.mem_iUnion₂.mpr ⟨((0 : ℂ), y), ?_, ?_⟩
    · simp [OMA.S_mo_55153.V]
    · rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ ε / 2 := t.2.2
      rw [abs_of_nonneg ht0]
      exact max_lt (by linarith) hε
  let γ : Set.Icc (0 : ℝ) (ε / 2) → OMA.S_mo_55153.tubularNeighborhood ε :=
    fun t => ⟨(((t : ℝ) : ℂ), y), hmem t⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).prodMk continuous_const
  -- Compose with π and project to the first coordinate, then take its norm
  let f : Set.Icc (0 : ℝ) (ε / 2) → ℂ := fun t => (π (γ t) : ℂ × ℂ).1
  have hf_cont : Continuous f :=
    continuous_fst.comp (continuous_subtype_val.comp (hπ_cont.comp hγ_cont))
  -- On V, the first coordinate is either 0 or ≠ 0; in fact, {p ∈ V | p.1 = 0} is clopen in V
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (ε / 2) := ⟨le_refl 0, by linarith⟩
  have h1_mem : (ε / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (ε / 2) := ⟨by linarith, le_refl _⟩
  have hf0 : f ⟨0, h0_mem⟩ = 0 := by
    have hx0 : ((0 : ℂ), y) ∈ OMA.S_mo_55153.V := by simp [OMA.S_mo_55153.V]
    have h := hπ_id ⟨((0 : ℂ), y), hx0⟩ (hmem ⟨0, h0_mem⟩)
    simp only [f, γ, Complex.ofReal_zero]
    rw [h]
  have hf1 : f ⟨ε / 2, h1_mem⟩ = ((ε / 2 : ℝ) : ℂ) := by
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hx1 : (((ε / 2 : ℝ) : ℂ), y) ∈ OMA.S_mo_55153.V := by
      simp only [OMA.S_mo_55153.V, Set.mem_setOf_eq, y]
      push_cast
      field_simp [hε0]
      ring
    have h := hπ_id ⟨(((ε / 2 : ℝ) : ℂ), y), hx1⟩ (hmem ⟨ε / 2, h1_mem⟩)
    simp only [f, γ]
    rw [h]
  -- Consider the continuous map g : [0, ε/2] → Bool-like separation, or directly IsPreconnected
  -- Actually, in V, p.1 = 0 or p.1 * p.2 = 1. Both sets are closed in V and disjoint!
  haveI : ConnectedSpace (Set.Icc (0 : ℝ) (ε / 2)) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by linarith))
  have hpre : IsPreconnected (Set.range (fun t => π (γ t))) :=
    isPreconnected_range (hπ_cont.comp hγ_cont)
  let U₁ : Set OMA.S_mo_55153.V := {p | (p : ℂ × ℂ).1 = 0}
  let U₂ : Set OMA.S_mo_55153.V := {p | (p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 = 1}
  have hU₁_closed : IsClosed U₁ :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hU₂_closed : IsClosed U₂ :=
    isClosed_eq ((continuous_fst.comp continuous_subtype_val).mul
      (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hU₁_compl : U₁ = U₂ᶜ := by
    ext p
    simp only [U₁, U₂, Set.mem_compl_iff, Set.mem_setOf_eq]
    constructor
    · intro h1 h2
      rw [h1, zero_mul] at h2
      exact zero_ne_one h2
    · intro h2
      have hp : (p : ℂ × ℂ).1 * ((p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 - 1) = 0 := p.2
      rcases mul_eq_zero.mp hp with h1 | h1
      · exact h1
      · exact absurd (sub_eq_zero.mp h1) h2
  have hU₂_compl : U₂ = U₁ᶜ := by
    rw [hU₁_compl, compl_compl]
  have hU₁_open : IsOpen U₁ := by rw [hU₁_compl]; exact hU₂_closed.isOpen_compl
  have hU₂_open : IsOpen U₂ := by rw [hU₂_compl]; exact hU₁_closed.isOpen_compl
  have hcover : Set.range (fun t => π (γ t)) ⊆ U₁ ∪ U₂ := by
    rintro p _
    have hp : (p : ℂ × ℂ).1 * ((p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 - 1) = 0 := p.2
    rcases mul_eq_zero.mp hp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h2)
  have hne1 : (Set.range (fun t => π (γ t)) ∩ U₁).Nonempty := by
    refine ⟨π (γ ⟨0, h0_mem⟩), Set.mem_range_self _, ?_⟩
    exact hf0
  have hne2 : (Set.range (fun t => π (γ t)) ∩ U₂).Nonempty := by
    refine ⟨π (γ ⟨ε / 2, h1_mem⟩), Set.mem_range_self _, ?_⟩
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hx1 : (((ε / 2 : ℝ) : ℂ), y) ∈ OMA.S_mo_55153.V := by
      simp only [OMA.S_mo_55153.V, Set.mem_setOf_eq, y]
      push_cast
      field_simp [hε0]
      ring
    have h := hπ_id ⟨(((ε / 2 : ℝ) : ℂ), y), hx1⟩ (hmem ⟨ε / 2, h1_mem⟩)
    simp only [U₂, Set.mem_setOf_eq, γ]
    rw [h]
    simp only [y]
    push_cast
    field_simp [hε0]
  rcases hpre U₁ U₂ hU₁_open hU₂_open hcover hne1 hne2 with ⟨p, _, hp1, hp2⟩
  have h1 : (p : ℂ × ℂ).1 = 0 := hp1
  have h2 : (p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 = 1 := hp2
  rw [h1, zero_mul] at h2
  exact zero_ne_one h2
