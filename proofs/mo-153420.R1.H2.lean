import OMAReductions.R_mo_153420_R1

open Set OMA.S_mo_153420

private theorem ode_unique (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (u w : ℝ → V)
    (hu : ∀ x, HasDerivAt u (A x (u x)) x)
    (hw : ∀ x, HasDerivAt w (A x (w x)) x)
    (h0 : u 0 = w 0) : u = w := by
  funext t
  let a : ℝ := -|t| - 1
  let b : ℝ := |t| + 1
  have ht : t ∈ Ioo a b := by
    dsimp [a, b]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have hz : (0 : ℝ) ∈ Ioo a b := by
    dsimp [a, b]
    constructor <;> linarith [abs_nonneg t]
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hA.continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hK (x : ℝ) (hx : x ∈ Ioo a b) : LipschitzOnWith K (A x) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    exact (hC x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).trans (le_max_left _ _)
  exact ODE_solution_unique_of_mem_Ioo hK hz
    (fun x _ => ⟨hu x, mem_univ _⟩)
    (fun x _ => ⟨hw x, mem_univ _⟩) h0 ht

theorem OMA.solution : OMA.R_mo_153420_R1.H2 := by
  exact ode_unique
