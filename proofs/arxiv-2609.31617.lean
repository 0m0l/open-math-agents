import OMAStatements.S_arxiv_2609_31617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hIopen hIconn hH hH' hlam hσ hτ hστ hφ hode hφσ hφ'σ hφτ hφpos s0 hs0
  have hIcc_sub : Set.Icc σ τ ⊆ I := hIconn.out hσ hτ
  have hH_cont : ContinuousOn H I := hH.continuousOn
  let W : ℝ → ℝ := fun s => deriv φ s ^ 2 - φ s * deriv (deriv φ) s
  let A : ℝ → ℝ := fun s => ∫ t in σ..s, H t
  let g : ℝ → ℝ := fun s => Real.exp (-A s) * W s
  have hA_deriv : ∀ s ∈ Set.Icc σ τ, HasDerivAt A (H s) s := by
    intro s hs
    have hsub : Set.uIcc σ s ⊆ I := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Subset.trans (Set.Icc_subset_Icc_right hs.2) hIcc_sub
    have hint : IntervalIntegrable H MeasureTheory.volume σ s :=
      (hH_cont.mono hsub).intervalIntegrable
    have hmeas := hH_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) hIopen s (hIcc_sub hs)
    have hcontAt : ContinuousAt H s := hH_cont.continuousAt (hIopen.mem_nhds (hIcc_sub hs))
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hW_deriv : ∀ s ∈ I, HasDerivAt W (H s * W s - deriv H s * φ s * deriv φ s) s := by
    intro s hs
    have hs_nhds : I ∈ nhds s := hIopen.mem_nhds hs
    have hdH : HasDerivAt H (deriv H s) s :=
      (hH.differentiableOn (by norm_num) |>.differentiableAt hs_nhds).hasDerivAt
    have hdφ : HasDerivAt φ (deriv φ s) s :=
      (hφ.differentiableOn (by norm_num) |>.differentiableAt hs_nhds).hasDerivAt
    have hdφ' : HasDerivAt (deriv φ) (deriv (deriv φ) s) s := by
      have h1 : ContDiffOn ℝ 1 (deriv φ) I :=
        hφ.deriv_of_isOpen hIopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact (h1.differentiableOn (by norm_num) |>.differentiableAt hs_nhds).hasDerivAt
    have hdφ'' : HasDerivAt (deriv (deriv φ))
        (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s) s := by
      have haux : HasDerivAt (fun t => H t * deriv φ t - lam * φ t)
          (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s) s := by
        exact (hdH.mul hdφ').sub (hdφ.const_mul lam)
      refine haux.congr_of_eventuallyEq ?_
      filter_upwards [hs_nhds] with t ht
      linarith [hode t ht]
    have hsq : HasDerivAt (fun t => deriv φ t ^ 2) (2 * deriv φ s * deriv (deriv φ) s) s := by
      have h1 : HasDerivAt (fun t => deriv φ t ^ 2)
          (((2 : ℕ) : ℝ) * deriv φ s ^ (2 - 1) * deriv (deriv φ) s) s := hdφ'.pow 2
      convert h1 using 1
      ring
    have hW1 : HasDerivAt W
        (2 * deriv φ s * deriv (deriv φ) s -
          (deriv φ s * deriv (deriv φ) s +
            φ s * (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s))) s :=
      hsq.sub (hdφ.mul hdφ'')
    have hval_eq : 2 * deriv φ s * deriv (deriv φ) s -
        (deriv φ s * deriv (deriv φ) s +
          φ s * (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s)) =
        H s * W s - deriv H s * φ s * deriv φ s := by
      dsimp only [W]
      linear_combination deriv φ s * hode s hs
    rwa [hval_eq] at hW1
  have hg_deriv : ∀ s ∈ Set.Icc σ τ,
      HasDerivAt g (-(Real.exp (-A s) * deriv H s * φ s * deriv φ s)) s := by
    intro s hs
    have h1 : HasDerivAt g
        (Real.exp (-A s) * (-H s) * W s +
          Real.exp (-A s) * (H s * W s - deriv H s * φ s * deriv φ s)) s :=
      ((hA_deriv s hs).neg.exp).mul (hW_deriv s (hIcc_sub hs))
    have hval : Real.exp (-A s) * (-H s) * W s +
        Real.exp (-A s) * (H s * W s - deriv H s * φ s * deriv φ s) =
        -(Real.exp (-A s) * deriv H s * φ s * deriv φ s) := by ring
    rwa [hval] at h1
  have hg_cont : ContinuousOn g (Set.Icc σ τ) :=
    fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
  by_contra hnot
  push Not at hnot
  have hgs0 : g s0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnot
  have hgσ : 0 < g σ := by
    have hWσ : W σ = 1 := by dsimp [W]; rw [hφσ, hφ'σ]; ring
    dsimp [g]; rw [hWσ, mul_one]; exact Real.exp_pos _
  have hgτ : 0 ≤ g τ := by
    have hWτ : W τ = deriv φ τ ^ 2 := by dsimp [W]; rw [hφτ]; ring
    dsimp [g]; rw [hWτ]; positivity
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hστ.le) hg_cont
  have hex_int : ∃ s_star ∈ Set.Ioo σ τ, IsMinOn g (Set.Icc σ τ) s_star ∧ g s_star ≤ 0 := by
    by_cases hlt : g s_min < 0
    · have hneσ : s_min ≠ σ := fun h => by rw [h] at hlt; linarith
      have hneτ : s_min ≠ τ := fun h => by rw [h] at hlt; linarith
      refine ⟨s_min, ⟨lt_of_le_of_ne hs_min_mem.1 hneσ.symm, lt_of_le_of_ne hs_min_mem.2 hneτ⟩,
              hs_min, hlt.le⟩
    · push Not at hlt
      have hs0_min : IsMinOn g (Set.Icc σ τ) s0 := by
        intro t ht
        change g s0 ≤ g t
        have hle : g s_min ≤ g t := hs_min ht
        linarith
      exact ⟨s0, hs0, hs0_min, hgs0⟩
  obtain ⟨s_star, hs_star_oo, hs_star_min, hs_star_le⟩ := hex_int
  have hs_star_cc : s_star ∈ Set.Icc σ τ := Set.Ioo_subset_Icc_self hs_star_oo
  have hloc : IsLocalMin g s_star :=
    hs_star_min.isLocalMin (Icc_mem_nhds hs_star_oo.1 hs_star_oo.2)
  have hderiv0 : deriv g s_star = 0 := hloc.deriv_eq_zero
  rw [(hg_deriv s_star hs_star_cc).deriv] at hderiv0
  have hφ'_zero : deriv φ s_star = 0 := by
    have h1 : Real.exp (-A s_star) * deriv H s_star * φ s_star ≠ 0 := by
      have he := Real.exp_pos (-A s_star)
      have hh := hH' s_star (hIcc_sub hs_star_cc)
      have hp := hφpos s_star hs_star_oo
      positivity
    have h2 : Real.exp (-A s_star) * deriv H s_star * φ s_star * deriv φ s_star = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left h1
  have hφ''_eq : deriv (deriv φ) s_star = -lam * φ s_star := by
    have := hode s_star (hIcc_sub hs_star_cc)
    rw [hφ'_zero, mul_zero, sub_zero] at this
    linarith
  have hW_pos : 0 < W s_star := by
    dsimp [W]
    rw [hφ'_zero, hφ''_eq]
    have hp := hφpos s_star hs_star_oo
    have hpos : 0 < lam * (φ s_star) ^ 2 := mul_pos hlam (sq_pos_of_pos hp)
    linarith
  have hg_pos : 0 < g s_star := mul_pos (Real.exp_pos _) hW_pos
  linarith
