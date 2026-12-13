import OMAStatements.S_mo_321989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  intro T hT ⟨f, hf, hT0, _, hpde⟩
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hF1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hFd : Differentiable ℝ (fderiv ℝ f) := hF1.differentiable (by norm_num)
  have hFc : Continuous (fderiv ℝ f) := hF1.continuous
  have hFFc : Continuous (fderiv ℝ (fderiv ℝ f)) := hF1.continuous_fderiv (by norm_num)
  -- first partial in t
  have hG : ∀ t x : ℝ, deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
    intro t x
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hd (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hZ : ∀ t : ℝ, deriv (fun z => f (t, z)) = fun y => fderiv ℝ f (t, y) (0, 1) := by
    intro t; funext y
    have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact ((hd (t, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  have hH : ∀ t : ℝ, deriv (fun y => deriv (fun z => f (t, z)) y) 0 =
      fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1) := by
    intro t
    have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
    have h2 := (hFd (t, 0)).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
    rw [hZ t]
    simpa using h3.deriv
  have hHT : deriv (fun y => deriv (fun z => f (T, z)) y) 0 = 0 := by
    have hev : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)] with y hy
      have : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hT0 z hz
      rw [this.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  set P : ℝ → ℝ := fun t => 4 * fderiv ℝ f (t, 0) (1, 0) *
    fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1) with hPdef
  have hPc : Continuous P := by
    have c1 : Continuous fun t : ℝ => fderiv ℝ f (t, 0) (1, 0) :=
      (hFc.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    have c2 : Continuous fun t : ℝ => fderiv ℝ (fderiv ℝ f) (t, 0) (0, 1) (0, 1) :=
      ((hFFc.comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).clm_apply continuous_const
    exact (continuous_const.mul c1).mul c2
  have hP1 : ∀ t ∈ Set.Ico (0 : ℝ) T, P t = 1 := by
    intro t ht
    have := hpde t ht 0 ⟨by norm_num, by norm_num⟩
    rw [hG, hH] at this
    exact this
  have hsub : closure (Set.Ico (0 : ℝ) T) ⊆ {t | P t = 1} :=
    closure_minimal hP1 (isClosed_eq hPc continuous_const)
  rw [closure_Ico hT.ne] at hsub
  have h1 : P T = 1 := hsub ⟨hT.le, le_rfl⟩
  have h0 : P T = 0 := by
    simp only [hPdef]
    rw [← hH T, hHT]; ring
  linarith
