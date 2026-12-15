import OMAStatements.S_mo_359321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359321.main := by
  let e₁ : ℝ × ℝ → ℝ × ℝ := fun p => (Real.cos p.1, Real.sin p.1)
  let e₂ : ℝ × ℝ → ℝ × ℝ := fun p => (-Real.sin p.1, Real.cos p.1)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => p + (1 / Real.sqrt 2) • (Real.sqrt 2 • e₁ p)
  have hs : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hφ : φ = fun p => (p.1 + Real.cos p.1, p.2 + Real.sin p.1) := by
    funext p
    simp only [φ, e₁, smul_smul, hs, one_smul]
    rfl
  have hD : ∀ p : ℝ × ℝ, HasFDerivAt φ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + (-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    intro p
    rw [hφ]
    apply HasFDerivAt.prodMk
    · exact (hasFDerivAt_fst).add ((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst)
    · exact (hasFDerivAt_snd).add ((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst)
  have hfd : ∀ p u, fderiv ℝ φ p u = ((1 - Real.sin p.1) * u.1, u.2 + Real.cos p.1 * u.1) := by
    intro p u
    rw [(hD p).fderiv]
    simp; ring
  refine ⟨e₁, e₂, φ, ?_, ?_, fun p => ⟨?_, ?_, ?_⟩, fun p => rfl, hfd, fun p => ?_, ?_⟩
  · exact (Real.contDiff_cos.comp contDiff_fst).prodMk (Real.contDiff_sin.comp contDiff_fst)
  · exact (Real.contDiff_sin.comp contDiff_fst).neg.prodMk (Real.contDiff_cos.comp contDiff_fst)
  · simp [e₁, Real.cos_sq_add_sin_sq]
  · simp [e₂, Real.sin_sq_add_cos_sq]
  · simp [e₁, e₂]; ring
  · simp [Matrix.det_fin_two]
  · rintro ⟨ψ, hψd, hψ⟩
    set p0 : ℝ × ℝ := (Real.pi / 2, 0)
    have hc := (hψd (φ p0)).hasFDerivAt.comp p0 (hD p0)
    have hid : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p0 := by
      have : ψ ∘ φ = id := funext hψ
      rw [this]; exact hasFDerivAt_id p0
    have hu := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (1, 0)) (hc.unique hid)
    simp [p0] at hu
    rw [show ((0:ℝ), (0:ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero] at hu
    simp [Prod.ext_iff] at hu
