import OMAStatements.S_mo_164284
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

-- Credit: @menelikbaye-digitalmethod

open Filter Topology MeasureTheory OMA.S_mo_164284

private noncomputable def modeKernel (n : ℕ) (x y : Torus) : ℂ :=
  fourier (n : ℤ) x * fourier (-(n : ℤ)) y

private noncomputable def projectMode (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = (n : ℤ) then a n else 0

private lemma projected_energy (s : ℝ) (a : ℤ → ℂ) (n : ℕ) :
    HasSum (energy s (projectMode n a)) (energy s a n) := by
  have h := hasSum_single (f := energy s (projectMode n a)) (n : ℤ)
    (fun k hk => by simp [energy, projectMode, hk])
  simpa [energy, projectMode] using h

theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨modeKernel, projectMode, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [modeKernel, fourier_coe_apply]
    have : ContDiff ℝ ⊤ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  · intro n u
    have kernel_action : kernelOp (modeKernel n) u = fun x => fourierCoeff u n * fourier (n : ℤ) x := by
      funext x
      simp only [kernelOp, modeKernel, mul_assoc, integral_const_mul, fourierCoeff, smul_eq_mul]
      exact mul_comm _ _
    funext k
    rw [kernel_action, fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases h : k = (n : ℤ)
    · subst k; simp [projectMode]
    · simp [projectMode, h]
  · intro n s a ha
    refine ⟨(projected_energy s a n).summable, ?_⟩
    rw [normSq, (projected_energy s a n).tsum_eq]
    exact ha.le_tsum _ (fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  · intro s a ha
    simp only [normSq, (projected_energy s a _).tsum_eq]
    exact (ha.comp_injective Nat.cast_injective).tendsto_atTop_zero
  · simp only [modeKernel, fourier_eval_zero, one_mul]
    intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
