import OMAStatements.S_mo_96350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96350.main := by
  intro M
  refine ⟨isCompact_sphere 0 1, Set.univ, Set.univ, fun _ => 0, fun z => Complex.normSq z - 1,
    isOpen_univ, isOpen_univ, by simp, fun z _ => analyticAt_const, ?_, fun z _ => rfl, ?_, ?_⟩
  · intro z _
    have hre : AnalyticAt ℝ (fun z : ℂ => z.re) z := Complex.reCLM.analyticAt z
    have him : AnalyticAt ℝ (fun z : ℂ => z.im) z := Complex.imCLM.analyticAt z
    have e : (fun z : ℂ => Complex.normSq z - 1) = fun z => z.re * z.re + z.im * z.im - 1 := by
      funext w; simp [Complex.normSq_apply]
    rw [e]
    exact ((hre.fun_mul hre).fun_add (him.fun_mul him)).fun_sub analyticAt_const
  · intro z hz
    have : ‖z‖ = 1 := by simpa [M] using hz.2
    simp [Complex.normSq_eq_norm_sq, this]
  · rintro ⟨W, a, hW, hMW, ha1, ha2⟩
    have h1 : (1 : ℂ) ∈ W := hMW (by simp [M])
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hW 1 h1
    have hz : (((1 + ε / 2 : ℝ)) : ℂ) ∈ W := hb (by
      rw [Metric.mem_ball, Complex.dist_eq]
      push_cast
      rw [show (1 : ℂ) + (ε : ℂ) / 2 - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)
    have e1 := ha1 ⟨hz, trivial⟩
    have e2 := ha2 ⟨hz, trivial⟩
    simp only at e1 e2
    rw [e1, Complex.normSq_ofReal] at e2
    nlinarith
