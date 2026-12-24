import OMAStatements.S_mo_312310
import Mathlib

-- ID: mo-312310
-- UTC: 2026-12-22T16:24:37Z
-- SHA: 6fc4d10de764647f8c0f92fe45c8adeba6e00322
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_312310.main := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨Complex.ofReal ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, ?_⟩
  intro ψ hψ hinit he
  let g := Function.uncurry ψ
  let L := Complex.imCLM.prod Complex.reCLM
  let f : ℂ → ℂ := g ∘ L
  have hd : Differentiable ℝ g := hψ.differentiable (by simp)
  have hc : Differentiable ℂ f := by
    intro z
    have hg := (hd (L z)).hasFDerivAt
    have hf := hg.comp z L.hasFDerivAt
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hf.differentiableAt, ?_⟩
    have ht : deriv (fun s => ψ s z.re) z.im = fderiv ℝ g (L z) (1, 0) :=
      (HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => (s, z.re)) z.im hg ((hasDerivAt_id' z.im).prodMk
        (hasDerivAt_const z.im z.re))).deriv
    have hx : deriv (ψ z.im) z.re = fderiv ℝ g (L z) (0, 1) :=
      (HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => (z.im, s)) z.re hg ((hasDerivAt_const z.re z.im).prodMk
        (hasDerivAt_id' z.re))).deriv
    have e := he z.im z.re
    rw [ht, hx] at e
    unfold f
    rw [hf.fderiv]
    simpa [L, Complex.real_smul] using e
  have ha : AnalyticOnNhd ℝ (f ∘ Complex.ofReal) Set.univ := by
    intro x _
    exact ((hc.analyticAt (x : ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt x)
  have hi (x : ℝ) : f (x : ℂ) = (b x : ℂ) := by
    simpa [f, g, L] using hinit x
  have hz : (f ∘ Complex.ofReal) =ᶠ[nhds (3 : ℝ)] (fun _ => (0 : ℂ)) := by
    filter_upwards [lt_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with x hx
    have h : b.rOut ≤ dist x 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < x)]
      exact hx.le
    simp [hi, b.zero_of_le_dist h]
  have eq := ha.eq_of_eventuallyEq analyticOnNhd_const hz
  have h := congrFun eq 0
  have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simp only [Function.comp_apply, hi, hb, Complex.ofReal_one, one_ne_zero] at h
