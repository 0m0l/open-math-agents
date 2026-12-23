import OMAStatements.S_mo_312310
import Mathlib

/-!
Take for `psi_0` a smooth bump function (equal to `1` at `0`, zero outside a ball).
If `psi` is a smooth solution, then `g (x + i t) = psi t x` is real differentiable and
the equation is exactly the Cauchy-Riemann equation, so `g` is entire.  It vanishes on
a real half-line (where `psi_0` vanishes), hence identically by the identity theorem,
contradicting `g 0 = psi_0 0 = 1`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_312310.main := by
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : ℝ)) := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩
  refine ⟨fun x : ℝ => ((b x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  · intro ψ hψ h0 hcr
    have hFd : Differentiable ℝ (Function.uncurry ψ) := hψ.differentiable (by simp)
    have hdiff : Differentiable ℂ (fun w : ℂ => ψ w.im w.re) := by
      intro z
      have hFz := (hFd (z.im, z.re)).hasFDerivAt
      have hg : HasFDerivAt (fun w : ℂ => ψ w.im w.re)
          ((fderiv ℝ (Function.uncurry ψ) (z.im, z.re)).comp
            (Complex.imCLM.prod Complex.reCLM)) z :=
        HasFDerivAt.comp (g := Function.uncurry ψ) z hFz
          (Complex.imCLM.prod Complex.reCLM).hasFDerivAt
      have hx : HasDerivAt (ψ z.im)
          (fderiv ℝ (Function.uncurry ψ) (z.im, z.re) (0, 1)) z.re :=
        hFz.comp_hasDerivAt z.re ((hasDerivAt_const z.re z.im).prodMk (hasDerivAt_id z.re))
      have ht : HasDerivAt (fun s => ψ s z.re)
          (fderiv ℝ (Function.uncurry ψ) (z.im, z.re) (1, 0)) z.im :=
        HasFDerivAt.comp_hasDerivAt (l := Function.uncurry ψ) z.im hFz
          ((hasDerivAt_id z.im).prodMk (hasDerivAt_const z.im z.re))
      have hCR := hcr z.im z.re
      rw [ht.deriv, hx.deriv] at hCR
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hg.differentiableAt, ?_⟩
      rw [hg.fderiv]
      have hLI : (Complex.imCLM.prod Complex.reCLM) Complex.I = ((1 : ℝ), (0 : ℝ)) := by simp
      have hL1 : (Complex.imCLM.prod Complex.reCLM) (1 : ℂ) = ((0 : ℝ), (1 : ℝ)) := by simp
      show fderiv ℝ (Function.uncurry ψ) (z.im, z.re)
          ((Complex.imCLM.prod Complex.reCLM) Complex.I) =
        Complex.I • fderiv ℝ (Function.uncurry ψ) (z.im, z.re)
          ((Complex.imCLM.prod Complex.reCLM) 1)
      rw [hLI, hL1, hCR, smul_eq_mul]
    have hana : AnalyticOnNhd ℂ (fun w : ℂ => ψ w.im w.re) Set.univ :=
      fun z _ => hdiff.analyticAt z
    have hev : ∀ᶠ x : ℝ in 𝓝[>] b.rOut, (fun w : ℂ => ψ w.im w.re) (x : ℂ) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      show ψ (x : ℂ).im (x : ℂ).re = 0
      rw [Complex.ofReal_im, Complex.ofReal_re, h0 x]
      show ((b x : ℝ) : ℂ) = 0
      rw [b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact (le_of_lt hx).trans (le_abs_self x)), Complex.ofReal_zero]
    have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] b.rOut) (𝓝[≠] ((b.rOut : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h => hx.ne' (Complex.ofReal_injective h)
    have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) (htend.frequently hev.frequently)
    have h00 : ψ (0 : ℂ).im (0 : ℂ).re = 0 := hzero (Set.mem_univ 0)
    rw [Complex.zero_im, Complex.zero_re, h0 0] at h00
    have hb1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have h01 : ((b 0 : ℝ) : ℂ) = 0 := h00
    rw [hb1] at h01
    exact one_ne_zero (Complex.ofReal_eq_zero.1 h01)
