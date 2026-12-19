import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3

-- Multibrot boundary, reduction R3 by @deepqntm.
-- Shorter proof of the same step as the original argument at
-- https://github.com/lefttosolve2/open-math-agents/blob/e6cb499a2101c709d0805524abef06a047359689/proofs/Mandelbrot.volume_frontier_multibrotSet_eq_zero.R3.H1.lean
-- Credit: @alan008

open MeasureTheory Filter Function Metric Mandelbrot
open scoped ComplexConjugate

-- Conjugate parameters have orbits with the same norms, for every exponent.
private lemma reflected (n : ℕ) :
    Complex.conjLIE ⁻¹' frontier (multibrotSet n) = frontier (multibrotSet n) := by
  refine (Complex.conjLIE.toHomeomorph.preimage_frontier _).trans (congrArg frontier ?_)
  change Complex.conjLIE ⁻¹' multibrotSet n = multibrotSet n
  ext c
  have h : Semiconj (conj : ℂ → ℂ) (fun z => z ^ n + c) (fun z => z ^ n + conj c) :=
    fun z => by simp
  have orbit (k : ℕ) := (h.iterate_right k) 0
  simp only [map_zero] at orbit
  simp only [Set.mem_preimage, Complex.conjLIE_apply, multibrotSet, Set.mem_ofPred_eq,
    ← tendsto_norm_atTop_iff_cobounded, ← orbit, Complex.norm_conj]

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3.H1 := by
  intro cover n
  let U := frontier (multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}
  have null : volume U = 0 := by
    -- Bound the area by the sum of squared radii times the unit disk area.
    have lim := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1)).ne)
    rw [ENNReal.ofReal_zero, zero_mul] at lim
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' lim fun m => ?_
    obtain ⟨N, z, r, hr, sub, bound⟩ := cover n m
    refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume _).trans ?_)
    have dim : Module.finrank ℝ ℂ = 2 := by
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    simp_rw [Measure.addHaar_closedBall volume _ (hr _), dim]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (r i))]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal bound) bot_le
  refine measure_mono_null ?_ (measure_union_null null
    (Complex.conjLIE.measurePreserving.quasiMeasurePreserving.preimage_null null))
  intro c hc
  rcases le_total 0 c.im with h | h
  · exact Or.inl ⟨hc, h⟩
  · refine Or.inr ⟨?_, ?_⟩
    · change c ∈ Complex.conjLIE ⁻¹' frontier (multibrotSet n)
      rwa [reflected]
    · exact neg_nonneg.mpr h
