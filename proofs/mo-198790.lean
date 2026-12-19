import OMAStatements.S_mo_198790
import Mathlib

/-! `uniformOn` is the normalized counting measure, so `uniformOn (Icc (-√3) √3)` is the zero
measure (the interval is infinite). Hence `cubeLaw 1 n = 0` for `n ≥ 1`, every integral against
it vanishes, and the integrals of the constant function `1` cannot tend to
`∫ 1 ∂gaussianVector 1 = 1`. -/

open MeasureTheory ProbabilityTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by
  intro h
  have hu : OMA.S_mo_198790.uniformCoordinate = 0 := by
    unfold OMA.S_mo_198790.uniformCoordinate
    rw [uniformOn_eq_zero]
    left
    apply Set.Icc_infinite
    have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
    linarith
  haveI : IsFiniteMeasure OMA.S_mo_198790.uniformCoordinate := by rw [hu]; infer_instance
  have hc : ∀ n : ℕ, 1 ≤ n → OMA.S_mo_198790.cubeLaw 1 n = 0 := by
    intro n hn
    have : OMA.S_mo_198790.cubeLaw 1 n Set.univ = 0 := by
      unfold OMA.S_mo_198790.cubeLaw
      rw [Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin 1), (⟨0, hn⟩ : Fin n)))
        (by rw [hu]; rfl)
    exact Measure.measure_univ_eq_zero.mp this
  have h2 := h.2 1 1
  have hev : (fun n : ℕ => ∫ x, (1 : BoundedContinuousFunction (Fin 1 → ℝ) ℝ)
      (OMA.S_mo_198790.blockSums 1 n x) ∂OMA.S_mo_198790.cubeLaw 1 n) =ᶠ[atTop]
      fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hc n hn, integral_zero_measure]
  have hlim : ∫ x, (1 : BoundedContinuousFunction (Fin 1 → ℝ) ℝ) x
      ∂OMA.S_mo_198790.gaussianVector 1 = 1 := by
    simp [OMA.S_mo_198790.gaussianVector]
  have := tendsto_nhds_unique (h2.congr' hev) tendsto_const_nhds
  rw [hlim] at this
  norm_num at this
