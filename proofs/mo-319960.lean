import OMAStatements.S_mo_319960
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped RealInnerProductSpace

private lemma inner_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ y, u y * v y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with y hy hz
  simp [hy, hz, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X m μ K f hK hf hK2 hf2 hI hT
  have bound (x : X) :
      (∫ y, K x y * f y ∂μ) ^ 2 ≤
        (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) := by
    have hu := (memLp_two_iff_integrable_sq (hK x)).2 (hK2 x)
    have hv := (memLp_two_iff_integrable_sq hf).2 hf2
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := ℝ) (hu.toLp (K x)) (hv.toLp f)) 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_integral, inner_integral, inner_integral] at h
    simpa only [sq] using h
  have major := hI.mul_const (∫ y, (f y) ^ 2 ∂μ)
  have ht := major.mono' (hT.pow 2) (ae_of_all μ fun x => by
    simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_pow, sq_abs] using bound x)
  refine ⟨ht, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono ht major bound
