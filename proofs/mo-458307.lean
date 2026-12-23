import OMAStatements.S_mo_458307
import Mathlib

open MeasureTheory FourierTransform TemperedDistribution
open scoped ContDiff FourierTransform LineDeriv SchwartzMap

namespace OMA.P_mo_458307

open OMA.S_mo_458307

private noncomputable def frequency {d : ℕ} (v z : Space d) : ℂ :=
  inner ℝ z v

private noncomputable def factor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private noncomputable def frequencyTerm {d : ℕ} (i : Fin d) : Space d → ℂ :=
  factor • (factor • (frequency (yDirection i) * frequency (xDirection i)))

private noncomputable def symbol (d : ℕ) (z : Space d) : ℂ :=
  ∑ i : Fin d, frequencyTerm i z

private theorem frequency_growth {d : ℕ} (v : Space d) :
    (frequency v).HasTemperateGrowth := by
  unfold frequency
  fun_prop

private theorem scale_growth {d : ℕ} {a : Space d → ℂ}
    (ha : a.HasTemperateGrowth) (c : ℂ) : (c • a).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).mul ha

private theorem term_growth {d : ℕ} (i : Fin d) :
    (frequencyTerm i).HasTemperateGrowth :=
  scale_growth (scale_growth ((frequency_growth _).mul (frequency_growth _)) _) _

private theorem symbol_growth (d : ℕ) : (symbol d).HasTemperateGrowth := by
  unfold symbol
  exact Function.HasTemperateGrowth.sum (fun i _ ↦ term_growth i)

private theorem star_symbol (d : ℕ) (z : Space d) : star (symbol d z) = symbol d z := by
  have hfactor : star factor = -factor := by
    simp [factor, star_mul] <;> ac_rfl
  unfold symbol
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [frequencyTerm, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, star_mul, hfactor, frequency] <;>
    ac_rfl

private theorem fourier_mixed {d : ℕ} (u : 𝓢'(Space d, ℂ)) :
    𝓕 (mixed u) = smulLeftCLM ℂ (symbol d) (𝓕 u) := by
  unfold mixed symbol
  change fourierCLM ℂ 𝓢'(Space d, ℂ) (∑ i : Fin d, ∂_{xDirection i} (∂_{yDirection i} u)) = _
  rw [map_sum, TemperedDistribution.smulLeftCLM_sum (fun i _ ↦ term_growth i),
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change 𝓕 (∂_{xDirection i} (∂_{yDirection i} u)) = _
  rw [fourier_lineDerivOp_eq, fourier_lineDerivOp_eq]
  change factor • smulLeftCLM ℂ (frequency (xDirection i))
    (factor • smulLeftCLM ℂ (frequency (yDirection i)) (𝓕 u)) = _
  rw [map_smul, smulLeftCLM_smulLeftCLM_apply (frequency_growth _) (frequency_growth _)]
  have hp := (frequency_growth (yDirection i)).mul (frequency_growth (xDirection i))
  rw [frequencyTerm, smulLeftCLM_smul (scale_growth hp factor), smulLeftCLM_smul hp]
  rfl

private theorem ae_mul_of_distribution {d : ℕ} (a : Space d → ℂ)
    (ha : a.HasTemperateGrowth)
    (f g : Lp ℂ 2 (volume : Measure (Space d)))
    (h : (g : 𝓢'(Space d, ℂ)) = smulLeftCLM ℂ a (f : 𝓢'(Space d, ℂ))) :
    ∀ᵐ z ∂(volume : Measure (Space d)), g z = a z * f z := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp g).locallyIntegrable (by norm_num))
    (((Lp.memLp f).locallyIntegrable (by norm_num)).continuous_mul ha.1.continuous)
  intro test htest hcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ test) := hcompact.comp_left rfl
  let u : 𝓢(Space d, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp htest)
  have hpair := congrArg (fun v : 𝓢'(Space d, ℂ) ↦ v u) h
  simpa [u, SchwartzMap.smulLeftCLM_apply_apply ha, smul_eq_mul, Complex.real_smul,
    mul_assoc, mul_comm, mul_left_comm] using hpair

private theorem symmetric_pairing {d : ℕ} (f g : Lp ℂ 2 (volume : Measure (Space d)))
    (hg : (g : 𝓢'(Space d, ℂ)) = mixed (f : 𝓢'(Space d, ℂ))) :
    inner ℂ f g = inner ℂ g f := by
  have hFourier :
      ((𝓕 g : Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ)) =
        smulLeftCLM ℂ (symbol d)
          ((𝓕 f : Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq g, ← Lp.fourier_toTemperedDistribution_eq f, hg,
      fourier_mixed]
  have hae := ae_mul_of_distribution (symbol d) (symbol_growth d) (𝓕 f) (𝓕 g) hFourier
  rw [← Lp.inner_fourier_eq f g, ← Lp.inner_fourier_eq g f, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hae] with z hz
  rw [RCLike.inner_apply', RCLike.inner_apply', starRingEnd_apply, starRingEnd_apply,
    hz, star_mul, star_symbol]
  ac_rfl

end OMA.P_mo_458307

open OMA.P_mo_458307

theorem OMA.solution : type_of% @OMA.S_mo_458307.main := by
  intro d _ f g hg
  simpa only [L2.inner_def, RCLike.inner_apply', starRingEnd_apply, mul_comm] using
    symmetric_pairing f g hg
