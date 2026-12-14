import OMAStatements.S_mo_461305
import Mathlib

/-!
The characteristic function of the mixture is the weighted sum of those of the Gaussians:
charFun t = ∑ w i * exp (-(v i) t^2 / 2), a real number. Each summand is antitone on t > 0, and
the one with w i > 0 (it exists since the weights sum to 1) is strictly antitone; each summand
tends to 0 at infinity since v i > 0.
-/

open MeasureTheory ProbabilityTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  have hint : ∀ (σ : NNReal) (t : ℝ), Integrable
      (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) (gaussianReal 0 σ) := fun σ t =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x => le_of_eq (by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]))
  have hcf : ∀ t : ℝ, charFun (OMA.S_mo_461305.mixture w v) t =
      ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    intro t
    rw [charFun_apply_real, OMA.S_mo_461305.mixture,
      integral_finsetSum_measure (fun i _ => (hint (v i) t).smul_measure ENNReal.ofReal_ne_top),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal,
      ENNReal.toReal_ofReal (hw i), Complex.ofReal_mul, Complex.ofReal_exp, Complex.real_smul]
    congr 2
    push_cast
    ring
  refine ⟨fun t => by rw [hcf]; exact Complex.ofReal_im _, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [hcf, Complex.ofReal_re]
    have ha' : 0 < a := ha
    have hab2 : a ^ 2 < b ^ 2 := by nlinarith
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra h
      have hle : ∀ i, w i ≤ 0 := fun i => not_lt.1 (fun hi => h ⟨i, hi⟩)
      have := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hle i)
      linarith
    apply Finset.sum_lt_sum
    · intro i _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw i)
      have := mul_le_mul_of_nonneg_left hab2.le (NNReal.coe_nonneg (v i))
      linarith
    · refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hj⟩
      have := mul_lt_mul_of_pos_left hab2 (NNReal.coe_pos.2 (hv j))
      linarith
  · have hterm : ∀ i, Tendsto (fun t : ℝ => w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)))
        atTop (𝓝 0) := by
      intro i
      have h1 : Tendsto (fun t : ℝ => (v i : ℝ) * t ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (NNReal.coe_pos.2 (hv i))).atTop_div_const
          two_pos
      have h2 : Tendsto (fun t : ℝ => Real.exp (-((v i : ℝ) * t ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      have h3 := h2.const_mul (w i)
      rwa [mul_zero] at h3
    have hf := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => hterm i)
    rw [Finset.sum_const_zero] at hf
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hf
    rw [Complex.ofReal_zero] at hc
    convert hc using 1
    funext t
    exact hcf t
