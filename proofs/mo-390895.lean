import OMAStatements.S_mo_390895
import Mathlib

open MeasureTheory OMA.S_mo_390895

namespace OMA_Helpers

lemma prodInt {f g : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : Continuous g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hs.mul_right

lemma parts {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    (∫ x, f x * deriv g x) = - ∫ x, deriv f x * g x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
    (prodInt hf.continuous hs (hg.continuous_deriv le_rfl))
    (prodInt (hf.continuous_deriv le_rfl) hs.deriv hg.continuous)
    (prodInt hf.continuous hs hg.continuous)

lemma splitInt {a b c d : ℝ → ℝ} (l : ℝ) (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) :
    (∫ x, a x + b x + l * (c x - d x)) =
    (∫ x, a x) + (∫ x, b x) + l * ((∫ x, c x) - ∫ x, d x) := by
  refine (integral_add (f := fun x => a x + b x) (g := fun x => l * (c x - d x))
    (ha.add hb) ((hc.sub hd).const_mul l)).trans ?_
  rw [integral_add ha hb, integral_const_mul, integral_sub hc hd]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_390895.main := by
  intro μ D p φ lam σ hμ hD hp hφ hs
  let m := fun x => μ x * p x
  let q := fun x => D x * p x
  have hm : ContDiff ℝ 1 m := hμ.mul (hp.of_le (by norm_num))
  have hq : ContDiff ℝ 2 q := hD.mul hp
  have hq' : ContDiff ℝ 1 (deriv q) := hq.deriv'
  have hf : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have ht : HasCompactSupport (fun x => φ (x + σ)) :=
    hs.comp_homeomorph (Homeomorph.addRight σ)
  have shift : (∫ x, φ (x + σ) * p x) = ∫ x, φ x * p (x - σ) := by
    simpa using integral_add_right_eq_self (fun x => φ x * p (x - σ)) σ
  have base := prodInt hf.continuous hs hp.continuous
  have left := splitInt lam
    (prodInt hf'.continuous hs.deriv hm.continuous)
    (prodInt (hf'.continuous_deriv le_rfl) hs.deriv.deriv hq.continuous)
    (prodInt (hf.continuous.comp (continuous_id.add continuous_const)) ht hp.continuous)
    base
  have right := splitInt lam
    (prodInt hf.continuous hs (hm.continuous_deriv le_rfl)).neg
    (prodInt hf.continuous hs (hq'.continuous_deriv le_rfl))
    (prodInt hf.continuous hs (show Continuous (fun x => p (x - σ)) by fun_prop))
    base
  simp only [Function.comp_apply, Pi.add_apply, id_eq, Pi.neg_apply, integral_neg] at left right
  rw [shift] at left
  rw [parts hf hs hm, parts hf hs hq', parts hf' hs.deriv (hq.of_le (by norm_num)),
    neg_neg, neg_neg] at right
  refine Eq.trans ?_ (left.trans (right.symm.trans ?_))
  · apply integral_congr_ae
    filter_upwards with x
    simp only [jumpDiffusionGenerator, m, q]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    simp only [fokkerPlanckOperator, m, q]
    ring
