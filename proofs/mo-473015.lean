import OMAStatements.S_mo_473015
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace OMA.S_mo_473015

private theorem periodic_parts {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (deriv f)) (hh : Continuous (deriv (deriv f)))
    (hp : ∀ t, f (t + 1) = f t) (a : ℝ) :
    (∫ t in a..a + 1, f t * deriv (deriv f) t) =
      -(∫ t in a..a + 1, (deriv f t)^2) := by
  have hp' : deriv f (a + 1) = deriv f a := by
    rw [← deriv_comp_add_const, show (fun t => f (t + 1)) = f from funext hp]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.continuous.continuousOn hg.continuous.continuousOn
    (fun t _ => (hf t).hasDerivAt) (fun t _ => (hg t).hasDerivAt)
    (hg.continuous.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    hp a, hp', sub_self, zero_sub]
  simp only [pow_two]

private theorem periodic_fiber {f : ℝ → ℝ → ℝ}
    (px : ∀ x y, f (x + 1) y = f x y)
    (py : ∀ x y, f x (y + 1) = f x y)
    (hx : ∀ y, Differentiable ℝ (fun x => f x y))
    (hxx : ∀ y, Differentiable ℝ (deriv (fun x => f x y)))
    (hy : ∀ x, Differentiable ℝ (f x))
    (hyy : ∀ x, Differentiable ℝ (deriv (f x)))
    (hc : Continuous (Function.uncurry f))
    (hcx : Continuous (fun p : ℝ × ℝ => deriv (fun x => f x p.2) p.1))
    (hcxx : Continuous (fun p : ℝ × ℝ => deriv (deriv (fun x => f x p.2)) p.1))
    (hcyy : Continuous (fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2))
    (hlap : ∀ x y, deriv (deriv (fun t => f t y)) x + deriv (deriv (f x)) y = 0)
    (a : ℝ) : deriv (fun x => f x 0) a = 0 := by
  let X (x y : ℝ) := f x y * deriv (deriv (fun t => f t y)) x
  let Y (x y : ℝ) := f x y * deriv (deriv (f x)) y
  let P (y : ℝ) := ∫ x in a..a + 1, (deriv (fun t => f t y) x)^2
  let Q (x : ℝ) := ∫ y in (0 : ℝ)..1, (deriv (f x) y)^2
  have hP (y : ℝ) : (∫ x in a..a + 1, X x y) = -P y :=
    periodic_parts (hx y) (hxx y)
      (hcxx.comp (continuous_id.prodMk continuous_const)) (fun x => px x y) a
  have hQ (x : ℝ) : (∫ y in (0 : ℝ)..1, Y x y) = -Q x := by
    simpa only [zero_add] using periodic_parts (hy x) (hyy x)
      (hcyy.comp (continuous_const.prodMk continuous_id)) (py x) 0
  have hXY (x y : ℝ) : X x y = -Y x y := by
    dsimp [X, Y]
    rw [eq_neg_of_add_eq_zero_left (hlap x y), mul_neg]
  have hY : Continuous (Function.uncurry Y) := hc.mul hcyy
  have hswap :
      (∫ x in a..a + 1, ∫ y in (0 : ℝ)..1, Y x y) =
        ∫ y in (0 : ℝ)..1, ∫ x in a..a + 1, Y x y := by
    apply intervalIntegral_intervalIntegral_swap
    exact (hY.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hsum : (∫ y in (0 : ℝ)..1, P y) = -(∫ x in a..a + 1, Q x) := calc
    _ = -(∫ y in (0 : ℝ)..1, ∫ x in a..a + 1, X x y) := by
      simp_rw [hP, intervalIntegral.integral_neg, neg_neg]
    _ = ∫ y in (0 : ℝ)..1, ∫ x in a..a + 1, Y x y := by
      simp_rw [hXY, intervalIntegral.integral_neg, neg_neg]
    _ = ∫ x in a..a + 1, ∫ y in (0 : ℝ)..1, Y x y := hswap.symm
    _ = _ := by simp_rw [hQ, intervalIntegral.integral_neg]
  have hab : a < a + 1 := by linarith
  have hnP (y : ℝ) : 0 ≤ P y :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hnQ : 0 ≤ ∫ x in a..a + 1, Q x :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  have hcP : Continuous P :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hcx.comp continuous_swap).pow 2) a (a + 1)
  by_contra hne
  have hpos : 0 < P 0 :=
    intervalIntegral.integral_pos hab
      ((hcx.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn
      (fun _ _ => sq_nonneg _)
      ⟨a, ⟨le_rfl, hab.le⟩, sq_pos_of_ne_zero hne⟩
  have htotal : 0 < ∫ y in (0 : ℝ)..1, P y :=
    intervalIntegral.integral_pos zero_lt_one hcP.continuousOn
      (fun y _ => hnP y) ⟨0, ⟨le_rfl, zero_le_one⟩, hpos⟩
  linarith

end OMA.S_mo_473015

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473015.main) := by
  rintro ⟨s₀, u, px, py, hs, hlap, hmix⟩
  have hconst (x s : ℝ) : u x 0 s = u 0 0 s := by
    obtain ⟨hx, hxx, hy, hyy, hc, hcx, _, hcxx, hcyy⟩ := hs s
    apply is_const_of_deriv_eq_zero (hx 0) _ x 0
    exact OMA.S_mo_473015.periodic_fiber
      (fun x y => px x y s) (fun x y => py x y s)
      hx hxx hy hyy hc hcx hcxx hcyy (fun x y => hlap x y s)
  have heq : (fun x => deriv (fun s => u x 0 s) s₀) =
      (fun _ : ℝ => deriv (fun s => u 0 0 s) s₀) := by
    funext x
    rw [show (fun s => u x 0 s) = (fun s => u 0 0 s) from funext (hconst x)]
  rw [heq, deriv_const] at hmix
  exact zero_ne_one hmix
