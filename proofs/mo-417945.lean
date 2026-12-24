import OMAStatements.S_mo_417945
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A two-mode smooth counterexample to the local boundary estimate in MO-417945.
Credit: @JoakimMunkhammar
-/

open Real Set MeasureTheory OMA.S_mo_417945

namespace DirichletBoundaryEstimate

noncomputable section

private def mode (a t x : ℝ) : ℝ := exp (-(a^2) * t) * sin (a*x)
private def heat (t x : ℝ) : ℝ := (3 * mode 1 t x - mode 3 t x) / 4

private lemma heat_time (t x : ℝ) : HasDerivAt (fun s => heat s x)
    ((-3 * exp (-t) * sin x + 9 * exp (-9*t) * sin (3*x))/4) t := by
  have hm (a : ℝ) := (((hasDerivAt_id' t).const_mul (-(a^2))).exp).mul_const (sin (a*x))
  apply ((((hm 1).const_mul 3).sub (hm 3)).div_const 4).congr_deriv
  norm_num
  ring

private lemma heat_space (t x : ℝ) : HasDerivAt (heat t)
    ((3 * exp (-t) * cos x - 3 * exp (-9*t) * cos (3*x))/4) x := by
  have hm (a : ℝ) := (((hasDerivAt_id' x).const_mul a).sin).const_mul (exp (-(a^2)*t))
  apply ((((hm 1).const_mul 3).sub (hm 3)).div_const 4).congr_deriv
  norm_num
  ring

private lemma heat_space2 (t x : ℝ) : deriv (deriv (heat t)) x =
    (-3 * exp (-t) * sin x + 9 * exp (-9*t) * sin (3*x))/4 := by
  rw [show deriv (heat t) = _ from funext (fun y => (heat_space t y).deriv)]
  have h₁ := (Real.hasDerivAt_cos x).const_mul (3 * exp (-t))
  have h₃ := (((hasDerivAt_id' x).const_mul 3).cos).const_mul (3 * exp (-9*t))
  apply HasDerivAt.deriv
  apply ((h₁.sub h₃).div_const 4).congr_deriv
  ring

private lemma initial (x : ℝ) : heat 0 x = sin x ^ 3 := by
  simp [heat, mode, Real.sin_three_mul]

private lemma solution : HeatSolution heat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Function.uncurry heat mode
    fun_prop
  · intro t ht
    simp [heat, mode, Real.sin_three_mul]
  · intro t ht x hx
    rw [(heat_time t x).deriv, heat_space2]
  · rw [show deriv (heat 0) = _ from funext (fun x => (heat_space 0 x).deriv)]
    apply Continuous.intervalIntegrable
    unfold heat mode
    fun_prop

private lemma sin_le_dist {x : ℝ} (hx : x ∈ Ioo 0 π) : sin x ≤ boundaryDist x := by
  refine le_min (Real.sin_le hx.1.le) ?_
  rw [← Real.sin_pi_sub x]
  exact Real.sin_le (sub_nonneg.mpr hx.2.le)

private lemma initial_bound {x d : ℝ} (hx : x ∈ Ioo 0 π) (hd : boundaryDist x ≤ d) :
    |heat 0 x| ≤ d^2 * boundaryDist x := by
  rw [initial, abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) 3)]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
  have h := sin_le_dist hx
  calc
    sin x^3 = sin x^2 * sin x := by ring
    _ ≤ d^2 * boundaryDist x := mul_le_mul (pow_le_pow_left₀ hs (h.trans hd) 2) h hs (sq_nonneg _)

private def coeff : ℝ := (3/4:ℝ)*(exp (-1) - exp (-9))

private lemma coeff_pos : 0 < coeff := by
  unfold coeff
  apply mul_pos (by norm_num)
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))

private lemma positive_time {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ π/2) :
    coeff * (2/π*x) ≤ heat 1 x := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  calc
    coeff * (2/π*x) ≤ coeff * sin x := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx hb) coeff_pos.le
    _ ≤ coeff * sin x + exp (-9)*sin x^3 := le_add_of_nonneg_right (by positivity)
    _ = heat 1 x := by
      simp [coeff, heat, mode, Real.sin_three_mul]
      ring_nf

end
end DirichletBoundaryEstimate

open DirichletBoundaryEstimate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417945.main) := by
  rintro ⟨κ, lam, hκ, hlam, claim⟩
  let C := (coeff * (2/π))/(2*lam)
  have hC : 0 < C := by dsimp [C]; positivity [coeff_pos, Real.pi_pos]
  let d := Real.sqrt C
  have hd : 0 < d := Real.sqrt_pos.mpr hC
  have hd2 : d^2 = C := Real.sq_sqrt hC.le
  let x := min (κ*d) (π/2) / 2
  have hx : 0 < x := by dsimp [x]; exact div_pos (lt_min (mul_pos hκ hd) (by linarith [Real.pi_pos])) (by norm_num)
  have hxκ : x ≤ κ*d := by dsimp [x]; linarith [min_le_left (κ*d) (π/2), mul_pos hκ hd]
  have hxπ : x ≤ π/2 := by dsimp [x]; linarith [min_le_right (κ*d) (π/2), Real.pi_pos]
  have hxin : x ∈ Ioo 0 π := ⟨hx,by linarith [Real.pi_pos]⟩
  have hdist : boundaryDist x = x := min_eq_left (by linarith)
  have he := claim heat solution d C hd hC (fun y hy hy' => hd2 ▸ initial_bound hy hy') 1
    (show (1:ℝ) ∈ Ioc 0 1 by constructor <;> norm_num) x hxin (by rwa [hdist])
  rw [hdist] at he
  have lower := (positive_time hx.le hxπ).trans (le_abs_self _)
  have hc : lam*C = (coeff*(2/π))/2 := by dsimp [C]; field_simp
  rw [hc] at he
  have hprod : 0 < coeff * (2/π) * x := mul_pos (mul_pos coeff_pos (by positivity)) hx
  linarith [show coeff * (2/π*x) = coeff*(2/π)*x by ring]
