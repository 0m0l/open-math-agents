import OMAStatements.S_mo_314092
import Mathlib
open OMA.S_mo_314092 Set Real
private noncomputable def a (x : ℝ) := exp (exp x - x)
private theorem lb (x : ℝ) : 1 ≤ a x := by
  unfold a
  apply one_le_exp
  linarith [add_one_le_exp x]
private theorem coord (f : ℝ → ℝ) (h : ContDiff ℝ 1 f) (t : ℝ) (ht : 0 ≤ t) (hz : f 0 = 0) (hb : ∀ s ∈ Icc 0 t, |deriv f s| ≤ 1) : |f t| ≤ t := by
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1) (fun z _ => h.differentiable (by norm_num) z) hb (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simpa [hz, norm_eq_abs, abs_of_nonneg ht] using H
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314092.main) := by
  intro H
  have hc : CompleteWarp a := by
    intro R _
    use R
    intro x y t ht hx hy sx sy h
    constructor
    · apply le_trans (coord x sx t ht.1 hx _) ht.2
      intro s hs
      rw [abs_le]
      constructor <;> nlinarith [h s hs, sq_nonneg (a (x s) * deriv y s)]
    · apply le_trans (coord y sy t ht.1 hy _) ht.2
      intro s hs
      have hh : |a (x s) * deriv y s| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [h s hs, sq_nonneg (deriv x s)]
      rw [abs_mul, abs_of_nonneg (by linarith [lb (x s)])] at hh
      nlinarith [mul_nonneg (sub_nonneg.mpr (lb (x s))) (abs_nonneg (deriv y s))]
  let u : ℝ × ℝ → ℝ := fun p => exp p.1
  have hs : ContDiff ℝ ⊤ a := by unfold a; fun_prop
  have hu : ContDiff ℝ ⊤ u := by dsimp [u]; fun_prop
  have hl (x y : ℝ) : (u (x,y))^2 ≤ lap a u x y := by
    simp [lap, u, Real.deriv_exp]
    have ha : HasDerivAt a (a x * (exp x - 1)) x := ((hasDerivAt_exp x).sub (hasDerivAt_id x)).exp
    change exp x ^ 2 ≤ deriv (a * exp) x / a x
    rw [(ha.mul (hasDerivAt_exp x)).deriv, le_div_iff₀ (by linarith [lb x])]
    exact le_of_eq (by ring)
  have bad := H a hs (fun x => by linarith [lb x]) hc u hu (fun p => (exp_pos _).le) hl (0,0)
  simpa [u] using bad

