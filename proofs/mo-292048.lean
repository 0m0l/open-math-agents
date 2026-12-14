import OMAStatements.S_mo_292048
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_292048.main := by
  intro a ε ha hε x y T hT hx hy hper
  set k := -2 / ε
  have hkε : k * ε = -2 := by simp [k]; field_simp
  let G (t : ℝ) := Real.exp (k * y t)
  let W (t : ℝ) := G t * (-a / 2 + x t / 2 - (x t ^ 2 - y t - ε / 2) / (4 * a))
  have dG : ∀ t, HasDerivAt G (-2 * (a - x t) * G t) t := fun t =>
    ((hy t).const_mul k).exp.congr_deriv (by
      show Real.exp (k * y t) * (k * (ε * (a - x t))) = -2 * (a - x t) * G t
      linear_combination Real.exp (k * y t) * (a - x t) * hkε)
  have dW : ∀ t, HasDerivAt W ((a - x t) ^ 2 * G t) t := fun t =>
    ((dG t).mul (((hasDerivAt_const t (-a / 2)).add ((hx t).div_const 2)).sub
      (((((hx t).pow 2).sub (hy t)).sub_const (ε / 2)).div_const (4 * a)))).congr_deriv
      (by simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; field_simp; ring)
  have hmono : Monotone W := monotone_of_deriv_nonneg (fun t => (dW t).differentiableAt)
    fun t => by rw [(dW t).deriv]; exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hperW : ∀ t, W (t + T) = W t := fun t => by simp [W, G, (hper t).1, (hper t).2]
  have hxa : ∀ t, x t = a := fun t => by
    have hev : W =ᶠ[𝓝 t] fun _ => W (t - T / 2) := by
      filter_upwards [Icc_mem_nhds (sub_lt_self t (half_pos hT)) (lt_add_of_pos_right t (half_pos hT))] with v hv
      exact le_antisymm ((hmono (by linarith [hv.2] : v ≤ t - T / 2 + T)).trans_eq (hperW _)) (hmono hv.1)
    have h0 := ((hasDerivAt_const t (W (t - T / 2))).congr_of_eventuallyEq hev).unique (dW t)
    linarith [sq_eq_zero_iff.1 ((mul_eq_zero.1 h0.symm).resolve_right (Real.exp_pos _).ne')]
  intro t
  have h1 := hx t; rw [show x = fun _ => a from funext hxa] at h1
  exact ⟨hxa t, by linarith [(hasDerivAt_const t a).unique h1]⟩
