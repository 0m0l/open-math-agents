import OMAStatements.S_mo_319735
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real Set Filter Topology
noncomputable section
namespace Heat

def a (t : ℝ) := if t = 0 then (0 : ℝ) else exp (-2 * t)

lemma da (t : ℝ) : deriv a t = -2 * a t := by
  by_cases ht : t = 0
  · subst t
    rw [show a 0 = 0 by simp [a], mul_zero]
    apply deriv_zero_of_not_differentiableAt
    intro h
    have H : Tendsto a (𝓝[≠] (0 : ℝ)) (𝓝 (exp (-2 * 0))) := by
      have hc : Continuous (fun x : ℝ => exp (-2 * x)) := by fun_prop
      apply (hc.continuousAt.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (if_neg (show x ≠ 0 from hx)).symm
    have he := tendsto_nhds_unique H (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simp [a] at he
  · have he : a =ᶠ[𝓝 t] fun x => exp (-2 * x) := by
      filter_upwards [eventually_ne_nhds ht] with x hx
      exact if_neg hx
    rw [he.deriv_eq, (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).deriv]
    simp [a, ht, mul_comm]

def u (t x y : ℝ) := a t * sin x * sin y

lemma dt (t x y : ℝ) :
    deriv (fun s => u s x y) t = -2 * a t * sin x * sin y := by
  unfold u
  rw [deriv_mul_const_field, deriv_mul_const_field, da]

lemma pde (t x y : ℝ) :
    deriv (fun s => u s x y) t -
      (deriv (fun r => deriv (fun s => u t s y) r) x +
       deriv (fun r => deriv (fun s => u t x s) r) y) = 0 := by
  rw [dt]
  simp only [u, deriv_mul_const_field, deriv_const_mul_field, Real.deriv_sin, Real.deriv_cos]
  ring

lemma pos : 0 < ∫ x in (0 : ℝ)..π, sin x ^ 2 := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (show Continuous (fun x : ℝ => sin x ^ 2) by fun_prop).intervalIntegrable _ _
  · intro x hx
    exact pow_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) _
  · exact pi_pos

lemma time_pos : 0 < ∫ t in (0 : ℝ)..π, (-2 * a t) ^ 2 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
    (g := fun t => (-2 * exp (-2 * t)) ^ 2) (by
      intro t ht
      simp [a, ht.1.ne'])]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (show Continuous (fun t : ℝ => (-2 * exp (-2 * t)) ^ 2) by
      fun_prop).intervalIntegrable _ _
  · intro t _
    exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (exp_pos _).ne')
  · exact pi_pos

lemma positive :
    0 < ∫ t in (0 : ℝ)..π, ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      |deriv (fun s => u s x y) t| ^ (2 : ℝ) := by
  simp only [dt, Real.rpow_two, sq_abs, mul_pow, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  have ht := time_pos
  simp only [mul_pow, intervalIntegral.integral_const_mul] at ht
  exact mul_pos (mul_pos ht pos) pos

end Heat

open Heat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro h
  obtain ⟨C, _, hc⟩ := h π pi_pos 2 (by norm_num)
  have bd : ∀ t x y : ℝ, (x = 0 ∨ x = π ∨ y = 0 ∨ y = π) → u t x y = 0 := by
    intro t x y hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [u]
  have hi := hc u pde bd
  have hz : ∀ x y, u 0 x y = 0 := by simp [u, a]
  simp only [← sub_eq_zero.mp (pde _ _ _), hz, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0),
    intervalIntegral.integral_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), mul_zero] at hi
  exact (not_le_of_gt (add_pos (Real.rpow_pos_of_pos positive _)
    (Real.rpow_pos_of_pos positive _))) hi
