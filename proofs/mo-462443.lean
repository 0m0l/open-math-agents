import OMAStatements.S_mo_462443
import Mathlib
open OMA.S_mo_462443

noncomputable def B (a r : ℝ) (n : ℕ) := b a n * r ^ (2 * n)
noncomputable def C (a r : ℝ) (n : ℕ) := c a n * r ^ (2 * n)

theorem OMA.solution : type_of% @OMA.S_mo_462443.main := by
  have bs (a r : ℝ) : HasSum (B a r) (J₀ (a * r)) := by
    rw [show B a r = b (a * r) from funext fun n => by unfold B b; rw [pow_mul]; ring]
    refine (Summable.of_norm_bounded (Real.summable_pow_div_factorial |-(a * r) ^ 2 / 4|) fun n => ?_).hasSum
    simp only [b, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have h : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have cs (a r : ℝ) : HasSum (C a r) (Real.cos (a * r)) := by
    convert Real.hasSum_cos (a * r) using 1
    funext n; unfold C c; rw [mul_pow]; ring
  have series (a β k r : ℝ) : HasSum (fun i : I => A a β k i * r ^ (d i)) (J₀ (a * r) * J₀ (β * r) * Real.cos (k * r)) := by
    simp_rw [show ∀ i : I, A a β k i * r ^ (d i) = B a r i.1.1 * B β r i.1.2 * C k r i.2 by intro i; unfold A d B C; simp only [pow_add]; ring]
    have h := (bs a r).mul (bs β r) (summable_mul_of_summable_norm (bs a r).summable.norm (bs β r).summable.norm)
    exact h.mul (cs k r) (summable_mul_of_summable_norm h.summable.norm (cs k r).summable.norm)
  intro a β k x
  have hr : 0 < |x| + 1 := by positivity
  rw [← (series a β k x).tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected (u := fun i => ‖A a β k i * (|x| + 1) ^ (d i)‖) (g' := fun i y => A a β k i * y ^ (d i))
    (t := Set.Ioo (-(|x| + 1)) (|x| + 1)) (y₀ := 0) (series a β k _).summable.norm isOpen_Ioo isPreconnected_Ioo
  · intro i y _
    exact (((hasDerivAt_pow (d i + 1) y).const_mul (A a β k i)).div_const ((d i : ℝ) + 1)).congr_deriv (by
      rw [Nat.add_sub_cancel]; push_cast; field_simp)
  · intro i y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) _) (abs_nonneg _)
  · exact ⟨by linarith, hr⟩
  · simp
  · exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
