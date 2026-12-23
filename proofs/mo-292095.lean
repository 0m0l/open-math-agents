import OMAStatements.S_mo_292095
import Mathlib

/-!
The telescoping identity and derivative argument are from the canonical
proof by SulkBash and Claude Code, PR #83005. Here we use the library
telescoping sum and invert the derivative quotient before composing limits.
-/

open Filter Topology

namespace OMA.P292095

private noncomputable def g (t : ℝ) (n : ℕ) :=
  (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1))

private theorem step (t : ℝ) (ht : t ≠ 0) (n : ℕ) :
    (1 / (2 : ℝ) ^ (n + 1)) * (1 / (Real.exp (t / 2 ^ (n + 1)) + 1)) =
      g t (n + 1) - g t n := by
  unfold g
  have split : t / 2 ^ n = t / 2 ^ (n + 1) + t / 2 ^ (n + 1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [split, Real.exp_add]
  set u := Real.exp (t / 2 ^ (n + 1))
  have hu : u - 1 ≠ 0 := by
    simpa [u, sub_ne_zero] using (div_ne_zero ht (by positivity) : t / 2 ^ (n + 1) ≠ 0)
  have hv : u + 1 ≠ 0 := by positivity
  rw [show u * u - 1 = (u - 1) * (u + 1) by ring, pow_succ]
  field_simp
  ring

private theorem limit (t : ℝ) (ht : 0 < t) : Tendsto (g t) atTop (𝓝 (1 / t)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t
  simp only [one_div, inv_pow, ← div_eq_mul_inv, mul_zero] at h
  have h' : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall fun n => by
      exact div_ne_zero ht.ne' (by positivity)⟩
  have q := (Real.hasDerivAt_exp 0).tendsto_slope_zero.inv₀ (by simp : Real.exp 0 ≠ 0)
  simp only [zero_add, Real.exp_zero, smul_eq_mul, mul_inv, inv_inv, inv_one] at q
  refine ((q.comp h').div_const t).congr fun n => ?_
  simp only [Function.comp_apply, g, one_div]
  rw [mul_div_right_comm, div_right_comm t, div_self ht.ne', one_div]

end OMA.P292095

open OMA.P292095 in
theorem OMA.solution : type_of% @OMA.S_mo_292095.main := by
  refine ⟨fun t ht n => ?_, fun t ht => ?_⟩
  · simp_rw [step t ht, Finset.sum_range_sub]
    simp [g]
  · rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by positivity]
    simp_rw [step t ht.ne', Finset.sum_range_sub]
    simpa [g] using (limit t ht).sub_const (g t 0)
