import OMAStatements.S_mo_438749
import Mathlib

open OMA.S_mo_438749 Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438749.main) := by
  intro h
  obtain ⟨f, a, r, hf, heq⟩ := h (1 / 2) (by norm_num) fun k hk => by
    have : (2 * k : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = 1)
    omega
  let g (x : ℝ) := (2 / Real.pi) * x * Real.exp (2 * x)
  have hg : HasDerivAt g (2 / Real.pi) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 / Real.pi)).mul (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp)).congr_deriv
      (by simp)
  have hev : (fun x => f x ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [nhdsWithin_le_nhds (Metric.eball_mem_nhds (0 : ℝ) hf.r_pos), self_mem_nhdsWithin] with x hx hx'
    have hx0 : 0 < x := hx'
    rw [heq x hx0 hx]; dsimp [g, besselK]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one, ← Real.sqrt_eq_rpow (x / 2),
      show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num]
    simp only [Real.rpow_zero, mul_one]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hx0), inv_pow, mul_pow, mul_pow, div_pow, mul_one, neg_sq, neg_sq,
      Real.sq_sqrt (by positivity : 0 ≤ x / 2), Real.sq_sqrt Real.pi_pos.le,
      show Real.exp (2 * x) = (Real.exp (-x) ^ 2)⁻¹ by rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
    have := (Real.exp_pos (-x)).ne'; field_simp [hx0.ne', Real.pi_ne_zero]
  have hfs : HasDerivAt (fun x => f x ^ 2) (2 * f 0 * deriv f 0) 0 :=
    (hf.analyticAt.differentiableAt.hasDerivAt.pow 2).congr_deriv (by ring)
  have hf0 : f 0 = 0 := by
    simpa [g] using tendsto_nhds_unique (hfs.continuousAt.continuousWithinAt (s := Ioi 0))
      ((hg.continuousAt.continuousWithinAt (s := Ioi 0)).congr' hev.symm)
  have h0' : HasDerivWithinAt (fun x => f x ^ 2) 0 (Ioi 0) 0 := by simpa [hf0] using hfs.hasDerivWithinAt (s := Ioi 0)
  have h0 : HasDerivWithinAt g 0 (Ioi 0) 0 := h0'.congr_of_eventuallyEq hev.symm (by simp [g, hf0])
  have hu := uniqueDiffWithinAt_Ioi (0 : ℝ)
  exact (div_pos (by norm_num) Real.pi_pos).ne' ((h0.derivWithin hu).symm.trans (hg.hasDerivWithinAt.derivWithin hu)).symm
