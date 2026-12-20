import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
Scalar inversion. For `0 < m ≤ p` put `u = log (p / m) ≥ 0`. The hypothesis and `m ≤ p` give
`p * exp (-D * (1 + u) ^ K) ≤ 1`, so `log p ≤ D * (1 + u) ^ K` and
`(log p / D) ^ (1 / K) ≤ 1 + u`. Then `m = p * exp (-u) ≤ e * p * exp (-c * (log p) ^ (1 / K))`
with `c = (1 / D) ^ (1 / K)`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro D K hD hK
  have hK0 : 0 < K := by linarith
  have hD1 : 0 < 1 / D := one_div_pos.mpr hD
  have hK1 : 0 < 1 / K := one_div_pos.mpr hK0
  refine ⟨Real.exp 1, (1 / D) ^ (1 / K), 1 / K, Real.exp_pos 1,
    Real.rpow_pos_of_pos hD1 _, hK1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp m hmp hyp
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le hp0.le) (Real.exp_pos _).le
  · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hmp' : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
    have h := hyp hm0
    have hquot : 1 ≤ (p : ℝ) / m := by
      rw [le_div_iff₀ hmR]
      linarith
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log ((p : ℝ) / m) := ⟨_, rfl⟩
    rw [← hu] at h
    have hu0 : 0 ≤ u := by
      rw [hu]
      exact Real.log_nonneg hquot
    have hbase : 0 ≤ 1 + u := by linarith
    have h1 : (p : ℝ) * Real.exp (-D * (1 + u) ^ K) ≤ 1 := by
      have h2 : (p : ℝ) ^ 2 * Real.exp (-D * (1 + u) ^ K) ≤ (p : ℝ) := h.trans hmp'
      have h3 : (p : ℝ) * ((p : ℝ) * Real.exp (-D * (1 + u) ^ K)) ≤ (p : ℝ) * 1 := by
        calc (p : ℝ) * ((p : ℝ) * Real.exp (-D * (1 + u) ^ K))
            = (p : ℝ) ^ 2 * Real.exp (-D * (1 + u) ^ K) := by ring
          _ ≤ (p : ℝ) := h2
          _ = (p : ℝ) * 1 := (mul_one _).symm
      exact le_of_mul_le_mul_left h3 hp0
    have h4 : Real.log (p : ℝ) ≤ D * (1 + u) ^ K := by
      have h5 : Real.log ((p : ℝ) * Real.exp (-D * (1 + u) ^ K)) ≤ Real.log 1 :=
        Real.log_le_log (mul_pos hp0 (Real.exp_pos _)) h1
      rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at h5
      linarith
    have h6 : (Real.log (p : ℝ) / D) ^ (1 / K) ≤ 1 + u := by
      have h7 : Real.log (p : ℝ) / D ≤ (1 + u) ^ K := by
        rw [div_le_iff₀ hD]
        linarith
      calc (Real.log (p : ℝ) / D) ^ (1 / K) ≤ ((1 + u) ^ K) ^ (1 / K) :=
            Real.rpow_le_rpow (div_nonneg hlogp.le hD.le) h7 hK1.le
        _ = 1 + u := by
            rw [← Real.rpow_mul hbase, mul_one_div_cancel hK0.ne', Real.rpow_one]
    have h8 : (Real.log (p : ℝ) / D) ^ (1 / K) =
        (1 / D) ^ (1 / K) * Real.log (p : ℝ) ^ (1 / K) := by
      rw [show Real.log (p : ℝ) / D = Real.log (p : ℝ) * (1 / D) from div_eq_mul_one_div _ _,
        Real.mul_rpow hlogp.le hD1.le]
      exact mul_comm _ _
    rw [h8] at h6
    have h9 : (m : ℝ) = (p : ℝ) * Real.exp (-u) := by
      rw [hu, Real.exp_neg, Real.exp_log (div_pos hp0 hmR)]
      field_simp
    have h10 : Real.exp (-u) ≤
        Real.exp 1 * Real.exp (-(1 / D) ^ (1 / K) * Real.log (p : ℝ) ^ (1 / K)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc (m : ℝ) = (p : ℝ) * Real.exp (-u) := h9
      _ ≤ (p : ℝ) * (Real.exp 1 *
            Real.exp (-(1 / D) ^ (1 / K) * Real.log (p : ℝ) ^ (1 / K))) :=
          mul_le_mul_of_nonneg_left h10 hp0.le
      _ = Real.exp 1 * (p : ℝ) *
            Real.exp (-(1 / D) ^ (1 / K) * Real.log (p : ℝ) ^ (1 / K)) := by ring
