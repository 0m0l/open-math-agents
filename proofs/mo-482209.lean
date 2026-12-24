import OMAStatements.S_mo_482209

open OMA.S_mo_482209

theorem OMA.solution : type_of% @OMA.S_mo_482209.main := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp : 0 < 1 - Real.exp (-1) := sub_pos.mpr hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact mul_pos hp (Real.exp_pos _)
  · have h := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-1)) hlt).mul_left
      (1 - Real.exp (-1))
    have he : (1 - Real.exp (-1)) * (1 - Real.exp (-1))⁻¹ = 1 :=
      mul_inv_cancel₀ hp.ne'
    rw [he] at h
    have hf : mass = fun n : ℕ => (1 - Real.exp (-1)) * Real.exp (-1) ^ n := by
      funext n
      unfold mass
      rw [← Real.exp_nat_mul]
      simp
    rw [hf]
    exact h
  · intro n
    refine ⟨continuous_const, by simp [OMA.S_mo_482209.solution], ?_⟩
    intro t
    change HasDerivAt (fun x : ℝ => Real.exp ((n : ℝ) * x))
      ((n : ℝ) * Real.exp ((n : ℝ) * t)) t
    rw [mul_comm (n : ℝ) (Real.exp ((n : ℝ) * t))]
    exact (hasDerivAt_const_mul (x := t) (n : ℝ)).exp
  · intro N
    have h := (Real.summable_pow_mul_exp_neg_nat_mul N (r := 1) zero_lt_one).mul_left
      (1 - Real.exp (-1))
    apply h.congr
    intro n
    simp [mass, drift, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] <;> ring
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have h := (Real.summable_exp_nat_mul_iff.mpr (show (-1 / 2 : ℝ) < 0 by norm_num)).mul_left
      (1 - Real.exp (-1))
    apply h.congr
    intro n
    simp only [mass, drift, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · intro h
    have he (n : ℕ) : mass n * |OMA.S_mo_482209.solution n 1| = 1 - Real.exp (-1) := by
      simp [mass, OMA.S_mo_482209.solution, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    simp_rw [he] at h
    exact hp.ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
