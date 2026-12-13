import OMAStatements.S_mo_482209

namespace OMA.S_mo_482209

open Filter
open scoped Topology

theorem complete : type_of% @OMA.S_mo_482209.main := by
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp : 0 < 1 - Real.exp (-1 : ℝ) := sub_pos.mpr hlt
  refine ⟨fun n => mul_pos hp (Real.exp_pos _), ?_, ?_, ?_, ?_, ?_⟩
  · have hg := hasSum_geometric_of_lt_one (Real.exp_nonneg (-1 : ℝ)) hlt
    have hs := hg.mul_left (1 - Real.exp (-1 : ℝ))
    have hm : mass = fun n => (1 - Real.exp (-1 : ℝ)) * Real.exp (-1) ^ n := by
      funext n
      simp [mass, ← Real.exp_nat_mul]
    rw [hm]
    simpa only [mul_inv_cancel₀ hp.ne'] using hs
  · intro n
    refine ⟨continuous_const, by simp [solution], fun t => ?_⟩
    have hd : HasDerivAt (fun u : ℝ => (n : ℝ) * u) n t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    change HasDerivAt (fun u => Real.exp ((n : ℝ) * u)) ((n : ℝ) * Real.exp ((n : ℝ) * t)) t
    rw [mul_comm (n : ℝ) (Real.exp ((n : ℝ) * t))]
    exact hd.exp
  · intro N
    have hs := (Real.summable_pow_mul_exp_neg_nat_mul N (r := (1 : ℝ))
      (by norm_num)).mul_left (1 - Real.exp (-1 : ℝ))
    have he : (fun n => mass n * |drift n 1|^N) =
        fun n : ℕ => (1 - Real.exp (-1 : ℝ)) * ((n : ℝ)^N * Real.exp (-1 * (n : ℝ))) := by
      funext n
      simp [mass, drift, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), mul_assoc, mul_comm, mul_left_comm]
    rw [he]
    exact hs
  · refine ⟨1/2, by norm_num, ?_⟩
    have hs := (Real.summable_pow_mul_exp_neg_nat_mul 0 (r := (1/2 : ℝ))
      (by norm_num)).mul_left (1 - Real.exp (-1 : ℝ))
    have he : (fun n => mass n * Real.exp (1/2 * |drift n 1|)) =
        fun n : ℕ => (1 - Real.exp (-1 : ℝ)) * Real.exp (-(1/2 : ℝ) * (n : ℝ)) := by
      funext n
      simp only [mass, drift, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [he]
    simpa only [pow_zero, one_mul] using hs
  · intro h
    have he : (fun n => mass n * |solution n 1|) = fun _ => (1 - Real.exp (-1 : ℝ)) := by
      ext n
      simp [mass, solution, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    rw [he] at h
    exact hp.ne' (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds).symm

end OMA.S_mo_482209

theorem OMA.solution : type_of% @OMA.S_mo_482209.main :=
  OMA.S_mo_482209.complete
