import OMAStatements.S_mo_359226

-- Credit: @mjkang-estrella

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_359226.main := by
  intro V _ _ _ F N hN hF q hq pts hpts
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hqq : (q : ℚ) ≠ 0 := by
    have : (0 : ℚ) < q := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
    exact this.ne'
  set S : V →ₗ[ℚ] V := ∑ n ∈ range N, F ^ (n + 1) with hS
  set P : V →ₗ[ℚ] V := (1 / (N : ℚ)) • S with hP
  -- the sum is invariant under multiplication by F
  have hFS : F * S = S := by
    have h1 := sum_range_succ' (fun n => F ^ (n + 1)) N
    have h2 := sum_range_succ (fun n => F ^ (n + 1)) N
    have hg : F ^ (N + 1) = F ^ (0 + 1) := by rw [pow_succ, hF, one_mul, zero_add, pow_one]
    rw [hS, mul_sum]
    have : ∑ i ∈ range N, F * F ^ (i + 1) = ∑ i ∈ range N, F ^ (i + 1 + 1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← pow_succ']
    rw [this]
    have h3 : ∑ i ∈ range N, F ^ (i + 1 + 1) + F ^ (0 + 1)
        = ∑ i ∈ range N, F ^ (i + 1) + F ^ (0 + 1) := by
      rw [← h1, h2, hg]
    exact add_right_cancel h3
  have hproj : LinearMap.IsProj (LinearMap.ker (F - 1)) P := by
    constructor
    · intro x
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, hP,
        LinearMap.smul_apply, LinearMap.map_smul]
      congr 1
      rw [← Module.End.mul_apply, hFS]
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
      have hpow : ∀ k : ℕ, (F ^ k) x = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
      rw [hP, LinearMap.smul_apply, hS, LinearMap.sum_apply]
      simp only [hpow, sum_const, card_range]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, one_div, inv_mul_cancel₀ hNq, one_smul]
  have htr := hproj.trace
  rw [← htr, hP, map_smul, hS, map_sum, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [hpts (n + 1) (by omega)]
  field_simp
  ring
