import OMAStatements.S_mo_253672

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_253672.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d k => μ d * (ζ : ArithmeticFunction ℤ) k)] at h
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply] at h
      have hterm : ∀ d ∈ n.divisors,
          μ d * (((if n / d = 0 then (0 : ℕ) else 1) : ℕ) : ℤ) = μ d := by
        intro d hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
        have hdiv : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos hd_le hd_pos)
        simp [hdiv]
      rw [Finset.sum_congr rfl hterm] at h
      exact h
  · intro m n hcop
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  · intro f g hfg n hn
    have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) n hn
    simp only [Int.cast_id] at h
    rw [Nat.sum_divisorsAntidiagonal (fun d k => μ d * g k)] at h
    exact h
