import OMAStatements.S_mo_253672

open scoped ArithmeticFunction.Moebius
open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_253672.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  · intro m n hmn
    exact isMultiplicative_moebius.map_mul_of_coprime hmn
  · intro f g hfg n hn
    rw [← Nat.sum_divisorsAntidiagonal (fun i j => μ i * g j)]
    simpa only [Int.cast_id] using
      (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hfg n hn
