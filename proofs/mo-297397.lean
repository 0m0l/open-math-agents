import OMAStatements.S_mo_297397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (R := ℤ)
    (↑ArithmeticFunction.zeta) ArithmeticFunction.moebius N
  rw [ArithmeticFunction.coe_zeta_mul_moebius] at h
  have hL : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb1
      exact ArithmeticFunction.one_apply_ne hb1
    · intro h1
      simp at h1
      omega
  rw [hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Ioc] at hn
  simp [OMA.S_mo_297397.M, hn.1.ne']
