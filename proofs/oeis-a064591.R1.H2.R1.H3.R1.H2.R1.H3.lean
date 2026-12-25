import OMAReductions.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! A064591. Recover a removed prime power. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction OMA.S_oeis_a064591

private theorem forced_power (p e m N U : ℕ) (hp : p.Prime) (he : 2 ≤ e)
    (_hm : 0 < m) (_hu : 0 < U) (hn : 0 < N)
    (eq : sigma 1 (p^e) * (N+U) = p^e*m + (p^e+1)*U) :
    N < m ∧ p ∣ N ∧ p*(m-N) < m+U ∧ p^e * (m+U-p*(m-N)) = N+p*U := by
  have low : p^e + 1 ≤ sigma 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ, add_comm]
    apply Nat.add_le_add_right
    simpa using single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 0 < e))
  have nm : N < m := by
    by_contra! bad
    linarith only [eq, Nat.mul_le_mul_right (N+U) low, Nat.mul_le_mul_left (p^e) bad, hn]
  have geom : sigma 1 (p^e) * p + 1 = sigma 1 (p^e) + p^e*p := by
    rw [sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.one_le, pow_succ] at h
    linarith only [h, congrArg (fun x => (∑ i ∈ range (e+1), p^i) * x)
      (Nat.sub_add_cancel hp.one_le)]
  have iden : p^e * (m+U) = p^e * (p*(m-N)) + (N+p*U) := by
    linarith only [congrArg (fun x => x * (N+U)) geom, eq, congrArg (fun x => x * p) eq,
      congrArg (fun x => p^e * p * x) (Nat.sub_add_cancel nm.le)]
  have force : p*(m-N) < m+U := by
    by_contra! bad
    have hh := Nat.mul_le_mul_left (p^e) bad
    omega
  have exact_eq : p^e * (m+U-p*(m-N)) = N+p*U := by
    rw [Nat.mul_sub, iden, Nat.add_sub_cancel_left]
  refine ⟨nm, (Nat.dvd_add_iff_left (dvd_mul_right p U)).mpr ?_, force, exact_eq⟩
  rw [← exact_eq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1.H3 :=
  forced_power
