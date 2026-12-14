import OMAStatements.S_mo_146444
import Mathlib

open scoped BigOperators Matrix

namespace OMA.MO146444

open OMA.S_mo_146444

private theorem power_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, 0 ≤ M i j) (m : ℕ) (i j : Fin n) : 0 ≤ (M ^ m) i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; positivity
  | succ m ih => rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h k j)

private theorem stationary_powerSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} (h : p ᵥ* M = p) (N : ℕ) (j : Fin n) :
    (∑ i, p i * powerSum M N i j) = ((N : ℝ) + 1) * p j := by
  have hp (m : ℕ) : p ᵥ* (M ^ m) = p := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]
  have hsum (m : ℕ) : (∑ i, p i * (M ^ m) i j) = p j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hp m) j
  simp only [powerSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hsum]

end OMA.MO146444

open OMA.S_mo_146444 OMA.MO146444 in
theorem OMA.solution : type_of% @OMA.S_mo_146444.main := by
  classical
  intro n hn P Q p q _ hQ _ hreach hp hq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · choose steps hsteps using hreach
    let N := ∑ ij : Fin n × Fin n, steps ij.1 ij.2
    obtain ⟨a, ha⟩ := Finite.exists_min fun ij : Fin n × Fin n => powerSum Q N ij.1 ij.2
    obtain ⟨b, hb⟩ := Finite.exists_max fun ij : Fin n × Fin n => powerSum P N ij.1 ij.2
    refine ⟨N, _, |powerSum P N b.1 b.2| + 1, ?_, by positivity, fun i j => ha (i, j),
      fun i j => (hb (i, j)).trans (by linarith [le_abs_self (powerSum P N b.1 b.2)])⟩
    exact (hsteps a.1 a.2).trans_le (Finset.single_le_sum (fun m _ => power_nonneg hQ.1 m _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.single_le_sum
        (f := fun ij : Fin n × Fin n => steps ij.1 ij.2) (by simp) (Finset.mem_univ a)))))
  · intro N c B hc hB hlow hhigh
    have hqbound (j : Fin n) : c ≤ ((N : ℝ) + 1) * q j := by
      rw [← stationary_powerSum hq.2.2 N j]
      calc
        c = ∑ i, q i * c := by rw [← Finset.sum_mul, hq.2.1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlow i j) (hq.1 i)
    have hpbound (j : Fin n) : ((N : ℝ) + 1) * p j ≤ B := by
      rw [← stationary_powerSum hp.2.2 N j]
      calc
        _ ≤ ∑ i, p i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hhigh i j) (hp.1 i)
        _ = B := by rw [← Finset.sum_mul, hp.2.1, one_mul]
    unfold divergence
    calc
      _ ≤ ∑ j, p j * Real.log (B / c) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases (hp.1 j).eq_or_lt with hz | hpp
        · simp [← hz]
        have hqp : 0 < q j := by nlinarith [hqbound j]
        rw [← Real.log_div hpp.ne' hqp.ne']
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hpp.le
        rw [div_le_div_iff₀ hqp hc]
        nlinarith [hqbound j, hpbound j]
      _ = _ := by rw [← Finset.sum_mul, hp.2.1, one_mul]
