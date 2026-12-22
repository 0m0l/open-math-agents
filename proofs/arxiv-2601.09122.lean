import OMAStatements.S_arxiv_2601_09122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin p) => |v i|), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [h1]
  have hcs : (∑ i : Fin p, |v i|) ≤ Real.sqrt p * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at this
    exact this
  have hp : (p : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt p ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  rw [hp, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hcs k
