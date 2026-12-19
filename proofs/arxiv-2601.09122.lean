import OMAStatements.S_arxiv_2601_09122

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    have habs : ∀ a : Fin k → Fin p, |∏ j : Fin k, v (a j)| = ∏ j : Fin k, |v (a j)| := by
      intro a
      exact Finset.abs_prod Finset.univ (fun j => v (a j))
    simp_rw [habs]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin p) => |v i|)]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ i : Fin p, |v i| ≤ Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun _ => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (v i))] at hsq
    rw [Real.sqrt_mul (Nat.cast_nonneg p)] at hsq
    exact hsq
  have h3 : (∑ i : Fin p, |v i|) ^ k ≤
      (Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg (v i)) h2 k
  have h4 : (Real.sqrt (p : ℝ)) ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [h1]
  calc
    (∑ i : Fin p, |v i|) ^ k ≤
        (Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k := h3
    _ = (Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k := mul_pow _ _ k
    _ = (p : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k := by rw [h4]
