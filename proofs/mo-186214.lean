import OMAStatements.S_mo_186214
import Mathlib

open OMA.S_mo_186214 Polynomial Finset Matrix

lemma pow_nn {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ a b, 0 ≤ Q a b) :
    ∀ k i j, 0 ≤ (Q ^ k) i j
  | 0, i, j => by rw [pow_zero, one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by rw [pow_succ, mul_apply]; exact sum_nonneg fun x _ => mul_nonneg (pow_nn hQ k i x) (hQ x j)

lemma walk_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ a b, 0 ≤ Q a b) :
    ∀ k i j, Walk Q k i j ↔ 0 < (Q ^ k) i j
  | 0, i, j => by simp [Walk, one_apply]; split_ifs <;> simp_all
  | k + 1, i, j => by
    rw [Walk, pow_succ, mul_apply,
      sum_pos_iff_of_nonneg fun x _ => mul_nonneg (pow_nn hQ k i x) (hQ x j)]
    exact ⟨fun ⟨l, hl, hlj⟩ => ⟨l, mem_univ l, mul_pos ((walk_iff hQ k i l).mp hl) hlj⟩,
      fun ⟨l, _, hp⟩ => ⟨l, (walk_iff hQ k i l).mpr (pos_of_mul_pos_left hp (hQ l j)), pos_of_mul_pos_right hp (pow_nn hQ k i l)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_186214.main := by
  intro n Q hQ i j D hw hmin
  refine ⟨?_, by simpa [charpoly_natDegree_eq_dim] using
    natDegree_le_of_dvd (minpoly_dvd_charpoly Q) (charpoly_monic Q).ne_zero⟩
  by_contra! hlt
  have hmon : (minpoly ℝ Q).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral Q)
  let p : ℝ[X] := X ^ (D - (minpoly ℝ Q).natDegree) * minpoly ℝ Q
  have hpdeg : p.natDegree = D := by rw [(monic_X_pow _).natDegree_mul hmon, natDegree_X_pow]; omega
  have hsum : (aeval Q p) i j = 0 := by simp [p]
  rw [aeval_eq_sum_range, hpdeg, sum_range_succ, Matrix.add_apply, Matrix.sum_apply,
    show p.coeff D = 1 by rw [← hpdeg]; exact ((monic_X_pow _).mul hmon).coeff_natDegree, one_smul] at hsum
  have hrest : ∑ c ∈ range D, (p.coeff c • Q ^ c) i j = 0 :=
    sum_eq_zero fun c hc => by
      have hz := le_antisymm (not_lt.mp ((walk_iff hQ c i j).not.mp (hmin c (mem_range.mp hc)))) (pow_nn hQ c i j)
      simp [hz]
  linarith [hrest, (walk_iff hQ D i j).mp hw]

