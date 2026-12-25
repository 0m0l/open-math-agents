import OMAStatements.S_mo_446503
import Mathlib

namespace OMA.P_mo_446503

open OMA.S_mo_446503

end OMA.P_mo_446503

open OMA.P_mo_446503 OMA.S_mo_446503 in
theorem OMA.solution : type_of% @OMA.S_mo_446503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n lam x h2 hlam hq1 hx
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨j, hjne, hj⟩ : ∃ j : Fin n, j ≠ i ∧ x j ≠ 0 := by
      by_contra h; push Not at h
      have hsum : ∑ r : Fin n, x r ^ 2 = x i ^ 2 :=
        Finset.sum_eq_single i (fun r _ hr => by rw [h r hr]; ring)
          (fun hni => absurd (Finset.mem_univ i) hni)
      rw [hsum] at hq1
      exact hi (eq_zero_of_pow_eq_zero (n := 2) hq1)
    refine ⟨i, j, hjne.symm, ?_⟩
    have hfac : (2 * x i) * (2 * lam j * x j) - (2 * lam i * x i) * (2 * x j) =
        4 * x i * x j * (lam j - lam i) := by ring
    rw [hfac]
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hdiff : lam j - lam i ≠ 0 := sub_ne_zero.mpr (fun e => hjne (hlam e))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hi) hj) hdiff
  · intro R _ n lam c u v
    unfold pencilDisc
    have h1 : ∏ i : Fin n, (c * u - lam i * (c * v)) = ∏ i : Fin n, (c * (u - lam i * v)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  · intro K _ n lam hlam
    refine ⟨fun u v => by rw [Matrix.det_diagonal]; rfl, fun u v => ?_, fun i j c _ h1 h2 => ?_⟩
    · unfold pencilDisc
      rw [Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, _, hi⟩; exact ⟨i, sub_eq_zero.mp hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, sub_eq_zero.mpr hi⟩
    · have hc1 : c = 1 := by simpa using h2.symm
      rw [hc1, one_mul] at h1
      exact hlam h1
  · intro R _ n g M N u v
    have hfact : u • (g.1.transpose * M * g.1) + v • (g.1.transpose * N * g.1) =
        g.1.transpose * (u • M + v • N) * g.1 := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  · intro k hk
    refine ⟨⟨?_, ?_, by omega, by norm_num, by omega⟩, by norm_num [doubleCoverGenus],
      by norm_num [doubleCoverGenus]⟩
    · unfold doubleCoverGenus; omega
    · unfold doubleCoverGenus; omega
