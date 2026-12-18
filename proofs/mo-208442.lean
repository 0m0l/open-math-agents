import OMAStatements.S_mo_208442
import Mathlib.Algebra.Polynomial.Homogenize

open OMA.S_mo_208442 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_208442.main := by
  intro k _ _ d hd f hf
  set p : k[X] := MvPolynomial.aeval ![X, 1] f with hpdef
  have hfp : p.homogenize d = f := homogenize_eq_of_isHomogeneous hf rfl
  have hp : p.natDegree ≤ d := by
    rw [hpdef, f.as_sum, map_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hw := hf (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  rcases lt_or_eq_of_le hp with hlt | heq
  · refine ⟨MvPolynomial.X 1, p.homogenize (d - 1), MvPolynomial.isHomogeneous_X _ _,
      isHomogeneous_homogenize _, ?_⟩
    have h1 : (1 : k[X]).homogenize 1 = MvPolynomial.X 1 := by simp [homogenize_one]
    rw [← hfp, ← h1, ← homogenize_mul _ _ (by simp) (by omega), one_mul]
    congr 1; omega
  · have hdeg : p.degree ≠ 0 := by
      rw [degree_eq_natDegree (by rintro h; simp [h] at heq; omega)]
      exact_mod_cast (by omega : p.natDegree ≠ 0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; simp [hq] at heq; omega
    have hqd : q.natDegree ≤ d - 1 := by
      have := congrArg natDegree hq
      rw [natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C] at this
      omega
    refine ⟨(X - C a).homogenize 1, q.homogenize (d - 1), isHomogeneous_homogenize _,
      isHomogeneous_homogenize _, ?_⟩
    rw [← hfp, ← homogenize_mul _ _ (by simp) hqd, ← hq]
    congr 1; omega
