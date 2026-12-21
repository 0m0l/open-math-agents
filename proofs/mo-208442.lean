import OMAStatements.S_mo_208442
import Mathlib

-- Problem: Geometric interpretation of Schmidt rank
-- Upstream: statements/mo-208442.lean (declaration OMA.S_mo_208442.main)
-- Credit: @taka12167

/-!
# Binary forms over an algebraically closed field split off a linear factor

Let `p = f(x, 1)`. Since `f` is homogeneous of degree `d`, `deg p ≤ d` and `f` is the degree-`d`
homogenization of `p`. If `deg p < d`, then `f = X₁ · homogenize p (d - 1)`. Otherwise `p` has a
root `a`, `p = (x - a) q`, and `f = homogenize (x - a) 1 · homogenize q (d - 1)`
(`Polynomial.homogenize_mul`).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_208442.main := by
  intro k _ _ d hd f hf
  set p : k[X] := MvPolynomial.aeval ![X, 1] f with hp
  have hfp : p.homogenize d = f := homogenize_eq_of_isHomogeneous hf rfl
  have hpd : p.natDegree ≤ d := by
    rw [hp, f.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    have hw := hf (MvPolynomial.mem_support_iff.mp hm)
    have h0 : m 0 ≤ d := by
      rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      simp
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
      pow_zero, implies_true, ← C_eq_algebraMap]
    exact (natDegree_C_mul_X_pow_le _ _).trans h0
  by_cases hlt : p.natDegree < d
  · refine ⟨homogenize 1 1, p.homogenize (d - 1), isHomogeneous_homogenize _,
      isHomogeneous_homogenize _, ?_⟩
    rw [← homogenize_mul _ _ (by simp) (by omega), one_mul, ← hfp]
    congr 1; omega
  · have hpe : p.natDegree = d := by omega
    have hdeg : p.degree ≠ 0 := by
      rw [degree_eq_natDegree (by rintro h; simp [h] at hpe; omega)]
      exact_mod_cast (by omega : p.natDegree ≠ 0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
    have hmul : (X - C a) * (p /ₘ (X - C a)) = p := mul_divByMonic_eq_iff_isRoot.mpr ha
    have hq : (p /ₘ (X - C a)).natDegree ≤ d - 1 := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]; omega
    refine ⟨(X - C a).homogenize 1, (p /ₘ (X - C a)).homogenize (d - 1),
      isHomogeneous_homogenize _, isHomogeneous_homogenize _, ?_⟩
    rw [← homogenize_mul _ _ (by simp) hq, hmul, ← hfp]
    congr 1; omega
