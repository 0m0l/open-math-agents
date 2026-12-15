import OMAStatements.S_mo_223687
import Mathlib.RingTheory.Polynomial.Vieta

theorem OMA.solution : type_of% @OMA.S_mo_223687.main := by
  intro R _ n
  constructor
  · have h := Multiset.prod_X_add_C_eq_sum_esymm
      ((Finset.univ : Finset (Fin n)).val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
    have hcard : Multiset.card
        ((Finset.univ : Finset (Fin n)).val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) = n := by
      simp
    have hlhs :
        (((Finset.univ : Finset (Fin n)).val.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).map
          fun r => Polynomial.X + Polynomial.C r).prod =
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) R)) := by
      rw [Multiset.map_map]
      rfl
    rw [hlhs, hcard] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.esymm_eq_multiset_esymm]
  · intro k σ
    exact MvPolynomial.esymm_isSymmetric (Fin n) R k σ
