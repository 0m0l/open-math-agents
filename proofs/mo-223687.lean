import OMAStatements.S_mo_223687
import Mathlib.RingTheory.Polynomial.Vieta

theorem OMA.solution : type_of% @OMA.S_mo_223687.main := by
  intro R _ n
  constructor
  · have h := Multiset.prod_X_add_C_eq_sum_esymm
      ((Finset.univ : Finset (Fin n)).val.map
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
    simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map,
      Finset.card_val, Finset.card_univ, Fintype.card_fin, Finset.esymm_map_val,
      MvPolynomial.esymm, Finset.prod] using h
  · intro k σ
    exact MvPolynomial.esymm_isSymmetric (Fin n) R k σ
