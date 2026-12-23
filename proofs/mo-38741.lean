import OMAStatements.S_mo_38741
import Mathlib

open OMA.S_mo_38741 Polynomial

private lemma equation_eq {R : Type} [CommRing R] [IsDomain R]
    (x y : (FractionRing R)ˣ) :
    cartierEquation R x = cartierEquation R y ↔ x / y ∈ regularUnits R := by
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]

theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    rw [equation_eq, div_div]
  · intro R _ _ n M hM P Q
    have h' : (P.val * M * Q.val).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P) hM)
        (Matrix.GeneralLinearGroup.det_ne_zero Q)
    refine ⟨h', (equation_eq _ _).mpr ?_⟩
    refine ⟨Matrix.GeneralLinearGroup.det P * Matrix.GeneralLinearGroup.det Q, ?_⟩
    apply eq_div_iff_mul_eq'.mpr
    apply Units.ext
    change algebraMap R (FractionRing R) (P.val.det * Q.val.det) *
      algebraMap R (FractionRing R) M.det =
      algebraMap R (FractionRing R) (P.val * M * Q.val).det
    rw [← map_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm P.val.det M.det]
  · have hid : jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp) = 1 := by
      apply Units.ext
      simp [jacobian]
    rw [hid, div_one, ne_eq, equation_eq, div_one]
    rintro ⟨u, hu⟩
    have hx : u.val = (X : ℚ[X]) := by
      apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
      exact congrArg Units.val hu
    have h := natDegree_eq_zero_of_isUnit u.isUnit
    rw [hx, natDegree_X] at h
    exact one_ne_zero h
