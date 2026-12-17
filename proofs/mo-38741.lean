import OMAStatements.S_mo_38741

namespace OMA.P_mo_38741

open OMA.S_mo_38741
open Polynomial

theorem regular_unit_iff (R : Type) [CommRing R] [IsDomain R]
    (u : (FractionRing R)ˣ) :
    cartierEquation R u = 1 ↔ u ∈ regularUnits R :=
  QuotientGroup.eq_one_iff u

theorem independent_of_frames (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (P Q : (Matrix (Fin n) (Fin n) R)ˣ) :
    ∃ h' : (P.val * M * Q.val).det ≠ 0,
      cartierEquation R (jacobian (P.val * M * Q.val) h') =
        cartierEquation R (jacobian M hM) := by
  let p : Rˣ := Units.map Matrix.detMonoidHom P
  let q : Rˣ := Units.map Matrix.detMonoidHom Q
  let toFractionUnits : Rˣ →* (FractionRing R)ˣ :=
    Units.map (algebraMap R (FractionRing R)).toMonoidHom
  have h' : (P.val * M * Q.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero p.ne_zero hM) q.ne_zero
  have hJac : jacobian (P.val * M * Q.val) h' =
      toFractionUnits p * jacobian M hM * toFractionUnits q := by
    apply Units.ext
    simp [jacobian, toFractionUnits, p, q, Matrix.det_mul]
  refine ⟨h', (QuotientGroup.eq_iff_div_mem (N := regularUnits R)).2 ?_⟩
  refine ⟨p * q, ?_⟩
  change toFractionUnits (p * q) =
    jacobian (P.val * M * Q.val) h' / jacobian M hM
  rw [hJac, map_mul, mul_right_comm (toFractionUnits p), mul_div_cancel_right]

theorem affine_line_identity :
    cartierEquation ℚ[X] (affineLineCoordinate / 1) ≠
      cartierEquation ℚ[X]
        (jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)) := by
  have hOne : jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp) = 1 := by
    apply Units.ext
    simp [jacobian]
  intro h
  have hEq : cartierEquation ℚ[X] affineLineCoordinate = 1 := by
    simpa only [div_one, hOne, map_one] using h
  obtain ⟨u, hu⟩ := (regular_unit_iff ℚ[X] affineLineCoordinate).1 hEq
  have hX : (u : ℚ[X]) = X := by
    apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
    exact congrArg (fun w : (FractionRing ℚ[X])ˣ => (w : FractionRing ℚ[X])) hu
  exact not_isUnit_X (hX ▸ u.isUnit)

end OMA.P_mo_38741

open OMA.S_mo_38741 OMA.P_mo_38741 in
theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, independent_of_frames, affine_line_identity⟩
  intro R _ _ n M hM a b
  rw [← div_div]
  exact QuotientGroup.eq_iff_div_mem (N := regularUnits R)
