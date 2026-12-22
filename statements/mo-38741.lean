import Mathlib

/-!
Source: https://mathoverflow.net/questions/38741

In Kontsevich's change-of-variables rule, the divisor on the source of a proper birational
morphism of smooth varieties is the effective Cartier divisor of the Jacobian determinant.
To compute it as the source canonical divisor minus the pullback of the target canonical
divisor, choose a nonzero rational top form on the target and pull it back to the source.
The difference is independent of this common choice. Independently chosen canonical
representatives need not give the correct difference, even for the identity of the affine line.

Formalization of the representative question in local equations: take an integral affine
open of the source on which both canonical line bundles (the target one pulled back) have
frames. Write R for its coordinate ring and K for its fraction field. A Cartier equation
is a nonzero element of K modulo multiplication by a unit of R. The matrix M of the
differential in regular frames has nonzero determinant by birationality. Its determinant
is the coefficient of the pullback map on the top exterior powers.

If a is the pulled-back coefficient of the target form in the target frame, and b is the
coefficient of the source form in the source frame, the difference has equation b / a.
The pullback of the target form in the source frame has coefficient a * det M.
The difference equals the Jacobian Cartier equation exactly when b / (a * det M) is a
regular unit on the open. This includes the compatible choice b = a * det M for every a.
Changes of regular frames preserve the Jacobian Cartier equation. Equality on all such
opens is equality of Cartier divisors. This is the divisor assertion in the question.
-/

namespace OMA.S_mo_38741

open Polynomial

/-- Regular units viewed inside the nonzero rational functions. -/
def regularUnits (R : Type) [CommRing R] [IsDomain R] :
    Subgroup (FractionRing R)ˣ :=
  (Units.map (algebraMap R (FractionRing R)).toMonoidHom).range

/-- Local equations of Cartier divisors modulo regular units. -/
def cartierEquation (R : Type) [CommRing R] [IsDomain R] :
    (FractionRing R)ˣ →* ((FractionRing R)ˣ ⧸ regularUnits R) :=
  QuotientGroup.mk' (regularUnits R)

/-- The Jacobian determinant as a nonzero rational function. -/
noncomputable def jacobian {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0) : (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R (FractionRing R) M.det)
    (fun h => hM (IsFractionRing.to_map_eq_zero_iff.mp h))

/-- The rational coordinate of the affine line over the rationals. -/
noncomputable def affineLineCoordinate : (FractionRing ℚ[X])ˣ :=
  Units.mk0 (algebraMap ℚ[X] (FractionRing ℚ[X]) X)
    (fun h => X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h))

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
        (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
        (a b : (FractionRing R)ˣ),
      cartierEquation R (b / a) = cartierEquation R (jacobian M hM) ↔
        b / (a * jacobian M hM) ∈ regularUnits R) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
        (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
        (P Q : (Matrix (Fin n) (Fin n) R)ˣ),
      ∃ h' : (P.val * M * Q.val).det ≠ 0,
        cartierEquation R (jacobian (P.val * M * Q.val) h') =
          cartierEquation R (jacobian M hM)) ∧
    cartierEquation ℚ[X] (affineLineCoordinate / 1) ≠
      cartierEquation ℚ[X]
        (jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)) := by
  sorry

end OMA.S_mo_38741
