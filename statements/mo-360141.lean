import Mathlib

/-! # Subschemes of the affine line over a domain
Source: https://mathoverflow.net/questions/360141

Ideal-theoretic description of the relationship: the nonzero-constant saturations
of P and (f) agree, so their schematic generic-fiber closures agree. Moreover
some nonzero base function a satisfies af ∈ P; over D(a) the subscheme defined
by P is contained in V(f). If P is prime with zero contraction it equals the
contraction of (f) from the fraction field. No primality or finiteness is assumed
in the first claims. -/
namespace OMA.S_mo_360141
open Polynomial

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R]
      (P : Ideal R[X]) (f : R[X]),
      Ideal.comap C P = ⊥ →
      Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P =
        Ideal.span {f.map (algebraMap R (FractionRing R))} →
      (∀ g : R[X],
        (∃ a : R, a ≠ 0 ∧ C a * g ∈ P) ↔
        (∃ b : R, b ≠ 0 ∧ C b * g ∈ Ideal.span {f})) ∧
      (∃ a : R, a ≠ 0 ∧ C a * f ∈ P) ∧
      (P.IsPrime → P = Ideal.comap (mapRingHom (algebraMap R (FractionRing R)))
        (Ideal.span {f.map (algebraMap R (FractionRing R))})) := by sorry
end OMA.S_mo_360141
