import Mathlib

/- Source: https://mathoverflow.net/questions/126899
   At an isolated complex hypersurface singularity the Milnor number
   is the dimension of the local Jacobian algebra. Its bound is
   (d - 1)^n for an equation of degree d in n coordinates.
   The same statement applies to each affine chart of a projective
   hypersurface. Isolation is required at the point under consideration. -/

namespace OMA.S_mo_126899

abbrev CoordinateRing (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def pointIdeal {n : ℕ} (p : Fin n → ℂ) : Ideal (CoordinateRing n) :=
  RingHom.ker (MvPolynomial.eval p)

instance pointIdealPrime {n : ℕ} (p : Fin n → ℂ) : (pointIdeal p).IsPrime :=
  RingHom.ker_isPrime (MvPolynomial.eval p)

abbrev LocalRingAt {n : ℕ} (p : Fin n → ℂ) := Localization.AtPrime (pointIdeal p)

noncomputable def localJacobian {n : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ) :
    Ideal (LocalRingAt p) :=
  Ideal.map (algebraMap (CoordinateRing n) (LocalRingAt p))
    (Ideal.span (Set.range fun i : Fin n => MvPolynomial.pderiv i f))

noncomputable def chartEquation {n : ℕ} (F : CoordinateRing (n+1))
    (σ : Equiv.Perm (Fin (n+1))) : CoordinateRing n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 1 MvPolynomial.X)
    (MvPolynomial.rename σ F)

def milnorBound {n : ℕ} (f : CoordinateRing n) (p : Fin n → ℂ) (d : ℕ) : Prop :=
  MvPolynomial.eval p f = 0 →
  (∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
  Module.Finite ℂ (LocalRingAt p ⧸ localJacobian f p) →
    Module.finrank ℂ (LocalRingAt p ⧸ localJacobian f p) ≤ (d-1)^n

theorem main :
    (∀ (n d : ℕ) (f : CoordinateRing n) (p : Fin n → ℂ),
      0 < d → f.totalDegree ≤ d → milnorBound f p d) ∧
    (∀ (n d : ℕ) (F : CoordinateRing (n+1)) (σ : Equiv.Perm (Fin (n+1)))
      (p : Fin n → ℂ), 0 < d → F ≠ 0 → F.IsHomogeneous d →
      milnorBound (chartEquation F σ) p d) := by
  sorry

end OMA.S_mo_126899
