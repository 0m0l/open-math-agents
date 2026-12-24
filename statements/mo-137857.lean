import Mathlib
namespace OMA.S_mo_137857

open MvPolynomial

namespace Lines137857

abbrev Coord (n : ℕ) := Fin (n + 1)

variable {k : Type} [Field k] {n : ℕ}

/-- All ordered Plücker coordinates, so the nonzero test is exactly rank two. -/
def minors {I R : Type} [CommRing R] (u v : I → R) (ij : I × I) : R :=
  u ij.1 * v ij.2 - u ij.2 * v ij.1

/-- The entire projective line lies on the hypersurface, tested on its cone. -/
def onX (f : MvPolynomial (Coord n) k)
    (u v : Coord n → AlgebraicClosure k) : Prop :=
  ∀ a b : AlgebraicClosure k,
    eval₂Hom (algebraMap k (AlgebraicClosure k)) (fun i => a * u i + b * v i) f = 0

def smoothForm (f : MvPolynomial (Coord n) k) : Prop :=
  f ≠ 0 ∧ f.IsHomogeneous (n - 1) ∧
  ∀ x : Coord n → AlgebraicClosure k, x ≠ 0 →
    eval₂Hom (algebraMap k (AlgebraicClosure k)) x f = 0 →
    ∃ i, eval₂Hom (algebraMap k (AlgebraicClosure k)) x (pderiv i f) ≠ 0

/-- Zariski density in the Plücker embedding. A rational line has a basis over k.
All nonzero k-scalings occur by rescaling the first vector, so over an infinite
field testing arbitrary polynomials on cone representatives is equivalent to
testing homogeneous equations on projective points. -/
def denseLines (f : MvPolynomial (Coord n) k) : Prop :=
  ∀ p : MvPolynomial (Coord n × Coord n) (AlgebraicClosure k),
    (∀ u v : Coord n → k, minors u v ≠ 0 →
      onX f (algebraMap k (AlgebraicClosure k) ∘ u)
        (algebraMap k (AlgebraicClosure k) ∘ v) →
      eval (algebraMap k (AlgebraicClosure k) ∘ minors u v) p = 0) →
    ∀ u v : Coord n → AlgebraicClosure k, minors u v ≠ 0 →
      onX f u v → eval (minors u v) p = 0

end Lines137857

open Lines137857

/-- MO 137857 asks for existence, with no lower bound on the degree beyond
positive degree. The ambient dimension is part of the witness. -/
theorem main : ∀ (k : Type) [Field k] [NumberField k],
    ∃ n : ℕ, 2 ≤ n ∧ ∃ f : MvPolynomial (Coord n) k, smoothForm f ∧ denseLines f := by sorry

end OMA.S_mo_137857
