import Mathlib

/-!
Source: https://mathoverflow.net/questions/323003

Question: Does projecting a flat family of affine curves from a general point
outside the fibers give a flat image over the same base?

As clarified in the comments, central projection has projective target.
We use its standard affine chart, where the first coordinate of the
direction from the center is nonzero. On the locus of centers for which
the family is entirely in this chart, the image is the scheme-theoretic
image, with coordinate algebra the range of the map on coordinate rings.

The assertion below asks for an open set of flat images whenever a
nonempty open set of centers admits this chart. It tests affine bases and
closed families, which suffice to disprove the general assertion.
Here the source ambient dimension is (n+1), with (2 le n).
-/

namespace OMA.S_mo_323003

/-- The prime ideals of the geometric family lying over a given base prime,
ordered by inclusion. This is the prime poset of the scheme fiber. -/
def FiberPrimes {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (s : PrimeSpectrum R) :=
  {q : PrimeSpectrum B // PrimeSpectrum.comap (algebraMap R B) q = s}

instance {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (s : PrimeSpectrum R) : PartialOrder (FiberPrimes (B := B) s) :=
  inferInstanceAs (PartialOrder {q : PrimeSpectrum B //
    PrimeSpectrum.comap (algebraMap R B) q = s})

/-- The pullback of affine target coordinates under projection from (p),
on the chart with denominator (z_0-p_0). -/
noncomputable def chartMap {n : ℕ} {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra ℂ B] (z : Fin (n + 1) → B) (p : Fin (n + 1) → ℂ) :
    MvPolynomial (Fin n) R →ₐ[R] B :=
  MvPolynomial.aeval fun i =>
    (z i.succ - algebraMap ℂ B (p i.succ)) *
      Ring.inverse (z 0 - algebraMap ℂ B (p 0))

/-- A flat family of affine curves has flat scheme-theoretic images for
general centers in any fixed affine chart that admits general centers. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (R B : Type) [CommRing R] [CommRing B]
      [Algebra ℂ R] [Algebra R B] [Algebra ℂ B] [IsScalarTower ℂ R B]
      (z : Fin (n + 1) → B),
    Function.Surjective (MvPolynomial.aeval (R := R) z) →
    Module.Flat R B →
    (∀ s : PrimeSpectrum R, Order.krullDim (FiberPrimes (B := B) s) = 1) →
    (∃ f : MvPolynomial (Fin (n + 1)) ℂ, f ≠ 0 ∧
      ∀ p, MvPolynomial.eval p f ≠ 0 → IsUnit (z 0 - algebraMap ℂ B (p 0))) →
    ∃ f : MvPolynomial (Fin (n + 1)) ℂ, f ≠ 0 ∧ ∀ p,
      MvPolynomial.eval p f ≠ 0 →
      IsUnit (z 0 - algebraMap ℂ B (p 0)) ∧ Module.Flat R (chartMap (R := R) z p).range := by
  sorry

end OMA.S_mo_323003
