import Mathlib

/-!
# Coherence of the completion of a formal stalk over a rank-one valuation ring

Source: https://mathoverflow.net/questions/428599
Credit: @xstreck1
-/

namespace OMA.S_mo_428599

/-- Coherence of a commutative ring via its finitely generated ideals. -/
def CoherentRing (R : Type) [CommRing R] : Prop :=
  ∀ J : Ideal R, J.FG → Module.FinitePresentation R J

/-- Take a smooth affine neighborhood Spec A of the closed point. Modulo πⁿ
the formal stalk at p is Aₚ/πⁿAₚ: on principal affine neighborhoods the
formal structure sheaf is the π-adic completion, which has the same reductions
(the coordinate rings are π-torsion free by flatness), and taking stalks
commutes with these quotients. Thus the π-adic completion asked for in the
question is precisely the π-adic completion of Aₚ. A rank-one valuation is
represented by an equivalent real-valued multiplicative valuation. -/
theorem main :
    ∀ (K : Type) [Field K] (v : Valuation K NNReal) (π : v.valuationSubring),
    0 < v (π : K) → v (π : K) < 1 →
    IsAdicComplete (Ideal.span {π}) v.valuationSubring →
    ∀ (A : Type) [CommRing A] [Algebra v.valuationSubring A]
      [Algebra.Smooth v.valuationSubring A] (p : PrimeSpectrum A),
      p.asIdeal.IsMaximal → algebraMap v.valuationSubring A π ∈ p.asIdeal →
      let R := Localization.AtPrime p.asIdeal
      let t := algebraMap A R (algebraMap v.valuationSubring A π)
      CoherentRing (AdicCompletion (Ideal.span {t}) R) := by
  sorry

end OMA.S_mo_428599
