import Mathlib

/-!
# Cartier duality and Frobenius on Witt vector schemes

Source: https://mathoverflow.net/questions/353923 (asked by user237334).
Resolution: https://mathoverflow.net/a/501859

Does precomposing a Cartier character of the p-typical Witt group with Frobenius
correspond to applying Verschiebung to its formal Witt parameter?

The opening sentence fixes the base as the field with p elements, so the pointwise
identity ranges over all commutative algebras over that field, for every prime p.
The first paragraph defines the formal Witt group by the colimit of completions of
truncated Witt schemes. Its points have nilpotent coordinates and finite support,
as in Drinfeld, Appendix A.1 (https://arxiv.org/abs/2307.06194v7).
The pairing is the one in Appendix A.3.1 cited in the answer. It evaluates the
p-typical Artin–Hasse series of the Witt product at 1, using the p-integral
exponential coefficients described on p. 9 of https://arxiv.org/abs/2410.01894v2.
Equality in the coefficient ring is equivalent to equality in the group of units.
Testing on all base algebras expresses the equality of the natural maps.

Numerical controls over F₂[t]/(t^8) and F₃[t]/(t^12) used the Teichmüller vector
of 1 + t and the formal vector (t, t², 0, …). The two pairings agreed in both
rings and differed from the value with neither operator applied. The truncated
rational exponential coefficients also agreed with the recurrence from formal
differentiation and had denominators prime to p in both checks.

Not stated here: the compatibility with the fixed-point description of the dual of
the formal multiplicative group, which the answer explains by dualizing an exact sequence.
-/

namespace OMA.S_mo_353923

open scoped BigOperators

/-- The rational series in the exponent of the Artin–Hasse exponential. -/
noncomputable def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ r ∈ Finset.range (n + 1), if p ^ r = n then (1 : ℚ) / (p ^ r : ℕ) else 0

/-- Reduce the p-integral coefficients of the Artin–Hasse exponential modulo p. -/
noncomputable def artinHasseCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  let c := PowerSeries.coeff n ((PowerSeries.exp ℚ).subst (artinHasseLog p))
  (c.num : ZMod p) / (c.den : ZMod p)

/-- Evaluation at a nilpotent argument, where only finitely many summands are nonzero. -/
noncomputable def artinHasseValue (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (t : R) : R :=
  ∑ᶠ n : ℕ, algebraMap (ZMod p) R (artinHasseCoeff p n) * t ^ n

/-- The value of the Cartier pairing on an ordinary and a formal Witt vector. -/
noncomputable def cartierPairing (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] (x y : WittVector p R) : R :=
  ∏ᶠ j : ℕ, artinHasseValue p ((x * y).coeff j)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra (ZMod p) R]
      (x y : WittVector p R),
      (∀ j : ℕ, IsNilpotent (y.coeff j)) →
      {j : ℕ | y.coeff j ≠ 0}.Finite →
      cartierPairing p (WittVector.frobenius x) y =
      cartierPairing p x (WittVector.verschiebung y) := by
  sorry

end OMA.S_mo_353923
