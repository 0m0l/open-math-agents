import Mathlib.Init
/-!
With γ the universal **subline**, there is a sign obstruction, already on
B₁ × B₁. Work with the last-stage ruling in the first factor. Its fibres
cover the whole product. In the local frame v for the preceding line
(and v = 1 at stage one), the two standard frames for γ on a ruling
are (v,z) and (w v,1), w = 1/z. The second is z⁻¹ times the first.
The second tower has constant frame on this ruling.

We use the divisor / line bundle dictionary and Pic(ℙ¹) ≃ ℤ by c₁.
On a smooth complex projective manifold the class dual to a complex
hypersurface is the first Chern class of its divisor bundle. This
bundle has a section nonzero off the hypersurface. On each ruling the
specified sum would therefore give a bundle isomorphic to γ there.
Compute the transition and global sections directly, in algebraic
charts (GAGA on the projective line). A section has polynomial
coefficients p(z), q(w), satisfying p(z)=z⁻¹q(1/z). We encode Laurent
polynomials by coefficient functions on ℤ, allowing even infinite
support. Both chart coefficients must vanish. A proper hypersurface
cannot have this property on every ruling. The positive (1,1) equation
uses the opposite sign, i.e. dual tautological lines.
-/
namespace OMA.S_mo_257526
open Lean.Grind

def chart {K : Type} [Field K] (f : Int → K) : Prop :=
  ∀ i, i < 0 → f i = 0

def rulingSection {K : Type} [Field K] (p q : Int → K) : Prop :=
  chart p ∧ chart q ∧ ∀ i, p i = q (-1-i)

theorem main : ∀ {K : Type} [Field K],
    (∀ z w : K, z*w = 1 → ∀ v : K, (w*v, (1:K)) = (w*v, w*z)) ∧
    (∀ {S : Type} (p q : S → Int → K),
      (∀ s, rulingSection (p s) (q s)) →
      ¬ ∃ s i, p s i ≠ 0 ∨ q s i ≠ 0) := by
  sorry
end OMA.S_mo_257526
