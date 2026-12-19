import Mathlib.Data.Complex.Basic

/-!
Why the two-incoming example does not supply new points of M₀,₄.

Use the cross-ratio chart (∞, 0, 1, λ). A logarithmic differential
on the marked sphere has the form P(z) dz / (z(z-1)(z-λ)), deg P ≤ 2.
Its residues at the finite poles are P(a) divided by the product of the
other two factors there. At infinity (coordinate 1/z) the residue is
minus the quadratic coefficient. Real residues give imaginary periods
on the punctured sphere. The conditions below are the residue equations
after clearing those nonzero denominators.

For each of two fixed real residue lists the forgetful projection is
bijective onto the same entire cross-ratio chart. Thus changing the
incoming labels changes the chosen differential but loses no marked
sphere. This addresses the four-pole question, not the higher-genus
existence theorem for normalized differentials.
-/

namespace OMA.S_mo_377302

abbrev Chart := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

structure Numerator where
  a : ℂ
  b : ℂ
  c : ℂ

def eval (p : Numerator) (z : ℂ) := p.a * z ^ 2 + p.b * z + p.c

/-- Ordered residues at infinity, zero, one and the cross ratio. -/
def HasResidues (x : Chart) (p : Numerator) (u v w t : ℂ) : Prop :=
  -p.a = u ∧ p.c = v * x.val ∧ eval p 1 = w * (1 - x.val) ∧
    eval p x.val = t * x.val * (x.val - 1)

def forget (u v w t : ℂ) :
    {y : Chart × Numerator // HasResidues y.1 y.2 u v w t} → Chart :=
  fun y => y.val.1

theorem main :
    (∀ u v w t : ℂ, u + v + w + t = 0 → Function.Bijective (forget u v w t)) ∧
    Function.Bijective (forget 3 (-1) (-1) (-1)) ∧
    Function.Bijective (forget 1 1 (-1) (-1)) ∧
    (∀ x : Chart, ∃ p q : Numerator, HasResidues x p 3 (-1) (-1) (-1) ∧
      HasResidues x q 1 1 (-1) (-1) ∧ p ≠ q) := by
  sorry

end OMA.S_mo_377302
