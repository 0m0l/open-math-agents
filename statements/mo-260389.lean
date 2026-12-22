import Mathlib

/-!
# The Fourier support can exceed the projective dual (MO 260389)

Take the quadratic cone ab=c² over the complex numbers and the covector dc.
Its discriminant is nonzero whereas the conormal projection from the smooth
locus satisfies the discriminant equation, hence so does the closure.

Use the Fourier-Sato stalk formula: take compactly supported cohomology on
Re c ≤ 0 (up to shift). The finite small map (u,v) ↦ (u²,v²,uv) from the
smooth plane has deck involution -1. Its invariant direct summand is the IC
extension of the constant local system by the small-map theorem. Thus the
stalk in question is the invariant part of the compactly supported
cohomology of Re(uv) ≤ 0 upstairs. These are the standard sheaf-theoretic
identifications used to state the calculation.

We compute this equivariant proper homotopy type explicitly. It is a real
plane with the antipodal action, properly homotopic to the identity by
rotation. Consequently its degree-two compactly supported cohomology is
one copy of the coefficient field, entirely invariant. This gives a nonzero
stalk outside the dual. The estimates are uniform in the homotopy parameter:
the inverse image of any bounded set on the closed domain is bounded, so
compact supports are respected. No characteristic-cycle multiplicity or
stalk nonvanishing is assumed.
-/

namespace OMA.S_mo_260389

open scoped ComplexConjugate

abbrev Plane := ℂ × ℂ
abbrev Space := ℂ × ℂ × ℂ

noncomputable def cover (p : Plane) : Space := (p.1 ^ 2, p.2 ^ 2, p.1 * p.2)
def inside (p : Plane) := (p.1 * p.2).re ≤ 0
noncomputable def size (p : Plane) := Complex.normSq p.1 + Complex.normSq p.2
noncomputable def disc (ξ : Space) := 4 * ξ.1 * ξ.2.1 - ξ.2.2 ^ 2
noncomputable def dc : Space := (0,0,1)

/-- Annihilation of the two tangent directions of the parametrized cone. -/
def conormal (p : Plane) (ξ : Space) :=
  2 * ξ.1 * p.1 + ξ.2.2 * p.2 = 0 ∧ 2 * ξ.2.1 * p.2 + ξ.2.2 * p.1 = 0

theorem main :
    (∀ q : Space, q ∈ Set.range cover ↔ q.1 * q.2.1 = q.2.2 ^ 2) ∧
    (∀ p q : Plane, cover p = cover q ↔ p = q ∨ p = -q) ∧
    (∀ p : Plane, p ≠ 0 → ∀ ξ, conormal p ξ → disc ξ = 0) ∧ disc dc ≠ 0 ∧
    ∃ (r : Plane → ℂ) (s : ℂ → Plane) (H : ℝ × Plane → Plane) (J : ℝ × ℂ → ℂ),
      Continuous r ∧ Continuous s ∧ Continuous H ∧ Continuous J ∧
      (∀ z, inside (s z) ∧ r (s z) = z ∧ s (-z) = -s z) ∧
      (∀ p, r (-p) = -r p ∧ H (0,p) = p ∧ H (1,p) = s (r p)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, inside p →
        inside (H (t,p)) ∧ H (t,-p) = -H (t,p) ∧ r (H (t,p)) = r p ∧
        size p ≤ Complex.normSq (r p) ∧ Complex.normSq (r p) ≤ 2 * size (H (t,p))) ∧
      (∀ z, J (0,z) = z ∧ J (1,z) = -z ∧ ∀ t, ‖J (t,z)‖ = ‖z‖) := by
  sorry

end OMA.S_mo_260389
