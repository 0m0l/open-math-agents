import Mathlib

/-!
# Genus one: a family over the j-line away from 0 and 1728

Source: https://mathoverflow.net/questions/371070
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: genus one only, on the open part of the coarse space (the j-line) where j is neither 0 nor 1728, over an algebraically closed field. The explicit Weierstrass family y^2 + (j-1728)xy = x^3 - 36(j-1728)^3 x - (j-1728)^5 is smooth there, and every elliptic curve with j-invariant j is isomorphic (by a Weierstrass change of variables) to the fibre over j. So on this locus the fibre over [C] is C itself, not C/Aut(C). Nothing is claimed at j = 0, 1728 or for genus at least two.
-/

namespace OMA.S_mo_371070

/-- The explicit Weierstrass family over the j-line. -/
def fam {k : Type} [Field k] (j : k) : WeierstrassCurve k :=
  ⟨j - 1728, 0, 0, -36 * (j - 1728) ^ 3, -(j - 1728) ^ 5⟩

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k), j ≠ 0 → j ≠ 1728 →
      (fam j).Δ ≠ 0 ∧
      ∀ (E : WeierstrassCurve k) [E.IsElliptic], E.j = j →
        ∃ C : WeierstrassCurve.VariableChange k, C • fam j = E := by
  sorry

end OMA.S_mo_371070
