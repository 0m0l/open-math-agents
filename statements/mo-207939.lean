import Mathlib

/-!
# Uncountably many elliptic curves over `ℚ_p` versus countably many over `ℚ`

Source: https://mathoverflow.net/questions/207939
Claim source: comment [6] on the question body:
"There are uncountably many isomorphism classes of genus-1 smooth proper (geometrically
connected) curves over Q_p but only countably many over Q."

Conventions mapped to Mathlib:
- For any prime `p` (`[Fact p.Prime]`), isomorphism classes of elliptic curves over a field `K`
  are the orbits of `WeierstrassCurve.IsElliptic` curves in
  `Quotient (MulAction.orbitRel (WeierstrassCurve.VariableChange K) (WeierstrassCurve K))`.
- Over `ℚ`, the set of isomorphism classes of elliptic curves is countable (`Countable`).
- Over `ℚ_[p]`, the set of isomorphism classes of elliptic curves is uncountable
  (`¬ Countable`, in fact of cardinality at least `Cardinal.continuum`), so there exists an
  elliptic curve over `ℚ_[p]` that is not isomorphic — even after base change to
  `AlgebraicClosure ℚ_[p]` — to the base change of any elliptic curve over `ℚ`.

Credit: @yhay81

Note: The comment states the countability/uncountability contrast for smooth proper
geometrically connected genus-1 curves (not necessarily having a rational point); here we
formalize it for elliptic curves via Weierstrass models and the `j`-invariant (which already
suffices for the uncountability and non-descent conclusion, and for countability of elliptic
curves over `ℚ`). The broader question characterizing all proper schemes over `Spec R̂`
descending to `Spec R` is not formalized here.
-/

open WeierstrassCurve

namespace OMA.S_mo_207939

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      let isoQ := MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ)
      let isoQp := MulAction.orbitRel (VariableChange ℚ_[p]) (WeierstrassCurve ℚ_[p])
      Countable { c : Quotient isoQ // ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧ ⟦E⟧ = c } ∧
      ¬ Countable { c : Quotient isoQp // ∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧ ⟦E⟧ = c } ∧
      Cardinal.continuum ≤ Cardinal.mk
        { c : Quotient isoQp // ∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧ ⟦E⟧ = c } ∧
      (∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧
        ∀ E₀ : WeierstrassCurve ℚ, E₀.IsElliptic →
          ¬ ∃ C : VariableChange (AlgebraicClosure ℚ_[p]),
            C • (E₀.map (algebraMap ℚ (AlgebraicClosure ℚ_[p]))) =
              E.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))) := by
  sorry

end OMA.S_mo_207939
