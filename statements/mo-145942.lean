import Mathlib

/-!
# Valuations given by flags on a variety and valuations of maximal rational rank

Source: https://mathoverflow.net/questions/145942

The question asks whether, for a function field `K = k(X)` of an `n`-dimensional smooth projective
variety `X` over an algebraically closed field `k`, every valuation on `K` that is trivial on `k`
and has maximal rational rank `n` can be realized as a flag valuation on some smooth projective
`k`-variety with function field `K`.

Every flag valuation on an `n`-dimensional variety (Boucksom, Bourbaki Exposé 1059, Exemple 2.17)
takes values in `ℤ^n` equipped with the lexicographic order. Accordingly, the statement below tests
the necessary condition on `K = k(ℙ^n) = FractionRing (MvPolynomial (Fin n) k)` that every
valuation `v` on `K` trivial on `k` of rational rank `n` is equivalent (`Valuation.IsEquiv`) to a
valuation taking values in `WithZero (Multiplicative (Lex (Fin n → ℤ)))`.
-/

namespace OMA.S_mo_145942

/-- Every valuation on the rational function field `k(X_1, ..., X_n)` (the function field of
`ℙ^n_k`) that is trivial on an algebraically closed base field `k` and has maximal rational rank
`n` is equivalent to a valuation with values in the lexicographically ordered group `ℤ^n`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ), 0 < n →
      ∀ (Γ₀ : Type) [LinearOrderedCommGroupWithZero Γ₀]
        (v : Valuation (FractionRing (MvPolynomial (Fin n) k)) Γ₀),
        v.IsTrivialOn k →
        Module.rank ℤ (Additive (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom)) = n →
        ∃ w : Valuation (FractionRing (MvPolynomial (Fin n) k))
          (WithZero (Multiplicative (Lex (Fin n → ℤ)))),
          v.IsEquiv w := by
  sorry

end OMA.S_mo_145942
