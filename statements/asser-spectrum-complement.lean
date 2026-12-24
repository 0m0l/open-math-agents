import Mathlib

/-!
# Asser's problem: is the complement of a first-order spectrum again a spectrum?

Source: https://doi.org/10.23638/lmcs-14(2:4)2018
References:
- E. Kopczyński and T. Tan, "Regular Graphs and the Spectrum Problem", LMCS 14(2:4), 2018.
- A. Durand, N. D. Jones, J. A. Makowsky, and M. More, "Fifty years of the spectrum problem:
  survey and new results", Bulletin of Symbolic Logic 18(4), 2012.
Credit: @sbkoth

The spectrum of a first-order sentence `φ` (with equality, over a finite signature `L`, i.e.,
`Finite L.Symbols`) is the set of positive integers `n` such that `φ` has a model of
cardinality `n`. Asser's problem (1955) asks whether the complement (within the positive
integers) of every spectrum is again the spectrum of some first-order sentence over some finite
signature. By Jones–Selman (1974), this is equivalent to `NE = coNE`.

Note on universes: restricting languages and finite models to `Type 0` is lossless up to
bijection/equivalence because both signatures and models are finite.
(A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_asser_spectrum_complement

open FirstOrder FirstOrder.Language

/-- The spectrum of a first-order sentence `φ` over language `L`: the set of positive
integers `n` such that `φ` has a finite model with exactly `n` elements. -/
def Spec (L : FirstOrder.Language.{0, 0}) (φ : L.Sentence) : Set ℕ :=
  {n : ℕ | 0 < n ∧
    ∃ (M : Type) (_ : L.Structure M) (_ : Fintype M),
      Fintype.card M = n ∧ M ⊨ φ}

/-- Asser's problem (1955): for every finite-signature first-order sentence `φ`, is there a
finite-signature first-order sentence `ψ` (possibly over a different signature) whose spectrum
is the complement of `Spec L φ` within the positive integers? (A proof of either this
statement or its negation resolves the problem.) -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}), Finite L.Symbols →
      ∀ φ : L.Sentence,
        ∃ (L' : FirstOrder.Language.{0, 0}), Finite L'.Symbols ∧
          ∃ ψ : L'.Sentence,
            Spec L' ψ = {n : ℕ | 0 < n ∧ n ∉ Spec L φ} := by
  sorry

end OMA.S_asser_spectrum_complement
