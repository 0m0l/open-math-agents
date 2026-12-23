import Mathlib

/-!
# Primitive Elements for Sₙ Galois Extensions

Source: https://mathoverflow.net/questions/117927
Credit: @harryxo

Given a polynomial whose splitting field has Galois group `Sₙ`, the question asks
whether two algebraic numbers in the splitting field can be found such that one has
degree `(n - 1)!` and their sum has degree `n!` and generates the extension.

Formalization notes
* The given polynomial `p` has rational coefficients, and both summands are elements
  of `p.SplittingField`. The group `Sₙ` is `Equiv.Perm (Fin n)` for positive `n`.
* Minimal polynomial degrees are over `ℚ`. We name the summand of degree `(n - 1)!`
  `α`, since the two summands can be interchanged.
* The equality with `⊤` says that adjoining the sum to `ℚ` gives the whole
  splitting field. The degree and generation conditions are stated explicitly.

A disproof would exhibit a given symmetric Galois extension with no such sum.
-/

namespace OMA.S_mo_117927

open Polynomial IntermediateField

theorem main : ∀ (n : ℕ), 0 < n → ∀ (p : ℚ[X]),
    Nonempty (p.Gal ≃* Equiv.Perm (Fin n)) →
    ∃ α β : p.SplittingField,
      (minpoly ℚ α).natDegree = (n - 1).factorial ∧
      (minpoly ℚ (α + β)).natDegree = n.factorial ∧
      ℚ⟮α + β⟯ = ⊤ := by
  sorry

end OMA.S_mo_117927
