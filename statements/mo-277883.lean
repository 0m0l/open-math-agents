import Mathlib

/-!
# Equal-length factorizations with a prescribed number of classes

Source: https://mathoverflow.net/questions/277883
Credit: @petepp2

Let `K` be a number field with non-trivial class group, and consider factorizations of nonzero
non-units of `𝓞_K` into irreducibles, up to order and associates. For every `m ≥ 1`, is there
`x ∈ 𝓞_K` with exactly `m` factorizations, all of the same length?

A factorization up to order and associates is a multiset of irreducible elements of
`Associates 𝓞_K` with product `[x]`. We state the positive answer.
-/

namespace OMA.S_mo_277883

open NumberField

/-- The factorizations of `x` up to order and associates. -/
def factorizations {K : Type} [Field K] [NumberField K] (x : 𝓞 K) :
    Set (Multiset (Associates (𝓞 K))) :=
  {M | (∀ a ∈ M, Irreducible a) ∧ M.prod = Associates.mk x}

/-- MathOverflow 277883: for every `m ≥ 1` some element has exactly `m` factorizations, all of
equal length. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], classNumber K ≠ 1 → ∀ m : ℕ, 1 ≤ m →
    ∃ x : 𝓞 K, x ≠ 0 ∧ ¬ IsUnit x ∧ (factorizations x).ncard = m ∧
      ∀ M ∈ factorizations x, ∀ M' ∈ factorizations x, M.card = M'.card := by
  sorry

end OMA.S_mo_277883
