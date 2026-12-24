import Mathlib

/-!
# Hodge-Tate weights of an l-divisible group: when the two Barsotti-Tate definitions agree

Source: https://mathoverflow.net/questions/288839
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post compares two definitions: the representation comes from an l-divisible group
(Conrad-Diamond-Taylor), or all labelled Hodge-Tate weights are {0,1} (Gee-Liu-Savitt).
Scope: l-divisible groups and Hodge-Tate theory are outside Mathlib, so main is the combinatorial
core only. By the Hodge-Tate decomposition of Tate, the Tate module of an l-divisible group of
height h and dimension d has weight 1 with multiplicity d and weight 0 with multiplicity h - d
(cyclotomic character of weight 1); this is taken as the definition of tateWeights. main shows
that in height 2 the weights are {0,1} exactly when d = 1, at every embedding, while d = 0 (etale)
and d = 2 (multiplicative type) give {0,0} and {1,1}. So the first definition is strictly broader
unless the dimension is one at every embedding. The deep converse (weights {0,1} and crystalline
implies an l-divisible group, due to Breuil and Kisin) is not formalized.
-/

namespace OMA.S_mo_288839

/-- Hodge-Tate weights of the Tate module of an l-divisible group of height h and dimension d. -/
def tateWeights (h d : ℕ) : Multiset ℕ :=
  Multiset.replicate d 1 + Multiset.replicate (h - d) 0

theorem main :
    (∀ (ι : Type) (d : ι → ℕ), (∀ τ, d τ ≤ 2) →
      ((∀ τ, tateWeights 2 (d τ) = {0, 1}) ↔ ∀ τ, d τ = 1)) ∧
    tateWeights 2 0 = {0, 0} ∧ tateWeights 2 2 = {1, 1} ∧
    tateWeights 2 0 ≠ {0, 1} ∧ tateWeights 2 2 ≠ {0, 1} := by
  sorry

end OMA.S_mo_288839
