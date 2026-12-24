import Mathlib

/-!
# Martin's Axiom implies `2^κ = 2^ℵ₀` for all infinite cardinals `κ < 2^ℵ₀`

Source: https://mathoverflow.net/questions/435668

In the discussion of forcing Martin's Axiom without cardinal arithmetic assumptions, both the
question and the top-voted comment rely on the fundamental consequence of Martin's Axiom (due to
Martin and Solovay via almost disjoint coding): under Martin's Axiom, `2^λ = 2^ℵ₀` for every
infinite cardinal `λ < 2^ℵ₀`.
-/

namespace OMA.S_mo_435668

/-- A partial order satisfies the countable chain condition (c.c.c.) if every antichain
of pairwise incompatible elements is countable. -/
def IsCCC (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ∃ z : P, z ≤ x ∧ z ≤ y) → A.Countable

/-- A subset `D` of a partial order `P` is dense if every element has a lower bound in `D`. -/
def IsDense {P : Type} [PartialOrder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

/-- A filter on a partial order `P` is a nonempty, downward-directed, upward-closed subset. -/
def IsFilter {P : Type} [PartialOrder P] (G : Set P) : Prop :=
  G.Nonempty ∧
    (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
    (∀ p ∈ G, ∀ q : P, p ≤ q → q ∈ G)

/-- Martin's Axiom: for every c.c.c. partial order `P` and every family of fewer than
`2^ℵ₀` dense subsets of `P`, there exists a filter meeting every dense set in the family. -/
def MartinsAxiom : Prop :=
  ∀ (P : Type) [PartialOrder P], IsCCC P →
    ∀ (ι : Type), Cardinal.mk ι < (2 : Cardinal.{0}) ^ Cardinal.aleph0 →
      ∀ D : ι → Set P, (∀ i : ι, IsDense (D i)) →
        ∃ G : Set P, IsFilter G ∧ ∀ i : ι, (G ∩ D i).Nonempty

/-- Under Martin's Axiom, `2^κ = 2^ℵ₀` for every infinite cardinal `κ < 2^ℵ₀`. -/
theorem main :
    MartinsAxiom →
      ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → κ < (2 : Cardinal.{0}) ^ Cardinal.aleph0 →
        (2 : Cardinal.{0}) ^ κ = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
  sorry

end OMA.S_mo_435668
