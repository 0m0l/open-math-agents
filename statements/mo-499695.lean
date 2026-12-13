import Mathlib
/-! # About the old-fashioned way to compare cardinal characteristics
Source: https://mathoverflow.net/questions/499695

The old assertions record only whether a characteristic reaches the
continuum. An inequality gives an implication, but an implication need
not give an inequality: when k < l < c, the hereditary size properties
`|X| < l` and `|X| < k` give a counterexample. Baire space has size c.
We include the displayed domination example.
-/
namespace OMA.S_mo_499695

def Dominated (X : Set (ℕ → ℕ)) : Prop :=
  ∃ f : ℕ → ℕ, ∀ g ∈ X, {n | f n < g n}.Finite

def Old (P : Set (ℕ → ℕ) → Prop) : Prop :=
  ∀ X : Set (ℕ → ℕ), Cardinal.mk X < Cardinal.continuum → P X

noncomputable def characteristic (P : Set (ℕ → ℕ) → Prop) : Cardinal :=
  sInf {k : Cardinal | ∃ X : Set (ℕ → ℕ), ¬ P X ∧ Cardinal.mk X = k}

theorem main :
    (∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ →
      (Old P ↔ characteristic P = Cardinal.continuum)) ∧
    (∀ P Q : Set (ℕ → ℕ) → Prop, ¬ P Set.univ → ¬ Q Set.univ →
      ((Old P → Old Q) ↔
        (characteristic P < Cardinal.continuum ∨ characteristic Q = Cardinal.continuum)) ∧
      (characteristic P ≤ characteristic Q → Old P → Old Q)) ∧
    (∀ k l : Cardinal, k < l → l < Cardinal.continuum →
      ∃ P Q : Set (ℕ → ℕ) → Prop,
        (∀ X, P X ↔ Cardinal.mk X < l) ∧
        (∀ X, Q X ↔ Cardinal.mk X < k) ∧
        ¬ P Set.univ ∧ ¬ Q Set.univ ∧
        characteristic P = l ∧ characteristic Q = k ∧
        (Old P → Old Q) ∧ ¬ (characteristic P ≤ characteristic Q)) ∧
    (Old Dominated ↔ characteristic Dominated = Cardinal.continuum) := by sorry
end OMA.S_mo_499695
