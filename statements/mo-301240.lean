import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Is there a model of set theory in which p < b < q?

Source: https://mathoverflow.net/questions/301240
Credit: @gawydion

We define the three cardinal characteristics of the continuum:
- `cardinalP` (`𝔭`): the least cardinality of a family of infinite subsets of `ℕ`
  with the strong finite intersection property and no pseudo-intersection;
- `cardinalB` (`𝔟`): the bounding number, the least cardinality of an unbounded
  family in `(ℕ → ℕ, ≤*)`;
- `cardinalQ` (`𝔮`): the least cardinal `κ` such that no subset `X ⊆ ℝ` of
  cardinality at least `κ` is a Q-set (every subset of `X` is `F_σ` in `X`).

The MathOverflow question asks whether `𝔭 < 𝔟 < 𝔮` holds in some model of ZFC;
here we formalize the cardinal inequality directly in Lean's ambient type theory.
-/

namespace OMA.S_mo_301240

/-- A family `F` of subsets of `ℕ` has the strong finite intersection property if
it is nonempty and every nonempty finite subfamily has infinite intersection. -/
def HasSFIP (F : Set (Set ℕ)) : Prop :=
  F.Nonempty ∧
    ∀ G : Finset (Set ℕ), G.Nonempty → (G : Set (Set ℕ)) ⊆ F → (⋂ A ∈ G, A).Infinite

/-- A family `F` of subsets of `ℕ` has a pseudo-intersection if there is an
infinite set `P ⊆ ℕ` almost contained in every `A ∈ F`. -/
def HasPseudoIntersection (F : Set (Set ℕ)) : Prop :=
  ∃ P : Set ℕ, P.Infinite ∧ ∀ A ∈ F, (P \ A).Finite

/-- The pseudo-intersection number `𝔭`. -/
noncomputable def cardinalP : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ F : Set (Set ℕ), Cardinal.mk F = κ ∧ HasSFIP F ∧ ¬ HasPseudoIntersection F}

/-- A family `F ⊆ (ℕ → ℕ)` is unbounded under eventual domination `≤*`. -/
def IsUnbounded (F : Set (ℕ → ℕ)) : Prop :=
  ¬ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in Filter.atTop, f n ≤ g n

/-- The bounding number `𝔟`. -/
noncomputable def cardinalB : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), Cardinal.mk F = κ ∧ IsUnbounded F}

/-- A subset `X ⊆ ℝ` is a Q-set if every subset of `X` is an `F_σ` set in the
subspace topology on `X`. -/
def IsQSet (X : Set ℝ) : Prop :=
  ∀ A : Set ℝ, A ⊆ X → ∃ C : ℕ → Set ℝ, (∀ n, IsClosed (C n)) ∧ A = X ∩ ⋃ n, C n

/-- The Q-set cardinal `𝔮`: the smallest cardinal `κ` such that no subset of `ℝ`
of cardinality at least `κ` is a Q-set. -/
noncomputable def cardinalQ : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∀ X : Set ℝ, κ ≤ Cardinal.mk X → ¬ IsQSet X}

/-- Does `𝔭 < 𝔟 < 𝔮` hold? -/
theorem main : cardinalP < cardinalB ∧ cardinalB < cardinalQ := by
  sorry

end OMA.S_mo_301240
