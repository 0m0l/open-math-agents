import Mathlib.Computability.DFA
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Hyperbolicity of automatic groups without a rank-two free abelian subgroup

Source: https://mathoverflow.net/questions/82173
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the question in the post about automatic groups. An automatic group with no subgroup
isomorphic to ℤ × ℤ is word hyperbolic. Automaticity is expressed by a regular language of
representatives and regular synchronously padded right-multiplier languages.
-/

namespace OMA.S_mo_82173

/-- Evaluate a word by multiplying the images of its letters in order. -/
def wordValue {A G : Type} [Group G] (gen : A → G) (w : List A) : G :=
  (w.map gen).prod

/-- Pad the shorter of two words at the right and read them in parallel. -/
def paddedPair {A : Type} (u v : List A) : List (Option A × Option A) :=
  List.ofFn (n := max u.length v.length) fun i => (u[i.val]?, v[i.val]?)

/-- The automatic structure condition for a finite alphabet with inverse letters. -/
def IsAutomaticStructure {A G : Type} [Group G] (gen : A → G) (L : Language A) : Prop :=
  (∀ a, ∃ b, gen b = (gen a)⁻¹) ∧
  L.IsRegular ∧
  (∀ g, ∃ w ∈ L, wordValue gen w = g) ∧
  ∀ s ∈ insert (1 : G) (Set.range gen),
    Language.IsRegular {p | ∃ u ∈ L, ∃ v ∈ L,
      p = paddedPair u v ∧ wordValue gen u * s = wordValue gen v}

/-- The word distance for a symmetric generating alphabet. -/
noncomputable def wordDist {A G : Type} [Group G] (gen : A → G) (g h : G) : ℕ :=
  sInf {n | ∃ w : List A, w.length = n ∧ wordValue gen w = g⁻¹ * h}

/-- The four-point form of Gromov hyperbolicity for the word distance. -/
def WordHyperbolic {A G : Type} [Group G] (gen : A → G) : Prop :=
  ∃ δ : ℕ, ∀ a b c d : G,
    wordDist gen a b + wordDist gen c d ≤
      max (wordDist gen a c + wordDist gen b d) (wordDist gen a d + wordDist gen b c) + δ

theorem main :
    ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G) (L : Language A),
      IsAutomaticStructure gen L →
      (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
      WordHyperbolic gen := by
  sorry

end OMA.S_mo_82173
