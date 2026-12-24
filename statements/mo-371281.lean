import Mathlib

/-!
# MathOverflow 371281: Does there exist a complete metric space which is Rothberger (or Menger) but not Hurewicz?

Source: https://mathoverflow.net/questions/371281
Credit: @YevhenDiachenko0

The question defines, for a topological space `X`: `X` is Menger if for each sequence `(U n)` of open
covers there are finite `V n ⊆ U n` whose union over all `n` covers `X`; Hurewicz if the finite `V n`
can be chosen so that each point lies in `⋃ V n` for all but finitely many `n`; Rothberger if one can
pick a single `u n ∈ U n` for each `n` so that the `u n` cover `X`. It asks whether some complete metric
space is Rothberger (or Menger) but not Hurewicz. `main` states that such a space exists, with the
hypothesis `Rothberger X ∨ Menger X` so that one statement covers both variants of the question.
An open cover is a set of open subsets with union the whole space; all but finitely many `n` is
`∀ᶠ n in atTop`. The space is a `Type` in the lowest universe (a Menger metric space is separable, so
this loses nothing).
-/

namespace OMA.S_mo_371281

/-- `U` is an open cover of `X`: all members are open and their union is the whole space. -/
def IsOpenCover {X : Type} [TopologicalSpace X] (U : Set (Set X)) : Prop :=
  (∀ u ∈ U, IsOpen u) ∧ ⋃₀ U = Set.univ

/-- Menger: from each cover of a sequence of open covers one can take a finite subfamily so that
all the chosen sets together cover the space. -/
def Menger (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, IsOpenCover (U n)) →
    ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧ (⋃ n, ⋃₀ (V n)) = Set.univ

/-- Hurewicz: the finite subfamilies can be chosen so that every point belongs to `⋃₀ (V n)` for all
but finitely many `n`. -/
def Hurewicz (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, IsOpenCover (U n)) →
    ∃ V : ℕ → Set (Set X), (∀ n, V n ⊆ U n ∧ (V n).Finite) ∧
      ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ (V n)

/-- Rothberger: one can choose a single member `u n` of each cover so that the `u n` cover the space. -/
def Rothberger (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, IsOpenCover (U n)) →
    ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ (⋃ n, u n) = Set.univ

theorem main : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧
    (Rothberger X ∨ Menger X) ∧ ¬ Hurewicz X := by
  sorry

end OMA.S_mo_371281
