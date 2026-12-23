import Mathlib

/-!
# Is each Lindelöf closed Ḡ_δ-set of a Tychonoff space functionally closed?

Source: https://mathoverflow.net/questions/243861 (Taras Banakh, CC BY-SA).
Credit: @jeremyfo

The source: a subset `F` of a topological space `X` is functionally closed if `F = f⁻¹(0)` for
some continuous map `f : X → [0,1]`. It is a Ḡ_δ-set (G_δ with a bar) if
`F = ⋂ n, U n = ⋂ n, closure (U n)` for some open sets `U n`, `n ∈ ω`. Problem: is every
Lindelöf (cosmic) Ḡ_δ-set `F` in a Tychonoff space `X` functionally closed?

`main` states the positive answer for Lindelöf sets, which is the question of the title. A
counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Tychonoff is Mathlib's `T35Space` (completely regular and T0, hence Hausdorff).
* `F` is Lindelöf as a subspace, which is what Mathlib's `IsLindelof F` expresses.
* A Ḡ_δ-set is closed, being an intersection of closed sets, so the word closed of the title
  needs no separate hypothesis.

Not stated here: the variant of the source for cosmic sets (sets with a countable network).
The source recalls that cosmic spaces are Lindelöf, so that variant is the special case of
`main` for cosmic `F`, and it could hold even if `main` fails.
-/

namespace OMA.S_mo_243861

universe u

/-- `F` is functionally closed in `X`: it is the zero set of a continuous map `X → [0,1]`. -/
def IsFunctionallyClosed {X : Type u} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ f : C(X, unitInterval), F = f ⁻¹' {0}

/-- `F` is a Ḡ_δ-set in `X`: there are open sets `U n` such that `F` is both the intersection
of the `U n` and the intersection of their closures. -/
def IsBarGδ {X : Type u} [TopologicalSpace X] (F : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ F = ⋂ n, U n ∧ F = ⋂ n, closure (U n)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X] (F : Set X),
      IsLindelof F → IsBarGδ F → IsFunctionallyClosed F := by
  sorry

end OMA.S_mo_243861
