import Mathlib

/-! Source: https://mathoverflow.net/questions/234343 -/

namespace OMA.S_mo_234343

/-- A simple directed path starting in S, listed in reverse order so the
head is its destination. -/
inductive FromSource {V : Type} (edge : V → V → Prop) (S : Set V) : List V → Prop where
  | start {v : V} : v ∈ S → FromSource edge S [v]
  | extend {u v : V} {p : List V} :
    FromSource edge S (u :: p) → edge u v → v ∉ u :: p → FromSource edge S (v :: u :: p)

noncomputable def indicator {V : Type} (p : List V) : V → ℝ := by
  classical
  exact fun v => if v ∈ p then 1 else 0

/-- A class of directed graphs whose source-to-destination path indicators
span the vertex space. Every vertex is allowed as a destination, and each
can be reached by a simple path from a designated source. -/
theorem main : ∀ (V : Type) [Fintype V]
    (edge : V → V → Prop) (S : Set V),
    (∀ v : V, ∃ p : List V, FromSource edge S (v :: p)) →
    Submodule.span ℝ (indicator '' {p | FromSource edge S p}) =
      (⊤ : Submodule ℝ (V → ℝ)) := by sorry

end OMA.S_mo_234343
