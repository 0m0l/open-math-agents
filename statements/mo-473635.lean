import Mathlib
/-! # Closed sets versus closed sublocales in constructive topology
https://mathoverflow.net/questions/473635 -/
namespace OMA.S_mo_473635
open TopologicalSpace
universe u
abbrev Pt (X : Type u) [TopologicalSpace X] := FrameHom (Opens X) Prop
def Through {X : Type u} [TopologicalSpace X] (j : Nucleus (Opens X)) (p : Pt X) : Prop := ∀ U, p (j U) → p U
def EvalAt {X : Type u} [TopologicalSpace X] (p : Pt X) (x : X) : Prop := ∀ U : Opens X, p U ↔ x ∈ U
def Sober {X : Type u} [TopologicalSpace X] := ∀ p : Pt X, ∃! x, EvalAt p x
def AdhClosed {X : Type u} [TopologicalSpace X] (F : Set X) := ∀ x, (∀ U : Opens X, x ∈ U → ∃ y ∈ F, y ∈ U) → x ∈ F
/-- A spatial sublocale cut out on points by a family of inequalities U ≤ !*(q U), where q takes opens to truth values. -/
def Repaired {X : Type u} [TopologicalSpace X] (j : Nucleus (Opens X)) : Prop :=
  (∀ U V : Opens X, V ≤ j U ↔ ∀ p : Pt X, Through j p → p V → p U) ∧
  ∃ q : Opens X → Prop, ∀ p : Pt X, Through j p ↔ ∀ U, p U → q U
theorem main : ∀ (X : Type u) [TopologicalSpace X], Sober (X := X) →
  ∃ e : {F : Set X // AdhClosed F} ≃ {j : Nucleus (Opens X) // Repaired j},
    ∀ F U V, V ≤ (e F).val U ↔ ∀ x ∈ F.val, x ∈ V → x ∈ U := by sorry
end OMA.S_mo_473635
