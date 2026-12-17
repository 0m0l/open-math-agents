import Mathlib
/-! # Point-free topology with σ-algebras
https://mathoverflow.net/questions/330153

The spectrum/events contravariant adjunction, in hom-set form, and its
restriction to spatial algebras and sober measurable spaces. Only the
signature of a Boolean σ-algebra is needed on the abstract side: the
construction works in particular when the Boolean and countable join laws hold.
-/
namespace OMA.S_mo_330153
universe u v
structure Ops (A : Type u) where
  zero : A
  neg : A → A
  join : (ℕ → A) → A
structure Point {A : Type u} (o : Ops A) where
  val : A → Prop
  zero : ¬ val o.zero
  neg : ∀ a, val (o.neg a) ↔ ¬ val a
  join : ∀ s, val (o.join s) ↔ ∃ n, val (s n)
def hat {A : Type u} (o : Ops A) (a : A) : Set (Point o) := {p | p.val a}
instance {A : Type u} (o : Ops A) : MeasurableSpace (Point o) := MeasurableSpace.generateFrom (Set.range (hat o))
structure Rep {A : Type u} (o : Ops A) (X : Type v) [MeasurableSpace X] where
  val : A → Set X
  meas : ∀ a, MeasurableSet (val a)
  zero : val o.zero = ∅
  neg : ∀ a, val (o.neg a) = (val a)ᶜ
  join : ∀ s, val (o.join s) = ⋃ n, val (s n)
abbrev Events (X : Type v) [MeasurableSpace X] := {s : Set X // MeasurableSet s}
def eventsOps (X : Type v) [MeasurableSpace X] : Ops (Events X) where
  zero := ⟨∅, MeasurableSet.empty⟩
  neg s := ⟨s.valᶜ, s.property.compl⟩
  join s := ⟨⋃ n, (s n).val, MeasurableSet.iUnion fun n => (s n).property⟩
def evalPt {X : Type v} [MeasurableSpace X] (x : X) : Point (eventsOps X) where
  val s := x ∈ s.val
  zero := id
  neg _ := Iff.rfl
  join _ := Set.mem_iUnion
/-- Each two-valued σ-homomorphism is evaluation at a unique point. -/
def Sober (X : Type v) [MeasurableSpace X] := Function.Bijective (evalPt (X := X))
theorem main :
    (∀ (A : Type u) (o : Ops A) (X : Type v) [MeasurableSpace X],
      ∃ e : Rep o X ≃ {f : X → Point o // Measurable f},
        ∀ h x a, ((e h).val x).val a ↔ x ∈ h.val a) ∧
    (∀ (A : Type u) (o : Ops A),
      Sober (Point o) ∧ ∀ s : Set (Point o), MeasurableSet s ↔ ∃ a, hat o a = s) ∧
    (∀ (X : Type v) [MeasurableSpace X],
      Function.Injective (hat (eventsOps X)) ∧
      (Sober X ↔ ∃ e : X ≃ᵐ Point (eventsOps X), ∀ x, e x = evalPt x)) := by sorry
end OMA.S_mo_330153
