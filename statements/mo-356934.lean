import Mathlib

/-! Source: https://mathoverflow.net/questions/356934/colimits-of-weak-hausdorff-k-spaces

The walking parallel pair is a direct Reedy category, with degrees zero and one.
Its inverse subcategory has only identities, so it has fibrant constants. Its two
nonidentity maps are interpreted as the identity of the closed unit interval and
the map that halves a point. We give the coequalizer in compactly generated spaces
and show that the corresponding coequalizer in weak Hausdorff spaces is a point.
The latter follows since every weak Hausdorff space is T1.
-/

namespace OMA.S_mo_356934

open Topology

abbrev Interval := Set.Icc (0 : ℝ) 1

def origin : Interval := ⟨0, by constructor <;> norm_num⟩

def endpoint : Interval := ⟨1, by constructor <;> norm_num⟩

noncomputable def halve (t : Interval) : Interval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

def halvingStep (t u : Interval) : Prop := halve t = u

def halvingSetoid : Setoid Interval :=
  ⟨Relation.EqvGen halvingStep,
    ⟨Relation.EqvGen.refl, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩⟩

abbrev HalvingQuotient := Quotient halvingSetoid

def project (t : Interval) : HalvingQuotient := Quotient.mk _ t

theorem main :
    IsClosedEmbedding (id : Interval → Interval) ∧ IsClosedEmbedding halve ∧
    CompactlyGeneratedSpace HalvingQuotient ∧
    Continuous project ∧ (∀ t, project (halve t) = project t) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (f : Interval → Y), Continuous f →
      (∀ t, f (halve t) = f t) →
      ∃! g : HalvingQuotient → Y, Continuous g ∧ ∀ t, g (project t) = f t) ∧
    project origin ≠ project endpoint ∧
    (∀ (Y : Type) [TopologicalSpace Y] [T1Space Y] (f : Interval → Y), Continuous f →
      (∀ t, f (halve t) = f t) → ∀ t, f t = f origin) ∧
    ¬ T1Space HalvingQuotient := by
  sorry

end OMA.S_mo_356934
