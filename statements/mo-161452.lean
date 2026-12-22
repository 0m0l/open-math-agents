import Mathlib

/-!
# Topological automorphisms of a compact abelian group
Source: https://mathoverflow.net/questions/161452
Credit: @dzako

On an arbitrary compact Hausdorff abelian group, give its continuous additive
automorphisms the topology of simultaneous compact-open convergence of the
forward and inverse maps. This is a Hausdorff group topology and every
automorphism preserves normalized Haar measure. On every compact metrizable
abelian group the Haar-ergodic automorphisms form a countable intersection of
open sets and are exactly the topologically transitive automorphisms. Their
density is characterized by open-set hitting under perturbations.

For arbitrary compact Hausdorff abelian groups, approximation by a family S
can be tested by forward displacement on more than half of Haar mass for
each neighborhood of zero. Take S to be the periodic automorphisms for the
approximation question, or the conjugates of h and test every f for density
of the conjugacy class of h.

For the circle, the specific group requested in the question, all four
questions have explicit answers. The automorphism group is discrete of order
two, every element is periodic, no conjugacy class is dense, and neither
automorphism is Haar ergodic. For comparison, periodic approximation already
fails for the two-torus.
-/
noncomputable section
namespace OMA.S_mo_161452
open Set MeasureTheory
variable (A : Type*) [TopologicalSpace A] [AddCommGroup A]

abbrev Aut := A ≃ₜ+ A

def graphs (f : Aut A) : C(A,A) × C(A,A) :=
  (⟨f,map_continuous f⟩, ⟨f.symm,map_continuous f.symm⟩)

instance autTopology : TopologicalSpace (Aut A) := TopologicalSpace.induced (graphs A) inferInstance
instance autGroup : Group (Aut A) where
  mul f g := g.trans f
  one := ContinuousAddEquiv.refl A
  inv := ContinuousAddEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul f := ContinuousAddEquiv.ext (fun _ => rfl)
  mul_one f := ContinuousAddEquiv.ext (fun _ => rfl)
  inv_mul_cancel f := ContinuousAddEquiv.ext f.left_inv

def transitive {A : Type*} [TopologicalSpace A] (f : A → A) : Prop :=
  ∀ U V : Set A, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V

def reflected : Aut UnitAddCircle := ⟨AddEquiv.neg _,continuous_neg,continuous_neg⟩
def periodic {A : Type*} [TopologicalSpace A] [AddCommGroup A] : Set (Aut A) :=
  {f | ∃ n : ℕ, 0 < n ∧ f^n=1}
def conjugates {A : Type*} [TopologicalSpace A] [AddCommGroup A] (f : Aut A) : Set (Aut A) :=
  range (fun g : Aut A => g*f*g⁻¹)

theorem main :
    (∀ (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A],
      T2Space (Aut A) ∧ IsTopologicalGroup (Aut A) ∧
        ∀ [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          [Measure.IsAddHaarMeasure μ] (f : Aut A), MeasurePreserving f μ μ ∧
            ∀ S : Set (Aut A), f ∈ closure S ↔ ∀ U : Set A, IsOpen U → 0 ∈ U →
              ∃ g ∈ S, 1/2 < μ.real {x | g x-f x ∈ U}) ∧
    (∀ (A : Type) [MetricSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
      [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      [Measure.IsAddHaarMeasure μ],
      (∀ f : Aut A, Ergodic f μ ↔ transitive f) ∧ IsGδ {f : Aut A | Ergodic f μ} ∧
      (Dense {f : Aut A | Ergodic f μ} ↔ ∀ U V : Set A, IsOpen U → U.Nonempty → IsOpen V →
        V.Nonempty → Dense {f : Aut A | ∃ n : ℕ, ∃ x ∈ U, (f : A → A)^[n] x ∈ V})) ∧
    DiscreteTopology (Aut UnitAddCircle) ∧ Nat.card (Aut UnitAddCircle)=2 ∧
    (∀ f : Aut UnitAddCircle, (f=1 ∨ f=reflected) ∧ f^2=1 ∧ conjugates f={f} ∧
      ¬ Dense (conjugates f) ∧ ¬ Ergodic f (volume : Measure UnitAddCircle)) ∧
    ¬ Dense (periodic (A:=UnitAddCircle × UnitAddCircle)) := by
  sorry
end OMA.S_mo_161452
end
