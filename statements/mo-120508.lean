import Mathlib

/-!
# Finite partitions of central sets

Source https://mathoverflow.net/questions/120508

Proximality is expressed by an intersection of the pair orbit closure with the
diagonal. In a metric system this is equivalent to approaching the diagonal
along arbitrarily late iterates. Uniform recurrence uses bounded waiting times
for each neighborhood. Natural times are used for the one-sided shift.
-/

namespace OMA.S_mo_120508

open Function Set TopologicalSpace

universe u

/-- A compact metrizable topological dynamical system. -/
structure System where
  X : Type u
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [metrizable : MetrizableSpace X]
  step : X → X
  continuous_step : Continuous step

instance (D : System) : TopologicalSpace D.X := D.topology
instance (D : System) : CompactSpace D.X := D.compact
instance (D : System) : MetrizableSpace D.X := D.metrizable

/-- Every neighborhood is revisited with uniformly bounded waiting time. -/
def UniformRec {X : Type*} [TopologicalSpace X] (T : X → X) (y : X) : Prop :=
  ∀ U : Set X, IsOpen U → y ∈ U →
    ∃ L : ℕ, ∀ m : ℕ, ∃ k ≤ L, (T^[m + k]) y ∈ U

/-- The pair orbit has a diagonal accumulation point. -/
def Proximal {X : Type*} [TopologicalSpace X] (T : X → X) (x y : X) : Prop :=
  ∃ w : X, (w, w) ∈ closure (range fun n : ℕ ↦ ((T^[n]) x, (T^[n]) y))

/-- A central set is a return-time set to a neighborhood of a uniformly
recurrent point, starting from a point proximal to it. -/
def Central (S : Set ℕ) : Prop :=
  ∃ (D : System.{u}) (x y : D.X) (U : Set D.X), IsOpen U ∧ y ∈ U ∧
    UniformRec D.step y ∧ Proximal D.step x y ∧ S = {n | (D.step^[n]) x ∈ U}

theorem main : ∀ (S : Set ℕ) (q : ℕ) (B : Fin q → Set ℕ),
    Central.{u} S → (∀ n ∈ S, ∃ j, n ∈ B j) →
    ∃ j, ∃ C ⊆ B j, Central.{u} C := by
  sorry

end OMA.S_mo_120508
