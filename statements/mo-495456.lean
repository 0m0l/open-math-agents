import Mathlib

open Set Topology Metric

namespace OMA.S_mo_495456

abbrev V (n : ℕ) := Fin n → ℝ
abbrev D (n : ℕ) := closedBall (0 : V n) 1
abbrev S (n : ℕ) := sphere (0 : V n) 1
abbrev I (n : ℕ) := ball (0 : V n) 1

def boundary (n : ℕ) (s : S n) : D n := ⟨s, sphere_subset_closedBall s.2⟩

/-- Trivial fibrations in Serre–Quillen Top lift against all disk boundary inclusions. -/
def BoundaryLift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (f : C(E,X)) : Prop :=
  ∀ (n : ℕ) (a : C(S n,E)) (b : C(D n,X)), (∀ x, f (a x) = b (boundary n x)) →
    ∃ g : C(D n,E), (∀ x, f (g x) = b x) ∧ ∀ x, g (boundary n x) = a x

/-- A space is cofibrant in the Serre–Quillen model structure if maps from it
lift through every trivial fibration. -/
def SerreQuillenCofibrant (E : Type) [TopologicalSpace E] : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (p : C(X,Y)),
    BoundaryLift p → ∀ f : C(E,Y), ∃ g : C(E,X), ∀ x, p (g x) = f x

/-- A cofibrant replacement is the cofibration–trivial-fibration factorization
of the map from the empty space. -/
def HasLocallyCompactCofibrantReplacement (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (E : Type) (t : TopologicalSpace E),
    letI := t
    LocallyCompactSpace E ∧ T2Space E ∧ SerreQuillenCofibrant E ∧
      ∃ p : C(E,X), BoundaryLift p

/-- Local compactness and the Hausdorff condition cannot always be achieved
by a cofibrant replacement in Serre–Quillen topological spaces.
See https://mathoverflow.net/questions/495456. -/
theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      letI := t
      ¬ HasLocallyCompactCofibrantReplacement X := by
  sorry

end OMA.S_mo_495456
