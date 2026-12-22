import Mathlib

/-!
Source: https://mathoverflow.net/questions/212598/cross-sections-of-a-sphere-bundle

Question 3 asks whether, for a sphere bundle over a manifold or CW complex B and
a submanifold or subcomplex A, the space of sections fixed at the fiber basepoint
over A is homeomorphic to the space of based maps from B/A to the fiber sphere.
Both function spaces carry the compact-open topology. The prescribed fiber
basepoints are specified by a continuous section over A. If A is empty, B/A has a disjoint
basepoint. A submanifold is modeled by local affine slice charts in a manifold without boundary.
-/

namespace OMA.S_mo_212598

open Set Topology Bundle

noncomputable section

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Euc (n + 1)) 1

/-- A manifold pair with local affine slice charts for the embedded submanifold. -/
def ManifoldPair {B : Type} [TopologicalSpace B] (A : Set B) : Prop :=
  T2Space B ∧ SecondCountableTopology B ∧ ∃ d k : ℕ,
    Nonempty (ChartedSpace (Euc d) B) ∧
    ∀ x ∈ A, ∃ (e : OpenPartialHomeomorph B (Euc d)) (L : AffineSubspace ℝ (Euc d)),
      x ∈ e.source ∧ Module.finrank ℝ L.direction = k ∧
        ∀ y ∈ e.source, y ∈ A ↔ e y ∈ L

/-- A CW pair with a specified subcomplex of a CW structure on the entire base. -/
def CWPair {B : Type} [TopologicalSpace B] (A : Set B) : Prop :=
  T2Space B ∧ ∃ (c : RelCWComplex (Set.univ : Set B) ∅),
    ∃ s : @RelCWComplex.Subcomplex B _ Set.univ ∅ c, (s : Set B) = A

/-- The quotient collapses A to the distinguished point, including when A is empty. -/
noncomputable def collapse {B : Type} (A : Set B) : (B ⊕ Unit) → Option B := by
  classical
  exact Sum.elim (fun b => if b ∈ A then none else some b) (fun _ => none)

abbrev Collapsed {B : Type} (A : Set B) := Quotient (Setoid.ker (collapse A))

def base {B : Type} (A : Set B) : Collapsed A := Quotient.mk _ (.inr ())

variable {B E F : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]

abbrev Sections (p : E → B) (A : Set B) (a : C(A, E)) :=
  {s : C(B, E) // (∀ b, p (s b) = b) ∧ ∀ x : A, s x = a x}

abbrev BasedMaps (A : Set B) (z : F) :=
  {g : C(Collapsed A, F) // g (base A) = z}

theorem main : ∀ (n : ℕ) (B E : Type) [TopologicalSpace B] [TopologicalSpace E]
    (A : Set B) (p : E → B) (a : C(A, E)) (z : Sphere n),
    (ManifoldPair A ∨ CWPair A) →
    (∀ b : B, ∃ t : Trivialization (Sphere n) p, b ∈ t.baseSet) →
    (∀ x : A, p (a x) = x) →
    Nonempty (Sections p A a ≃ₜ BasedMaps A z) := by
  sorry

end

end OMA.S_mo_212598
