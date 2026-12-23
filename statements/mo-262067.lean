import Mathlib

/-!
# Intersections between closed curves on surfaces

Source: https://mathoverflow.net/questions/262067

The question asks whether two simple closed curves on a nonorientable surface are in minimal
position if and only if they do not cobound a disk with one boundary arc from each curve.
Minimal position means that the intersection count is least among all pairs of isotopic
representatives. The statement as posted does not assume transverse intersections.

We use topological embeddings for the curves, disk and arcs, and continuous isotopies through
embeddings for the curves. The intersection count is a cardinality in `ℕ∞`, so infinite
intersections do not count as zero. The two arcs of a bigon meet exactly at their two endpoints.
A surface is Hausdorff and second countable, with plane or closed half-plane charts. We express
nonorientability by the standard characterization that it contains an open Möbius band.
-/

namespace OMA.S_mo_262067

open Set Topology

/-- The involution on the cylinder of circumference two that defines the open Möbius band. -/
def turn (p : AddCircle (2 : ℝ) × ℝ) : AddCircle (2 : ℝ) × ℝ :=
  (p.1 + ((1 : ℝ) : AddCircle (2 : ℝ)), -p.2)

/-- Identify each point of the cylinder with its image under the involution. -/
def bandRel : Setoid (AddCircle (2 : ℝ) × ℝ) :=
  have turn_twice : Function.Involutive turn := by
    intro p
    have h : ((1 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]
    exact Prod.ext (by simp [turn, add_assoc, h]) (by simp [turn])
  {
  r p q := p = q ∨ turn p = q
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (h ▸ turn_twice p)
    trans := by
      intro p q r hp hq
      rcases hp with h | h
      · exact h ▸ hq
      · rcases hq with j | j
        · exact Or.inr (h.trans j)
        · exact Or.inl ((turn_twice p).symm.trans ((congrArg turn h).trans j)) } }

abbrev OpenMobiusBand := Quotient bandRel

/-- A plane or closed half-plane neighborhood of a point. -/
def HasSurfaceChart {S : Type} [TopologicalSpace S] (x : S) : Prop :=
  (∃ (U : Set (ℝ × ℝ)) (_ : IsOpen U) (f : U → S),
    IsOpenEmbedding f ∧ x ∈ range f) ∨
  (∃ (U : Set (ℝ × Ici (0 : ℝ))) (_ : IsOpen U) (f : U → S),
    IsOpenEmbedding f ∧ x ∈ range f)

/-- A nonorientable surface contains an open Möbius band. -/
def IsNonorientableSurface (S : Type) [TopologicalSpace S] : Prop :=
  T2Space S ∧ SecondCountableTopology S ∧ (∀ x : S, HasSurfaceChart x) ∧
    ∃ f : OpenMobiusBand → S, IsOpenEmbedding f

abbrev Curve (S : Type) := Circle → S

/-- Isotopy through embedded parametrized curves. -/
def Isotopic {S : Type} [TopologicalSpace S] (a b : Curve S) : Prop :=
  ∃ F : unitInterval × Circle → S,
    Continuous F ∧ (∀ t : unitInterval, IsEmbedding (fun z => F (t, z))) ∧
    (∀ z, F (0, z) = a z) ∧ (∀ z, F (1, z) = b z)

/-- The intersection count realizes the minimum over both isotopy classes. -/
def MinimalPosition {S : Type} [TopologicalSpace S] (a b : Curve S) : Prop :=
  ∀ a' b' : Curve S, Isotopic a a' → Isotopic b b' →
    (range a ∩ range b).encard ≤ (range a' ∩ range b').encard

abbrev Disk := Metric.closedBall (0 : ℂ) 1

/-- The inclusion of the unit circle as the boundary of the closed unit disk. -/
def diskBoundary (z : Circle) : Disk :=
  ⟨z, Metric.mem_closedBall.mpr (by rw [dist_zero_right, Circle.norm_coe])⟩

/-- An embedded disk with boundary formed by an arc of each curve. -/
def CoboundBigon {S : Type} [TopologicalSpace S] (a b : Curve S) : Prop :=
  ∃ (d : Disk → S) (u v : unitInterval → S),
    IsEmbedding d ∧ IsEmbedding u ∧ IsEmbedding v ∧
    range u ⊆ range a ∧ range v ⊆ range b ∧
    u 0 = v 0 ∧ u 1 = v 1 ∧ range u ∩ range v = {u 0, u 1} ∧
    range (d ∘ diskBoundary) = range u ∪ range v

theorem main :
    ∀ (S : Type) [TopologicalSpace S], IsNonorientableSurface S →
      ∀ a b : Curve S, IsEmbedding a → IsEmbedding b →
        (MinimalPosition a b ↔ ¬ CoboundBigon a b) := by
  sorry

end OMA.S_mo_262067
