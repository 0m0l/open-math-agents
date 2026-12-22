import Mathlib

/-!
# a little question about Heegaard splitting

Source: https://mathoverflow.net/questions/66795
Credit: @qadmium
Conventions: connected, with nonempty totally geodesic boundary as in the discussion and arXiv:math/0211425, §1. The oriented charts use a half of the hyperboloid model. Compression bodies use arXiv:0904.0485, Definitions 2.1–2.2. As in arXiv:math/9902010, p. 2, a weak reducing pair consists of disjoint compressing disks on opposite sides. A product neighborhood expresses local flatness; essentiality says the rim does not extend over a disk in the splitting surface.
-/

namespace OMA.S_mo_66795

open Set

abbrev Minkowski := Fin 4 → ℝ

def lorentz (x : Minkowski) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2

abbrev Half := {x : Minkowski // lorentz x = -1 ∧ 0 < x 0 ∧ 0 ≤ x 3}

abbrev Ball (n : ℕ) := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
abbrev Handle := unitInterval × Ball 2

def EndDisk (p : Handle) : Prop := p.1 = 0 ∨ p.1 = 1

variable {M : Type} [TopologicalSpace M]

def HyperbolicWithBoundary (B : Set M) : Prop :=
  B.Nonempty ∧
  ∃ A : Set (OpenPartialHomeomorph M Half),
    (∀ x : M, ∃ a ∈ A, x ∈ a.source) ∧
    (∀ a ∈ A, ∀ x ∈ a.source, x ∈ B ↔ (a x).val 3 = 0) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ a.source ∩ b.source,
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ a.source ∩ b.source ∧
        ∃ L : Minkowski →ₗ[ℝ] Minkowski, LinearMap.det L = 1 ∧
          (∀ v, lorentz (L v) = lorentz v) ∧
          ∀ y ∈ U, L (a y).val = (b y).val

def StartPiece (N P F : Set M) : Prop :=
  (N = ∅ ∧ ∃ e : Ball 3 → M, Topology.IsEmbedding e ∧
    P = range e ∧ F = e '' {x | ‖x.val‖ = 1}) ∨
  (N.Nonempty ∧ ∃ e : (↥N × unitInterval) → M, Topology.IsEmbedding e ∧
    (∀ x : ↥N, e (x, 0) = x.val) ∧ P = range e ∧ F = range (fun x => e (x, 1)))

def CompressionBody (B V S : Set M) : Prop :=
  IsConnected V ∧ IsClopen ((Subtype.val : ↥B → M) ⁻¹' V) ∧
  ∃ P F : Set M, StartPiece (B ∩ V) P F ∧
    ∃ (k : ℕ) (h : Fin k → Handle → M),
      (∀ i, Topology.IsEmbedding (h i)) ∧
      Pairwise (fun i j => Disjoint (range (h i)) (range (h j))) ∧
      (∀ i p, h i p ∈ P ↔ EndDisk p) ∧
      (∀ i p, EndDisk p → h i p ∈ F) ∧
      V = P ∪ (⋃ i, range (h i)) ∧
      S = (F \ (⋃ i, h i '' {p | EndDisk p ∧ ‖p.2.val‖ < 1})) ∪
        (⋃ i, h i '' {p | ‖p.2.val‖ = 1})

def CompressingDisk (B V S D : Set M) : Prop :=
  ∃ e : Handle → M, Topology.IsEmbedding e ∧ range e ⊆ V ∧ Disjoint (range e) B ∧
    (∀ p, e p ∈ S ↔ ‖p.2.val‖ = 1) ∧
    (∀ p, ¬ EndDisk p → ‖p.2.val‖ < 1 → e p ∈ interior V) ∧
    ∃ t : unitInterval, 0 < t ∧ t < 1 ∧
      D = range (fun z => e (t, z)) ∧
      ¬ ∃ f : Ball 2 → M, Continuous f ∧ range f ⊆ S ∧
        ∀ z, ‖z.val‖ = 1 → f z = e (t, z)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (B : Set M), HyperbolicWithBoundary B →
      ∃ V W S : Set M, V ∪ W = univ ∧ V ∩ W = S ∧ Disjoint S B ∧ IsConnected S ∧
        CompressionBody B V S ∧ CompressionBody B W S ∧
        ∀ D E, CompressingDisk B V S D → CompressingDisk B W S E → (D ∩ E).Nonempty := by
  sorry

end OMA.S_mo_66795
