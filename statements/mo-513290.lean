import Mathlib

namespace OMA.S_mo_513290

open TopologicalSpace

variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q]

-- A representative of the germ of (x,y) ↦ (f x, F (x,y))
-- along the diagonal of M, without any embedding requirement.
structure TangentMap (M Q : Type) [TopologicalSpace M] [TopologicalSpace Q] where
  f : C(M, Q)
  U : Set (M × M)
  isOpen_U : IsOpen U
  diag : ∀ x, (x, x) ∈ U
  F : M × M → Q
  cont : ContinuousOn F U
  section_eq : ∀ x, F (x, x) = f x

-- The base map at time t is x ↦ H (t, (x,x)). Compactness of the
-- interval allows a common neighborhood after shrinking the initial germ.
def HomotopicToIso (A : TangentMap M Q) : Prop :=
  ∃ (V : Set (M × M)) (H : unitInterval × (M × M) → Q),
    IsOpen V ∧ V ⊆ A.U ∧ (∀ x, (x, x) ∈ V) ∧
    ContinuousOn H (Set.univ ×ˢ V) ∧
    (∀ p ∈ V, H (0, p) = A.F p) ∧
    -- At time one we get an isomorphism onto a neighborhood of the
    -- section in the pullback of the target tangent microbundle.
    Topology.IsOpenEmbedding (fun p : V => (p.val.1, H (1, p.val)))

-- Even in equal dimensions the unrestricted assertion fails.
theorem main : ¬ ∀ (n : ℕ) (M Q : Type) [TopologicalSpace M] [TopologicalSpace Q]
    [T2Space M] [T2Space Q] [SecondCountableTopology M] [SecondCountableTopology Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q],
    (∀ x : M, ¬ IsCompact (connectedComponent x)) →
    ∀ A : TangentMap M Q, HomotopicToIso A := by sorry

end OMA.S_mo_513290
