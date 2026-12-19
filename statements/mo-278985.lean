import Mathlib

/-!
# Disconnecting the Lagrangian Grassmannian

Source: https://mathoverflow.net/questions/278985
Asked by unknownymous.
Credit: @evnsnclr
-/

namespace OMA.S_mo_278985

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The Grassmannian of n-dimensional subspaces of V. -/
def Grassmannian (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (n : ℕ) :=
  {L : Submodule 𝕜 V // Module.finrank 𝕜 L = n}

/-- Send an independent n-tuple to the subspace it spans. -/
def spanOfFrame (n : ℕ) (v : {v : Fin n → V // LinearIndependent 𝕜 v}) :
    Grassmannian 𝕜 V n :=
  ⟨Submodule.span 𝕜 (Set.range v.val), by
    simpa only [Fintype.card_fin] using finrank_span_eq_card v.property⟩

instance [TopologicalSpace V] (n : ℕ) : TopologicalSpace (Grassmannian 𝕜 V n) :=
  TopologicalSpace.coinduced (spanOfFrame (𝕜 := 𝕜) (V := V) n) inferInstance

/-- The isotropic n-planes, with the subspace topology of the Grassmannian. -/
def LagrangianGrassmannian (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) :=
  {L : Grassmannian 𝕜 V n // ∀ x ∈ L.val, ∀ y ∈ L.val, ω x y = 0}

instance [TopologicalSpace V] (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) :
    TopologicalSpace (LagrangianGrassmannian n ω) :=
  TopologicalSpace.induced Subtype.val inferInstance

/--
The Lagrangian subspaces transverse to a fixed half-dimensional subspace K
form a connected space.

The opening sentence is encoded by an alternating, nondegenerate bilinear
form on a finite-dimensional space of dimension 2n. The final wording leaves
the scalar field unstated. We use the real and complex interpretations via
RCLike, following the real and complex context of the earlier revision
(https://mathoverflow.net/posts/278985/revisions) and the final question about
deformation. V has its usual finite-dimensional Hausdorff vector-space
topology. The Lagrangian Grassmannian in the second sentence consists of the
isotropic n-planes, with topology inherited from the ordinary Grassmannian.
The latter has the quotient topology of independent n-tuples under the
span map. The fixed K has dimension n over the same field. The complement
of the displayed incidence locus consists of the Lagrangians with zero
intersection with K. IsConnected expresses the question about connectedness.

Controls used the standard symplectic form in dimensions 0, 2, 4 and 6.
For one K of each possible restriction rank in these dimensions, exact
rational row reduction compared the frame's symplectic Gram rank with zero
and the stacked frame rank with 2n at nine points of a graph path. Horizontal
planes gave intersection dimension n minus the restriction rank, including
examples in the incidence locus. The rational ranks agree over both fields.

Not stated here: the tentative codimension observation and the two special
cases in the update, which provide context for the general question.
-/
theorem main :
    ∀ [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
      [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
      (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) (_ : Module.finrank 𝕜 V = 2 * n)
      (_ : ω.IsAlt) (_ : ω.Nondegenerate)
      (K : Submodule 𝕜 V) (_ : Module.finrank 𝕜 K = n),
      IsConnected ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
  sorry

end OMA.S_mo_278985
