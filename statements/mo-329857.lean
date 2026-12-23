import Mathlib

/-!
# Principal clusters in a Hilbert–Chow fibre over distinct nodes

Source: https://mathoverflow.net/questions/329857

The question asks whether a cluster in the fibre over `∑ i, nᵢ xᵢ`, with the `xᵢ`
distinct nodes, is a Zariski limit of clusters cut out by one equation locally at
each point of their support. We formalize the density claim on geometric fibres,
over algebraically closed fields. Each `nᵢ` is positive. The question gives no
bound `nᵢ ≥ 2`, whereas the local result in Bertin's Example 2.1 uses that bound.

A geometric cluster splits into its pieces at the distinct support points. At
each node the completed local ring is `k[[x,y]]/(xy)`. Write the local ideal as
an ideal of `k[[x,y]]` containing `xy`. The quotient has dimension `nᵢ`, and the
condition `m^nᵢ ≤ I ≤ m` expresses support at the node for this dimension.

We use the frame space of the quotients to present the fibre with its Zariski
topology. A frame identifies the quotient with `k^nᵢ`. The coordinates are the
entries of the quotient map, jointly for all the nodes. Each map factors through
the finite jet algebra modulo `m^nᵢ`, so the coordinates of arbitrary series are
linear combinations of finitely many jet coordinates. On the chart where a
chosen set of `nᵢ` columns is invertible, these matrices give the corresponding
Grassmannian chart together with an invertible change-of-basis matrix. Forgetting
the frames is the open surjection from the product of the frame bundles to the
fibre on geometric points. Density is equivalent upstairs and downstairs.
-/

namespace OMA.S_mo_329857

abbrev NodeSeries (k : Type) [Field k] := MvPowerSeries (Fin 2) k

noncomputable def origin (k : Type) [Field k] : Ideal (NodeSeries k) :=
  RingHom.ker MvPowerSeries.constantCoeff

noncomputable def nodeRelation (k : Type) [Field k] : Ideal (NodeSeries k) :=
  Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}

/-- A length-`n` cluster at a node, with a basis of its coordinate algebra. -/
structure FramedCluster (k : Type) [Field k] (n : ℕ) where
  ideal : Ideal (NodeSeries k)
  relation_le : nodeRelation k ≤ ideal
  power_le : origin k ^ n ≤ ideal
  le_origin : ideal ≤ origin k
  frame : (NodeSeries k ⧸ ideal) ≃ₗ[k] (Fin n → k)

abbrev FibreFrames (k : Type) [Field k] {r : ℕ} (n : Fin r → ℕ) :=
  (i : Fin r) → FramedCluster k (n i)

abbrev Coord (k : Type) [Field k] {r : ℕ} (n : Fin r → ℕ) :=
  (i : Fin r) × (NodeSeries k × Fin (n i))

noncomputable def coordinatePoint {k : Type} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (z : FibreFrames k n) : PrimeSpectrum (MvPolynomial (Coord k n) k) :=
  let ev := MvPolynomial.eval (R := k) fun a : Coord k n =>
    (z a.1).frame (Ideal.Quotient.mk (z a.1).ideal a.2.1) a.2.2
  ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩

noncomputable def frameTopology (k : Type) [Field k] {r : ℕ} (n : Fin r → ℕ) :
    TopologicalSpace (FibreFrames k n) :=
  TopologicalSpace.induced coordinatePoint inferInstance

def locallyPrincipal {k : Type} [Field k] {r : ℕ} {n : Fin r → ℕ}
    (z : FibreFrames k n) : Prop :=
  ∀ i, Submodule.IsPrincipal ((z i).ideal.map (Ideal.Quotient.mk (nodeRelation k)))

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (n : Fin r → ℕ),
    (∀ i, 0 < n i) →
    @Dense (FibreFrames k n) (frameTopology k n) {z | locallyPrincipal z} := by sorry

end OMA.S_mo_329857
