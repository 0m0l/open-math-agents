import Mathlib

/-!
# Finiteness of the ribbon graph sum for fixed genus and boundary count

Source: https://mathoverflow.net/questions/366849
Credit: @kent234535

This addresses Question 2, which asks why Kontsevich's sum is finite.
The summation runs over combinatorial types indexing the metric strata,
not individual metrics. Encode each type by numbering its vertices,
edges, half-edges and boundary cycles. The permutations rotate half-edges
at the vertices and exchange the two half-edges of each edge. The boundary
cycles are the orbits of the vertex rotation composed with the exchange.

All vertex degrees are at least three. Euler's formula and the
half-edge count then bound the amount of labelled incidence data. There
are only finitely many choices of these data, so forgetting the labels
still leaves only finitely many combinatorial types. Choices of
orientations of the metric strata add at most two choices per type.
-/

namespace OMA.S_mo_366849

/-- Labelled combinatorial ribbon graphs of thickness genus g with b boundary cycles. -/
structure RibbonGraph (g b : ℕ) where
  halfEdges : ℕ
  vertices : ℕ
  edges : ℕ
  vertex : Fin halfEdges → Fin vertices
  edge : Fin halfEdges → Fin edges
  boundary : Fin halfEdges → Fin b
  rotate : Equiv.Perm (Fin halfEdges)
  exchange : Equiv.Perm (Fin halfEdges)
  degree : ∀ v, 3 ≤ Fintype.card {h // vertex h = v}
  edgeSize : ∀ e, Fintype.card {h // edge h = e} = 2
  euler : vertices + b + 2 * g = edges + 2
  boundarySurj : Function.Surjective boundary
  exchangeInvolution : ∀ h, exchange (exchange h) = h
  exchangeFree : ∀ h, exchange h ≠ h
  exchangeEdge : ∀ h, edge (exchange h) = edge h
  rotationOrbits : ∀ h k, vertex h = vertex k ↔ ∃ j : ℕ, (rotate ^ j) h = k
  boundaryOrbits : ∀ h k, boundary h = boundary k ↔
    ∃ j : ℕ, ((rotate * exchange) ^ j) h = k
  connected : ∀ h k : Fin halfEdges,
    Relation.ReflTransGen (fun x y => rotate x = y ∨ exchange x = y) h k

theorem main : ∀ g b : ℕ, Finite (RibbonGraph g b) := by
  sorry

end OMA.S_mo_366849
