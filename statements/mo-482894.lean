import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# "Bad" valid edge contractions

Source: https://mathoverflow.net/questions/482894

An edge contraction of a finite abstract simplicial complex Γ identifies the two endpoints
of an edge e = {u, v} ∈ Γ; it is called valid if the resulting family of simplices is again
an abstract simplicial complex. The question asks whether there exists a finite geometric
simplicial complex whose image under a valid edge contraction is no longer geometric.

Since every finite abstract simplicial complex admits a geometric realization in ℝ^n
(mapping vertices to the standard basis vectors), no such example exists.
-/

namespace OMA.S_mo_482894

/-- A finite abstract simplicial complex on a finite vertex type V. -/
structure AbstractSimplicialComplex (V : Type) [Fintype V] [DecidableEq V] where
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ : Finset V, τ.Nonempty → τ ⊆ σ → τ ∈ faces

/-- A finite abstract simplicial complex is geometric if it admits a geometric realization
in some Euclidean space ℝ^d: an injective placement of vertices such that every face spans
an affinely independent simplex and the intersection of any two geometric simplices is the
geometric simplex of their intersection. -/
def IsGeometric {V : Type} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) : Prop :=
  ∃ (d : ℕ) (φ : V → (Fin d → ℝ)),
    Function.Injective φ ∧
    (∀ σ ∈ K.faces, AffineIndependent ℝ (fun v : σ => φ v.1)) ∧
    (∀ σ ∈ K.faces, ∀ τ ∈ K.faces,
      convexHull ℝ (φ '' (σ : Set V)) ∩ convexHull ℝ (φ '' (τ : Set V)) =
      convexHull ℝ (φ '' ((σ ∩ τ : Finset V) : Set V)))

/-- A valid edge contraction from K to K' contracts an edge {u, v} ∈ K via a surjection
q : V → V' identifying u and v (and injective elsewhere) whose image of faces is K'. -/
def IsValidEdgeContraction {V V' : Type} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    (K : AbstractSimplicialComplex V) (K' : AbstractSimplicialComplex V') : Prop :=
  ∃ (u v : V) (q : V → V'),
    u ≠ v ∧ ({u, v} : Finset V) ∈ K.faces ∧
    Function.Surjective q ∧
    q u = q v ∧
    (∀ a b : V, q a = q b → a = b ∨ ({a, b} : Finset V) = {u, v}) ∧
    K'.faces = K.faces.image (Finset.image q)

/-- Does there exist a finite geometric simplicial complex that is no longer geometric
after performing a valid edge contraction? -/
theorem main :
    ∃ (V V' : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype V') (_ : DecidableEq V')
      (K : AbstractSimplicialComplex V) (K' : AbstractSimplicialComplex V'),
      IsGeometric K ∧ IsValidEdgeContraction K K' ∧ ¬ IsGeometric K' := by
  sorry

end OMA.S_mo_482894
