import Mathlib

/-!
# Finiteness for collapsible two-dimensional complexes

Source: https://mathoverflow.net/questions/227079

The edited question asks whether a fixed graph without boundary is the
boundary of only finitely many homeomorphism types of finite pure
collapsible two-dimensional polyhedra. We use finite triangulations and
compare their realizations by arbitrary homeomorphisms. A free edge is an
edge incident with exactly one triangle, as in the source.
-/

namespace OMA.S_mo_227079

/-- Barycentric-coordinate realization of a family of nonempty faces. -/
def Realization {n : ℕ} (faces : Set (Finset (Fin n))) : Type :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ faces, ∀ i, x i ≠ 0 → i ∈ s}

instance {n : ℕ} (faces : Set (Finset (Fin n))) :
    TopologicalSpace (Realization faces) :=
  inferInstanceAs (TopologicalSpace {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧
    (∑ i, x i) = 1 ∧ ∃ s ∈ faces, ∀ i, x i ≠ 0 → i ∈ s})

/-- A finite pure two-complex on a numbered vertex set. -/
structure TwoComplex where
  n : ℕ
  triangles : Finset (Finset (Fin n))
  nonempty : triangles.Nonempty
  card_three : ∀ t ∈ triangles, t.card = 3

def faces (K : TwoComplex) : Set (Finset (Fin K.n)) :=
  {s | s.Nonempty ∧ ∃ t ∈ K.triangles, s ⊆ t}

def boundaryEdges (K : TwoComplex) : Set (Finset (Fin K.n)) :=
  {e | e.card = 2 ∧ ∃! t, t ∈ K.triangles ∧ e ⊆ t}

def Collapse {n : ℕ} (C D : Set (Finset (Fin n))) : Prop :=
  ∃ s ∈ C, ∃ t ∈ C, s ⊆ t ∧ t.card = s.card + 1 ∧
    (∀ u ∈ C, s ⊆ u → u = s ∨ u = t) ∧ D = C \ {s, t}

def Collapsible (K : TwoComplex) : Prop :=
  ∃ v : Fin K.n, Relation.ReflTransGen Collapse (faces K) {{v}}

def graphFaces {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Finset (Fin n)) :=
  {s | (∃ v, s = {v}) ∨ ∃ u v, G.Adj u v ∧ s = {u, v}}

def SameType (K L : TwoComplex) : Prop :=
  Nonempty (Realization (faces K) ≃ₜ Realization (faces L))

/-- A fixed leafless boundary graph gives finitely many homeomorphism types. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≠ 1) →
      ∃ N : ℕ, ∀ K : Fin (N + 1) → TwoComplex,
        (∀ i, Collapsible (K i) ∧
          Nonempty (Realization (boundaryEdges (K i)) ≃ₜ Realization (graphFaces G))) →
        ∃ i j, i ≠ j ∧ SameType (K i) (K j) := by
  sorry

end OMA.S_mo_227079
