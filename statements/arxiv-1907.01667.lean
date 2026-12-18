import Mathlib

/-!
# Vertex and triangle counts of 2-complexes whose edges lie in at least two triangles

Source: https://arxiv.org/abs/1907.01667, Lemma 3.1 (Eugenio Borghini and Elías Gabriel Minian,
"Simplicial complexity of surface groups and systolic area")

Write α_i(L) for the number of i-simplices of a finite simplicial complex L and, for an integer
k ≤ 2, put ρ(k) = ⌈(7 + √(49 - 24k)) / 2⌉. Let L be a connected 2-dimensional simplicial complex
in which every edge is a face of at least two 2-simplices, and suppose χ(L) ≤ 2. Then L has at
least ρ(χ(L)) vertices and at least 2 α_0(L) - 2 χ(L) triangles.

Modelling notes. A finite abstract simplicial complex is given by its finite set `K` of simplices,
each a nonempty finite set of vertices, closed under passing to nonempty subsets (`IsComplex`).
An i-simplex is a member of `K` with i + 1 elements. As in the paper, 2-dimensional means that
there are no simplices of dimension above 2 and at least one 2-simplex. Connectedness is
connectedness of the 1-skeleton: any two vertices are joined by a chain of edges. The Euler
characteristic `chi K` = α_0 - α_1 + α_2 is an integer, and both conclusions are stated in ℤ.
This lemma is an auxiliary counting result of the paper; none of the paper's questions or
conjectures is stated here.
-/

namespace OMA.S_arxiv_1907_01667

/-- `K` is the set of simplices of a finite abstract simplicial complex: every simplex is
nonempty and every nonempty subset of a simplex is a simplex. -/
def IsComplex {V : Type*} (K : Finset (Finset V)) : Prop :=
  (∀ s ∈ K, s.Nonempty) ∧ ∀ s ∈ K, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ K

/-- The number α_i of i-simplices of `K`, i.e. of members of `K` with i + 1 vertices. -/
def numSimplices {V : Type*} (K : Finset (Finset V)) (i : ℕ) : ℕ :=
  (K.filter (fun s => s.card = i + 1)).card

/-- The Euler characteristic α_0 - α_1 + α_2 of a complex of dimension at most 2. -/
def chi {V : Type*} (K : Finset (Finset V)) : ℤ :=
  (numSimplices K 0 : ℤ) - numSimplices K 1 + numSimplices K 2

/-- The number ρ(k) = ⌈(7 + √(49 - 24k)) / 2⌉, for an integer k ≤ 2. -/
noncomputable def rho (k : ℤ) : ℕ :=
  ⌈(7 + Real.sqrt (49 - 24 * (k : ℝ))) / 2⌉₊

theorem main : ∀ (V : Type*) [DecidableEq V] (K : Finset (Finset V)),
    IsComplex K →
    (∀ s ∈ K, s.card ≤ 3) →
    (∃ s ∈ K, s.card = 3) →
    (∀ u v : V, {u} ∈ K → {v} ∈ K → Relation.ReflTransGen (fun x y : V => {x, y} ∈ K) u v) →
    (∀ e ∈ K, e.card = 2 → 2 ≤ (K.filter (fun t => t.card = 3 ∧ e ⊆ t)).card) →
    chi K ≤ 2 →
    (rho (chi K) : ℤ) ≤ numSimplices K 0 ∧
      2 * (numSimplices K 0 : ℤ) - 2 * chi K ≤ numSimplices K 2 := by
  sorry

end OMA.S_arxiv_1907_01667
