import Mathlib

/-!
# Counting nonisomorphic weighted linear hypergraphs

Source: https://mathoverflow.net/questions/403353
Credit: @er3s56

We read the vertex weights as integers, as in the line-configuration motivation. Vertices
outside all edges are allowed. The intersection condition applied to an edge and itself
requires it to contain at least two vertices.

If there are `m` edges then double-counting incidences gives
`φ = m + ∑ x, (weight x - degree x)`. In particular `m ≤ n` and each weight is at most
`n`. Each vertex of degree at least two can be assigned a distinct pair of edges through
it. Each remaining vertex contributes at least two units of excess weight. These bounds
make the permutation fixed-point formula below a finite computation for each input.
-/

namespace OMA.S_mo_403353

open scoped BigOperators

abbrev EdgeFamily (v : ℕ) := Finset (Finset (Fin v))

structure Weighted (v : ℕ) where
  graph : Hypergraph (Fin v)
  weight : Fin v → ℕ

/-- List the edges of a mathematical hypergraph on a finite vertex type. -/
noncomputable def edges {v : ℕ} (H : Hypergraph (Fin v)) : EdgeFamily v := by
  classical
  exact Finset.univ.filter (fun e : Finset (Fin v) => (e : Set (Fin v)) ∈ H.edgeSet)

def degree {v : ℕ} (E : EdgeFamily v) (x : Fin v) : ℕ :=
  (E.filter (fun e => x ∈ e)).card

def admissible {v : ℕ} (E : EdgeFamily v) (w : Fin v → ℕ) : Prop :=
  (∀ x, max (degree E x) 3 ≤ w x) ∧
  (∀ e ∈ E, ∀ f ∈ E, 2 ≤ (e ∩ f).card ↔ e = f)

instance {v : ℕ} (E : EdgeFamily v) (w : Fin v → ℕ) : Decidable (admissible E w) := by
  unfold admissible
  infer_instance

def phi {v : ℕ} (E : EdgeFamily v) (w : Fin v → ℕ) : ℕ :=
  (∑ x, w x) - ∑ e ∈ E, (e.card - 1)

/-- A hypergraph on precisely the labeled vertices `Fin v`, with the specified invariant. -/
def Labeled (n v : ℕ) := {G : Weighted v // G.graph.vertexSet = Set.univ ∧
  admissible (edges G.graph) G.weight ∧ phi (edges G.graph) G.weight = n}

def relabel {v : ℕ} (G : Weighted v) (σ : Equiv.Perm (Fin v)) : Weighted v :=
  ⟨G.graph.image σ, fun x => G.weight (σ.symm x)⟩

/-- One object per vertex count and per orbit under weight-preserving isomorphism. -/
def Unlabeled (n : ℕ) := Σ v : ℕ, {C : Set (Weighted v) //
  ∃ G : Labeled n v, C = Set.range (relabel G.val)}

def vertexBound (n : ℕ) : ℕ := n.choose 2 + n / 2

/-- Enumerate edge tables and bounded weight vectors fixed by a given vertex permutation. -/
def fixedCount (n v : ℕ) (σ : Equiv.Perm (Fin v)) : ℕ :=
  (Finset.univ.filter (fun d : EdgeFamily v × (Fin v → Fin (n + 1)) =>
    admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n ∧
    d.1.image (fun e => e.map σ.toEmbedding) = d.1 ∧ (∀ x, d.2 (σ x) = d.2 x))).card

/-- Burnside's lemma applied separately at each possible vertex count. -/
def countFormula (n : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (vertexBound n + 1),
    (∑ σ : Equiv.Perm (Fin v), fixedCount n v σ) / v.factorial

theorem main : ∀ n : ℕ,
    (Finite (Unlabeled n) ∧ Nat.card (Unlabeled n) = countFormula n) ∧
    ∀ v : ℕ,
      (Finite (Labeled n v) ∧ Nat.card (Labeled n v) = fixedCount n v (Equiv.refl _)) ∧
      ∀ G : Labeled n v, v ≤ vertexBound n ∧ ∀ x, G.val.weight x ≤ n := by
  sorry

end OMA.S_mo_403353
