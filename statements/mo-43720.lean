import Mathlib

/-!
# NP-completeness of Dominating Set on planar bipartite graphs of maximum degree 3

Source: https://mathoverflow.net/questions/43720
Credit: @mjsechrest2

Question (Florent Foucaud): Is the DOMINATING SET decision problem NP-complete when restricted to
planar bipartite graphs of maximum degree at most 3?

Conventions:
* Graphs are finite simple graphs on `Fin n` represented by a symmetric irreflexive adjacency
  function `adj : Fin n → Fin n → Bool`.
* `IsBipartite G` means `G` is 2-colorable (`∃ c : Fin n → Bool, ∀ u v, G.adj u v = true → c u ≠ c v`).
* `MaxDegreeLe3 G` means every vertex has at most 3 neighbors.
* `IsPlanar G` is stated via Fáry's theorem (equivalent to topological planarity for all finite
  simple graphs): there is an injective straight-line embedding `pos : Fin n → ℝ²` such that
  open straight-line segments of distinct edges are disjoint and contain no embedded vertices.
* `HasDominatingSet G k` means there is `D : Finset (Fin n)` with `D.card ≤ k` such that every
  vertex is in `D` or adjacent to some vertex in `D`.
* NP-completeness of the restricted Dominating Set problem is stated as the existence of a
  polynomial-time Karp reduction (`Turing.TM2ComputableInPolyTime`) from 3-SAT to planar bipartite
  max-degree-3 Dominating Set instances (membership in NP is immediate).
-/

namespace OMA.S_mo_43720

/-- A finite simple graph on `Fin n`. -/
structure FinGraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- `G` is bipartite (2-colorable). -/
def IsBipartite (G : FinGraph) : Prop :=
  ∃ c : Fin G.n → Bool, ∀ u v, G.adj u v = true → c u ≠ c v

/-- Every vertex of `G` has degree at most 3. -/
def MaxDegreeLe3 (G : FinGraph) : Prop :=
  ∀ v : Fin G.n, (Finset.univ.filter (fun u => G.adj v u = true)).card ≤ 3

/-- `G` is planar, characterized via Fáry's theorem by a straight-line embedding into `ℝ²`. -/
def IsPlanar (G : FinGraph) : Prop :=
  ∃ pos : Fin G.n → EuclideanSpace ℝ (Fin 2),
    Function.Injective pos ∧
    (∀ u v w : Fin G.n, G.adj u v = true → w ≠ u → w ≠ v →
      pos w ∉ segment ℝ (pos u) (pos v)) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin G.n, G.adj u₁ v₁ = true → G.adj u₂ v₂ = true →
      ({u₁, v₁} : Set (Fin G.n)) ≠ {u₂, v₂} →
      Disjoint (openSegment ℝ (pos u₁) (pos v₁)) (openSegment ℝ (pos u₂) (pos v₂)))

/-- `G` has a dominating set of size at most `k`. -/
def HasDominatingSet (G : FinGraph) (k : ℕ) : Prop :=
  ∃ D : Finset (Fin G.n), D.card ≤ k ∧
    ∀ v : Fin G.n, v ∈ D ∨ ∃ u ∈ D, G.adj u v = true

/-- A 3-CNF literal: variable index and polarity (`true` = positive, `false` = negated). -/
abbrev Lit := ℕ × Bool

/-- A 3-CNF clause: three literals. -/
abbrev Clause3 := Lit × Lit × Lit

/-- A 3-CNF formula: a list of 3-clauses. -/
abbrev Formula3 := List Clause3

/-- Satisfiability of a 3-CNF formula. -/
def IsSat3 (φ : Formula3) : Prop :=
  ∃ α : ℕ → Bool, ∀ c ∈ φ,
    (α c.1.1 = c.1.2) ∨ (α c.2.1.1 = c.2.1.2) ∨ (α c.2.2.1 = c.2.2.2)

/-- Prefix-free binary encoding of a natural number (length-delimited unary for simplicity). -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def encodeLit (l : Lit) : List Bool :=
  l.2 :: encodeNat l.1

def encodeClause3 (c : Clause3) : List Bool :=
  encodeLit c.1 ++ encodeLit c.2.1 ++ encodeLit c.2.2

def encodeFormula3 (φ : Formula3) : List Bool :=
  φ.flatMap (fun c => true :: encodeClause3 c) ++ [false]

def encodeInstance (inst : FinGraph × ℕ) : List Bool :=
  let G := inst.1
  let adjBits : List Bool :=
    (List.finRange G.n).flatMap fun u => (List.finRange G.n).map fun v => G.adj u v
  encodeNat G.n ++ encodeNat inst.2 ++ adjBits

/-- Dominating Set restricted to planar bipartite graphs of maximum degree 3 is NP-complete:
there is a polynomial-time computable reduction from 3-SAT to such instances. -/
theorem main :
    ∃ reduce : Formula3 → FinGraph × ℕ,
      Nonempty (Turing.TM2ComputableInPolyTime encodeFormula3 encodeInstance reduce) ∧
      ∀ φ : Formula3,
        let inst := reduce φ
        IsPlanar inst.1 ∧ IsBipartite inst.1 ∧ MaxDegreeLe3 inst.1 ∧
        (IsSat3 φ ↔ HasDominatingSet inst.1 inst.2) := by
  sorry

end OMA.S_mo_43720
