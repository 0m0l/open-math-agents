import Mathlib

/-!
# Explicit vertex expanders with expansion d−2−δ

Source: J.-T. Hsieh, A. Lin, S. Mohanty, R. O'Donnell and R. Y. Zhang, Explicit lossless vertex
expanders, https://arxiv.org/abs/2504.15087; https://arxiv.org/abs/2611.02963
Problem: https://lefttosolve.com/p/explicit-vertex-expanders
Credit: @nlhoahiep

Question, as the source states it: "For every δ>0 there is d0 such that for every d≥d0 there are
η∈(0,1/2) and a deterministic polynomial-time construction of an infinite family of d-regular
simple graphs Gⱼ in which every vertex set S with 1≤|S|≤η|V| has at least (d−2−δ)|S| neighbours
outside S (additive loss 2+δ, matching random graphs)."

Conventions:
* A simple graph on the vertices `0, …, n-1` is a symmetric irreflexive adjacency matrix
  `A : Fin n → Fin n → Bool`; it is `d`-regular if every row has exactly `d` entries `true`. The
  neighbours of `S` outside `S` are the vertices not in `S` adjacent to some vertex of `S`.
* An infinite family: graphs `G j` on `n j` vertices with `n` strictly increasing.
* Deterministic polynomial-time construction: one deterministic polynomial-time finite-alphabet TM2
  machine (Mathlib's `Turing.TM2ComputableInPolyTime`) that, given `n j` in unary, outputs `G j`;
  so it runs in time polynomial in the number of vertices.
* Encoding: two-bit symbols `[true, b]` (digit `b`) and `[false, true]` (end). The input is `n j`
  digits `1` and end. The output is `n j` digits `1`, end, then the `(n j)²` entries of the
  adjacency matrix row by row as digits.
* `δ` and `η` are real numbers.

`main` states the claim as the page states it. Its negation answers it too.
-/

namespace OMA.S_explicit_vertex_expanders

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- `A` is the adjacency matrix of a `d`-regular simple graph. -/
def IsRegularSimple {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
    ∀ i, (Finset.univ.filter fun j => A i j = true).card = d

/-- The neighbours of `S` outside `S`. -/
def outerBoundary {n : ℕ} (A : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, A u v = true

/-- Two-bit symbol for a digit. -/
def digit (b : Bool) : List Bool := [true, b]

/-- Unary encoding, then end. -/
def unary (m : ℕ) : List Bool := (List.replicate m true).flatMap digit ++ [false, true]

/-- A graph: its number of vertices in unary, then its adjacency matrix. -/
def encodeGraph {n : ℕ} (A : Fin n → Fin n → Bool) : List Bool :=
  unary n ++ (List.ofFn fun i => (List.ofFn (A i)).flatMap digit).flatten

/-- Explicit `d`-regular vertex expanders with expansion `d - 2 - δ` for small sets. -/
theorem main :
    ∀ δ : ℝ, 0 < δ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∃ (n : ℕ → ℕ) (G : ∀ j, Fin (n j) → Fin (n j) → Bool) (g : List Bool → List Bool),
        StrictMono n ∧ PolyTimeFun g ∧
        ∀ j, g (unary (n j)) = encodeGraph (G j) ∧ IsRegularSimple d (G j) ∧
          ∀ S : Finset (Fin (n j)), 1 ≤ S.card → (S.card : ℝ) ≤ η * n j →
            ((d : ℝ) - 2 - δ) * S.card ≤ (outerBoundary (G j) S).card := by
  sorry

end OMA.S_explicit_vertex_expanders
