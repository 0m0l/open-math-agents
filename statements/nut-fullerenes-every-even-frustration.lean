import Mathlib

namespace OMA.S_nut_fullerenes_every_even_frustration

/-- The labels outside the finite vertex set are unused. At each vertex
the three neighbors are listed in cyclic order, at ports 0, 1, 2. -/
structure CubicMap (V : Type) where
  vertices : Finset V
  nb : V → ℕ → V

variable {V : Type}

def darts (G : CubicMap V) : Finset (V × ℕ) :=
  G.vertices ×ˢ Finset.range 3

def dest (G : CubicMap V) (d : V × ℕ) : V := G.nb d.1 d.2

def turn (d : V × ℕ) : V × ℕ := (d.1, (d.2 + 1) % 3)

def IsSimpleCubic (G : CubicMap V) : Prop :=
  ∀ d ∈ darts G, dest G d ∈ G.vertices ∧ dest G d ≠ d.1 ∧
    (∀ j < 3, G.nb d.1 j = dest G d → j = d.2) ∧
    ∃ j < 3, G.nb (dest G d) j = d.1

/-- Connectivity is the constancy of every two-coloring constant along
edges. The two deleted labels may coincide or be outside the vertex set.
The connectedness condition with no deletion is also included explicitly. -/
def ThreeConnected (G : CubicMap V) : Prop :=
  4 ≤ G.vertices.card ∧
  ∀ (del : Finset V), del.card ≤ 2 → ∀ c : V → Bool,
    (∀ d ∈ darts G, d.1 ∉ del → dest G d ∉ del → c d.1 = c (dest G d)) →
    ∀ u ∈ G.vertices, u ∉ del → ∀ v ∈ G.vertices, v ∉ del → c u = c v

noncomputable def faceDarts {F : Type} (G : CubicMap V)
    (face : V × ℕ → F) (f : F) : Finset (V × ℕ) := by
  classical
  exact (darts G).filter fun d => face d = f

noncomputable def usedFaces {F : Type} (G : CubicMap V) (face : V × ℕ → F) : Finset F := by
  classical
  exact (darts G).image face

/-- Equal face labels require a common dart in the two forward walks.
For a permutation of a finite set this means membership in the same orbit. -/
def FaceOrbits {F : Type} (G : CubicMap V) (face : V × ℕ → F) (rev : V × ℕ → V × ℕ) : Prop :=
  ∀ d ∈ darts G, ∀ e ∈ darts G, face d = face e →
    ∃ m n : ℕ, (fun x => turn (rev x))^[m] d = (fun x => turn (rev x))^[n] e

/-- A spherical rotation system. Reversal followed by a turn preserves
the face label and each label is a single orbit. Distinct corners at any
vertex have different labels, so each facial walk is simple. The last
equality is twice Euler's formula, since each edge has two darts. -/
def IsFullerene (G : CubicMap V) : Prop :=
  IsSimpleCubic G ∧ ThreeConnected G ∧
  ∃ (F : Type) (face : V × ℕ → F) (pent : Finset F) (rev : V × ℕ → V × ℕ),
    pent.card = 12 ∧
    (∀ d ∈ darts G, rev d ∈ darts G ∧ rev (rev d) = d ∧
      (rev d).1 = dest G d ∧ face (turn (rev d)) = face d ∧
      face (turn d) ≠ face d) ∧
    (∀ f ∈ pent, (faceDarts G face f).card = 5) ∧
    (∀ f ∉ pent, (faceDarts G face f).card = 0 ∨ (faceDarts G face f).card = 6) ∧
    FaceOrbits G face rev ∧
    2 * G.vertices.card + 2 * (usedFaces G face).card = (darts G).card + 4

def InKernel (G : CubicMap V) (x : V → ℚ) : Prop :=
  ∀ v ∈ G.vertices, x (G.nb v 0) + x (G.nb v 1) + x (G.nb v 2) = 0

/-- For an integer matrix rational and real rank coincide. The full vector
and the spanning condition express that the nullspace is one-dimensional. -/
def IsNut (G : CubicMap V) : Prop :=
  2 ≤ G.vertices.card ∧
  ∃ x : V → ℚ, InKernel G x ∧ (∀ v ∈ G.vertices, x v ≠ 0) ∧
    ∀ y : V → ℚ, InKernel G y → ∃ a : ℚ, ∀ v ∈ G.vertices, y v = a * x v

/-- A list of n undirected edges covering all monochromatic edges.
Allowing repetitions and unused entries implements a bound of at most n. -/
def CanDelete (G : CubicMap V) (n : ℕ) : Prop :=
  ∃ (c : V → Bool) (e : Fin n → V × V),
    ∀ d ∈ darts G, c d.1 = c (dest G d) →
      ∃ i, e i = (d.1, dest G d) ∨ e i = (dest G d, d.1)

noncomputable def bipartiteFrustration (G : CubicMap V) : ℕ :=
  sInf {n : ℕ | CanDelete G n}

/-- For finite simple graphs, infinitely many isomorphism classes are
equivalent to unbounded orders. -/
theorem main : ∀ k : ℕ, Even k → 6 ≤ k → ∀ N : ℕ, ∃ (V : Type) (G : CubicMap V),
    N ≤ G.vertices.card ∧ IsFullerene G ∧ IsNut G ∧ bipartiteFrustration G = k := by sorry

end OMA.S_nut_fullerenes_every_even_frustration
