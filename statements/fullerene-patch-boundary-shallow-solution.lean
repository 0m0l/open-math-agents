import Mathlib

namespace OMA.S_fullerene_patch_boundary_shallow_solution

/-- A word of twos and threes, with false coding two and true coding three.
A list chooses a starting position. The marked cycle can start anywhere. -/
abbrev Word := List Bool
abbrev Rim := List (ℕ × Bool)
abbrev Edge := ℕ × ℕ
abbrev Faces := List (List ℕ)

def names (r : Rim) : List ℕ := r.map Prod.fst
def code (r : Rim) : Word := r.map Prod.snd
def ports (r : Rim) : List ℕ := r.flatMap fun z => if z.2 then [z.1] else []

/-- The darts from x through the listed intermediate vertices to y. -/
def along (x : ℕ) : List ℕ → ℕ → List Edge
  | [], y => [(x,y)]
  | z :: l, y => (x,z) :: along z l y

def circuit : List ℕ → List Edge
  | [] => []
  | x :: l => along x l x

def sides (f : Faces) : List Edge := f.flatMap circuit

/-- Dual connectivity to the outside. Every nonempty collection of bounded
faces has an edge whose other side lies outside the collection. -/
def Exposed (f : Faces) : Prop :=
  ∀ t : Faces, t ⊆ f → t ≠ [] → ∃ e ∈ sides t, e.swap ∉ sides t

/-- A combinatorial map in face-cycle form. The list r is read with the
disk to the left. The outside orbit runs the other way. The two orientations
of each interior edge are listed in d. The face permutation advances one
step in each listed cycle. Vertex rotation is face successor after dart
reversal. Since valencies are two or three, simple faces force each vertex
rotation to be a single cycle. -/
structure MapOK (r : Rim) (i : List ℕ) (d : List Edge) (f : Faces) : Prop where
  size : 3 ≤ r.length
  vertices : (names r ++ i).Nodup
  simple : (circuit (names r) ++ (circuit (names r)).map Prod.swap ++ d).Nodup
  loopless : ∀ e ∈ d, e.1 ≠ e.2
  reverse : ∀ e ∈ d, e.swap ∈ d
  valence : (d.map Prod.fst).Perm (ports r ++ i ++ i ++ i)
  polygons : ∀ l ∈ f, l.Nodup ∧ (l.length = 5 ∨ l.length = 6)
  incidence : (sides f).Perm (circuit (names r) ++ d)
  dual : Exposed f
  euler : 2 * (i.length + f.length) = d.length + 2

abbrev Vertex (r : Rim) (i : List ℕ) := {x : ℕ // x ∈ names r ++ i}

def graph (r : Rim) (i : List ℕ) (d : List Edge) : SimpleGraph (Vertex r i) :=
  SimpleGraph.fromRel fun x y => (x.val,y.val) ∈ circuit (names r) ++ d

/-- The size lower bound is in MapOK. Preconnectedness after any
single deletion therefore always concerns a nonempty graph. -/
def NoCut {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.induce {w | w ≠ v}).Preconnected

def Realizes (s : Word) (r : Rim) (i : List ℕ) (d : List Edge) (f : Faces) : Prop :=
  code r = s ∧ MapOK r i d f ∧ NoCut (graph r i d)

def Shallow (r : Rim) (i : List ℕ) (d : List Edge) (k : ℕ) : Prop :=
  ∀ v : Vertex r i, ∃ w : Vertex r i, w.val ∈ names r ∧ (graph r i d).dist v w ≤ k

theorem main : ∀ s : Word, (∃ r i d f, Realizes s r i d f) →
    ∃ r i d f, Realizes s r i d f ∧ Shallow r i d (max (s.length - 3) 10) := by sorry

end OMA.S_fullerene_patch_boundary_shallow_solution
