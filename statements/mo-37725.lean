import Mathlib

namespace OMA.S_mo_37725
namespace MO37725

variable {n : ℕ}

/-- The vertices of S reachable from a root in S by at most t edges inside S.
Each round expands the previously computed set by one step. -/
def flood (S : Finset (Fin n)) (a : Fin n → Fin n → Bool) (r : Fin n) :
    ℕ → Finset (Fin n)
  | 0 => S.filter (fun v => v = r)
  | t + 1 =>
    let R := flood S a r t
    S.filter (fun v => v ∈ R ∨ ∃ u : Fin n, u ∈ R ∧ a u v = true)

/-- Nonempty and connected. A simple path needs at most n steps. -/
def connectedTest (S : Finset (Fin n)) (a : Fin n → Fin n → Bool) : Bool :=
  decide (∃ r : Fin n, r ∈ S ∧ flood S a r n = S)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- A tree is a nonempty connected graph with one fewer edge than vertices.
Count each induced edge once, by its smaller endpoint. The only candidate
data are the vertices, so all edges of G between them are mandatory. -/
def tree (k : ℕ) (S : Finset (Fin n)) : Bool :=
  decide (S.card = k) &&
  connectedTest S (fun u v => decide (G.Adj u v)) &&
  decide ((∑ u ∈ S, (S.filter (fun v => u < v ∧ G.Adj u v)).card) + 1 = k)

/-- An undirected Hamiltonian cycle is a connected spanning 2-regular
subgraph. Require the unique upper triangular encoding of each edge, so
rotations and the two traversal directions do not multiply the count. -/
def ham (E : Finset (Fin (n * n))) : Bool :=
  let a := fun u v : Fin n =>
    decide (finProdFinEquiv (u, v) ∈ E ∨ finProdFinEquiv (v, u) ∈ E)
  decide (∀ u v : Fin n, finProdFinEquiv (u, v) ∈ E → u < v ∧ G.Adj u v) &&
  connectedTest Finset.univ a &&
  decide (∀ u : Fin n, (Finset.univ.filter (fun v => a u v = true)).card = 2)

end MO37725
namespace Polygon

abbrev Bucket (m : ℕ) := Fin m → ZMod 2
abbrev MatrixBits (d m : ℕ) := Fin d → Bucket m

def hashBits {d m : ℕ} (a : MatrixBits d m) (s : Finset (Fin d)) : Bucket m :=
  ∑ i ∈ s, a i

abbrev Trial (d m : ℕ) := MatrixBits d m × Bucket m
abbrev Coins (d : ℕ) := (i : Fin (d+1)) → Trial d i.val

variable {d m : ℕ}

def solutions (p : Finset (Fin d) → Bool) := Finset.univ.filter (fun s => p s = true)

def cell (S : Finset (Finset (Fin d))) (r : Trial d m) :=
  S.filter (fun s => hashBits r.1 s = r.2)

/-- A bounded enumeration query. Each threshold up to the cap has a
certificate consisting of that many distinct accepted bit vectors. -/
def bounded (p : Finset (Fin d) → Bool) (r : Trial d m) (cap : ℕ) :=
  min cap (cell (solutions p) r).card

def width (d q : ℕ) := 4 * (d+1) * q^2

/-- Scale the bounded counts back up. Discard small samples except
at level zero, where all solutions are in the one bucket. -/
def estimate (p : Finset (Fin d) → Bool) (q : ℕ) (r : Coins d) : ℕ :=
  let L := width d q
  Finset.univ.sup fun i : Fin (d+1) =>
    let y := bounded p (r i) (16*L)
    if i.val = 0 ∨ 2*L ≤ y then 2^i.val * y else 0

/-- At most a quarter of uniform tapes fail relative accuracy 1/q. -/
def accurate (p : Finset (Fin d) → Bool) (q : ℕ) : Prop :=
  4 * (∑ r : Coins d, if (solutions p).card < q * |(estimate p q r : ℚ) -
      ((solutions p).card : ℚ)| then (1 : ℚ) else 0) ≤ (Fintype.card (Coins d) : ℚ)

end Polygon

open Polygon MO37725

/-- Both counting problems, on arbitrary finite simple graphs, hence also on
triangulations and on 3-connected cubic planar graphs, for unrestricted k.
The first clause specifies how to implement all bounded queries by
existential tests, without needing the total number of solutions. -/
theorem main :
    (∀ {d m : ℕ} (p : Finset (Fin d) → Bool) (r : Trial d m) (cap j : ℕ), j ≤ cap →
      (j ≤ bounded p r cap ↔ ∃ W : Finset (Finset (Fin d)), W.card = j ∧
        ∀ s ∈ W, p s = true ∧ hashBits r.1 s = r.2)) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k q : ℕ), 2 ≤ q →
      accurate (ham G) q ∧ accurate (tree G k) q := by sorry

end OMA.S_mo_37725
