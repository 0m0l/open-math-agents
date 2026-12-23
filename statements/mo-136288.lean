import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Finite depth from growth of the standard invariant
Source: https://mathoverflow.net/questions/136288/can-you-tell-if-a-subfactor-is-finite-depth-by-the-growth-rate-of-the-standard-i
Credit: @Cameron-Lyons

We use the principal graph description of the Bratteli diagram in
Owen Sizemore's question. The theorem applies more generally to ANY
locally finite undirected multigraph with the indicated positive
dimension vector. Realizability by a subfactor is unnecessary.

Here is the dictionary. Start at the trivial N-N bimodule. Tensor
alternately with X = L²(M) as an N-M bimodule and its conjugate.
The vertices are simple summands. The multiplicities for the two
steps transpose by Frobenius reciprocity. In the Jones tower the
endomorphism algebra at step n is N' ∩ M_{n−1} (start with M_{−1} = N).
Thus its blocks have sizes the path counts, its dimension is their
sum of squares, and the width is the number of reached vertices.

Take δ = √[M:N]. Left and right module dimensions give two positive
δ-eigenvectors. Keep both on the even side, and on the odd side
divide the left dimension by δ and multiply the right by δ.
Indeed X has dimensions (δ²,1), its conjugate (1,δ²), and dimensions
multiply under relative tensor product. At each simple vertex the
product of the two dimensions is at least one (the index of the
left action in the commutant of the right). Use their arithmetic mean.
This does not require extremality or irreducibility.

As clarified by the author, attainment asks for equality at ONE
step. We answer this, the convergence question in the comments, and
give a growth test even when no step is an equality. Level zero is
included to cover the initial scalar algebra as well.
-/

namespace OMA.S_mo_136288

open Filter Finset
open scoped Classical Topology BigOperators

noncomputable section

/-- Principal graph data. Loops and unrelated components do no harm. -/
structure Diagram (V : Type*) where
  root : V
  nb : V → Finset V
  mult : V → V → ℕ
  symm : ∀ u v, mult u v = mult v u
  mem : ∀ u v, v ∈ nb u ↔ 0 < mult u v
  δ : ℝ
  pos : 0 < δ
  w : V → ℝ
  unit : w root = 1
  lower : ∀ u, 1 ≤ w u
  scale : ∀ u, ∑ v ∈ nb u, (mult u v : ℝ) * w v = δ * w u

variable {V : Type*} (G : Diagram V)

/-- Simple blocks present at step n, with old vertices allowed to recur. -/
def level : ℕ → Finset V
  | 0 => {G.root}
  | n + 1 => (level n).biUnion G.nb

/-- Block sizes, or numbers of rooted walks with parallel edges counted. -/
def paths : ℕ → V → ℕ
  | 0, u => if u = G.root then 1 else 0
  | n + 1, u => ∑ v ∈ G.nb u, G.mult u v * paths n v

def dimension (n : ℕ) : ℕ := ∑ u ∈ level G n, (paths G n u)^2

def finiteDepth : Prop := ∃ B : ℕ, ∀ n, (level G n).card ≤ B

def growth (n : ℕ) : ℝ := (dimension G n : ℝ) / (G.δ ^ 2) ^ n

def ratio (n : ℕ) : ℝ := (dimension G (n+1) : ℝ) / dimension G n

theorem main : ∀ {V : Type*} (G : Diagram V),
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (growth G) atTop (𝓝 L) ∧
      (0 < L ↔ finiteDepth G) ∧ ∀ n, (level G n).card * L ≤ 1) ∧
    (Monotone (ratio G) ∧ (∀ n, ratio G n ≤ G.δ ^ 2) ∧
      ∃ r : ℝ, Tendsto (ratio G) atTop (𝓝 r) ∧ r ≤ G.δ ^ 2) ∧
    ((∃ n, ratio G n = G.δ ^ 2) →
      finiteDepth G ∧ (∃ d : ℕ, G.δ ^ 2 = d) ∧
      (∀ n, ratio G (n+1) = G.δ ^ 2) ∧
      ∀ n, level G (n+3) = level G (n+1)) := by
  sorry

end

end OMA.S_mo_136288
