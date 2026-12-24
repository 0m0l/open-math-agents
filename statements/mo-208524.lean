import Mathlib

/-!
# Using Mellin transform for a certain function

Source: https://mathoverflow.net/questions/208524
Credit: @nlhoahiep

Question, as the source states it: "Using Mellin transform techniques (harmonic sums), derive the
asymptotic behaviour of D_n = [z^n] D(z) / C_n,
D(z) = (1/(2z)) ∑_{p≥1} C_p (√(1−4z+4z^{p+1}) − √(1−4z)), namely
D_n ∼ 2 √(ln 4 / π) · n / √(ln n). C_n = (1/(n+1)) binom(2n, n) is the n-th Catalan number. D_n is
the average size of the minimal directed acyclic graph (the compacted form, with common subtrees
shared) of a uniform random binary tree of size n."

Conventions:
* Binary trees of size `n` are Mathlib's `BinaryTree Unit` with `n` internal nodes
  (`BinaryTree.treesOfNumNodesEq n`, of cardinality `C_n`).
* The compacted form of a tree has one node for each distinct subtree; its size is the number of
  distinct nonempty subtrees (`subtrees`, as a `Finset`). `D_n` is its average over the `C_n` trees
  of size `n`. That `[z^n] D(z) / C_n` is this average is the generating-function identity of
  Flajolet, Sipala and Steyaert, quoted in the source; counting the empty tree as well would add
  `1` to `D_n` and not change the asymptotics.
* `D_n ∼ c · n / √(ln n)` is stated as `D_n / (n / √(ln n)) → c`.

`main` states the asymptotic formula. Its negation disproves it.
-/

namespace OMA.S_mo_208524

open Filter Topology

/-- The distinct nonempty subtrees of a binary tree (the nodes of its compacted form). -/
def subtrees : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => ∅
  | .node a l r => insert (.node a l r) (subtrees l ∪ subtrees r)

/-- `D_n`: the average size of the compacted form of a uniform random binary tree of size `n`. -/
noncomputable def D (n : ℕ) : ℝ :=
  (∑ t ∈ BinaryTree.treesOfNumNodesEq n, ((subtrees t).card : ℝ)) / (catalan n : ℝ)

/-- `D_n ∼ 2 √(ln 4 / π) · n / √(ln n)`. -/
theorem main :
    Tendsto (fun n : ℕ => D n / ((n : ℝ) / Real.sqrt (Real.log n))) atTop
      (𝓝 (2 * Real.sqrt (Real.log 4 / Real.pi))) := by
  sorry

end OMA.S_mo_208524
