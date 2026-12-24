import Mathlib

/-!
# The Bilu-Linial conjecture

Source: https://mathoverflow.net/questions/193658
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question recalls the Bilu-Linial conjecture: every `d`-regular graph has a 2-lift whose signing
matrix has all its eigenvalues in `[-2 sqrt (d-1), 2 sqrt (d-1)]`. A signing assigns a sign `+1` or
`-1` to every edge (which edges are lifted by the identity and which by the flip), and the signing
matrix is the adjacency matrix with each entry replaced by the sign of its edge. The question records
that the conjecture is proved for bipartite graphs (Marcus, Spielman and Srivastava) and asks about
its consequences for constructing Ramanujan graphs; that part of the question is not a statement.
We formalize the conjecture itself, which is open for general `d`-regular graphs.

Conventions.
* A finite simple graph `G` on a vertex type `V`, regular of degree `d`.
* A signing is a symmetric function `s : V → V → ℤ` with values `1` or `-1`, of which only the values
  on edges matter. The signing matrix is `A u v = s u v` if `u ~ v` and `0` otherwise.
* `A` is a real symmetric matrix, so all its eigenvalues lie in `[-λ, λ]` if and only if
  `|xᵀ A x| ≤ λ ‖x‖²` for every real vector `x` (the extreme eigenvalues are the extreme values of
  the Rayleigh quotient). We state the conjecture in this form, with `λ = 2 sqrt (d - 1)`.
* We require `d ≥ 2`. For `d = 1` the bound `2 sqrt 0 = 0` fails for every signing (a perfect
  matching has signed eigenvalues `±1`), so the conjecture is implicitly about `d ≥ 2`; for `d = 0`
  it holds trivially.
-/

namespace OMA.S_mo_193658

open Finset

/-- The signing matrix of `G` for the signing `s`: entry `s u v` on edges, `0` elsewhere. -/
def signingMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → V → ℤ) :
    Matrix V V ℝ :=
  fun u v => if G.Adj u v then (s u v : ℝ) else 0

/-- `s` is a signing: symmetric with values `±1`. -/
def IsSigning {V : Type*} (s : V → V → ℤ) : Prop :=
  ∀ u v, s u v = s v u ∧ (s u v = 1 ∨ s u v = -1)

/-- The Bilu-Linial conjecture: every `d`-regular finite graph with `d ≥ 2` has a signing whose
signing matrix has all eigenvalues in `[-2 sqrt (d-1), 2 sqrt (d-1)]`, stated through the quadratic
form of the symmetric matrix. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → G.IsRegularOfDegree d →
    ∃ s : V → V → ℤ, IsSigning s ∧ ∀ x : V → ℝ,
      |∑ u, ∑ v, x u * signingMatrix G s u v * x v| ≤
        2 * Real.sqrt ((d : ℝ) - 1) * ∑ u, x u ^ 2 := by
  sorry

end OMA.S_mo_193658
