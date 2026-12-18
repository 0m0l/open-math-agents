import Mathlib

/-!
# Truncated transfer matrices and the growth rate of walks (question Q1)
Source: https://mathoverflow.net/questions/498104

Let `G` be the directed graph on the positive integers with edges `(n,n)`, `(n,n+1)`, and `(n,n/2)`
for even `n`, and let `G_k` be its induced subgraph on `{1,...,k}`.  The asker (Q1) wonders whether
the largest eigenvalue of the adjacency matrix of `G_k` converges to the exponential growth rate of
the number of walks of `G` starting at `1`.  In the asker's edit this is made precise: with
`g_{n,k}` the number of walks of length `n` from `1` all of whose entries are at most `k`, the
largest eigenvalue of `G_k` is `lim_n g_{n,k}^{1/n}` and the growth rate of `G` is
`lim_n lim_k g_{n,k}^{1/n}`; the asker notes that the two iterated limits can differ for other
graphs (the example `H`) and leaves the case of `G` open.

Here `walkCount P n` is the number of walks (lists `1 = v_0, v_1, ..., v_n` of positive integers,
consecutive entries joined by an edge of `G`, all entries satisfying `P`).  Then `walkCount (· ≤ k)`
is `g_{n,k}` and `walkCount (fun _ => True)` is the number of walks of the infinite graph `G`
(the set is finite since entries are at most `n+1`).  Growth rates are taken as `limsup` of the
`n`-th roots.

Claim: the growth rate of the truncated graphs `G_k` converges (as `k → ∞`) to the growth rate of
`G`; this answers Q1 for `G` in the affirmative.
-/

namespace OMA.S_mo_498104

open Filter Topology
open scoped ENNReal

/-- Edges of `G`: loops, `n → n + 1`, and `n → n / 2` for even `n`. -/
def Edge (a b : ℕ) : Prop := b = a ∨ b = a + 1 ∨ (Even a ∧ b = a / 2)

/-- Number of walks of length `n` in `G` starting at `1`, with all vertices positive and
satisfying `P`. -/
noncomputable def walkCount (P : ℕ → Prop) (n : ℕ) : ℕ :=
  {l : List ℕ | l.length = n + 1 ∧ l.head? = some 1 ∧ l.IsChain Edge ∧ ∀ x ∈ l, 1 ≤ x ∧ P x}.ncard

theorem main :
    Tendsto
      (fun k : ℕ => limsup (fun n : ℕ => ((walkCount (· ≤ k) n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop)
      atTop
      (𝓝 (limsup (fun n : ℕ => ((walkCount (fun _ => True) n : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)))
        atTop)) := by
  sorry

end OMA.S_mo_498104
