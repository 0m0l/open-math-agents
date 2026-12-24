import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Short rooted cycle witnesses in sparse Erdős–Rényi graphs
Source: https://mathoverflow.net/questions/252055

For the local question use a rooted witness: a path starting at the
specified vertex, with one extra edge from the end back to an earlier
vertex. Require distinct edges, so retracing an edge does not count.
In a simple graph any cycle in the radius-R ball gives such a witness
of length at most 2R+1: take a non-tree edge of a breadth-first tree,
follow the tree to one endpoint, cross the edge, then follow the other
branch backwards to the last common ancestor. We bound even the larger
event allowing repeated vertices along the path.

The only distributional input is the upper bound p^k for the joint
presence of k distinct unordered edges. This holds for G(n,c/n) by
independence, including edge sets with loops (probability zero). We
give a finite bound and its fixed-radius limit for every c ≥ 0.
See van der Hofstad, Random Graphs and Complex Networks, Vol. 2,
on local limits. For the separate logarithmic diameter reference
requested in the post see Riordan and Wormald, Theorem 1.1,
https://arxiv.org/abs/0808.4067.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_252055

def edges {n m : ℕ} (a : Fin n) (v : Fin m → Fin n) (j : Fin (m+1)) :
    Finset (Sym2 (Fin n)) :=
  let w : Fin (m+1) → Fin n := Fin.cons a v
  insert s(w (Fin.last m), w j)
    (Finset.univ.image (fun i : Fin m => s(w i.castSucc, w i.succ)))

def hit {Ω : Type} {n : ℕ} (G : Ω → Set (Sym2 (Fin n))) (a : Fin n) (m : ℕ) : Set Ω :=
  ⋃ (v : Fin m → Fin n) (j : Fin (m+1)),
    {ω | (edges a v j).card = m+1 ∧ ↑(edges a v j) ⊆ G ω}

noncomputable def cost (R : ℕ) (c : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2*R+1), ((m : ℝ)+1) * c^(m+1)

theorem main : ∀ (R : ℕ) (c : ℝ), 0 ≤ c →
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (a : Fin n) (G : Ω → Set (Sym2 (Fin n))),
      (∀ B : Finset (Sym2 (Fin n)), P.real {ω | (B : Set _) ⊆ G ω} ≤ (c / n)^B.card) →
      P.real (⋃ m ∈ Finset.range (2*R+1), hit G a m) ≤ cost R c / n) ∧
    Tendsto (fun n : ℕ => cost R c / n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_252055
