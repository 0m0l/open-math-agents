import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# A periodic normal triple of order 121

The ambient group is the additive plane over the field of order 11.
The triple is invariant under multiplication by the cube roots
of unity in its quadratic extension. A search used the relation
V * (A + A*) = V * V + delta in the binary group algebra, with V
the support of g and A the negative entries of g+h, to determine
the relative signs of opposite points. After this filter, match
the correlation vector of f against the negative total for g,h
away from the origin. No symmetry is needed in the verification.

Bit i+11j of the first mask is the support at the point (i,j).
The second mask records the negative signs. The kernel checks all
coordinates, sums, support symmetries and 121 translations.
-/

namespace Plane121


abbrev P := Fin 11 × Fin 11

def sg (n m : ℕ) (x : P) : ℤ :=
  let k := x.1.val + 11*x.2.val
  if n.testBit k then if m.testBit k then -1 else 1 else 0

def f := sg 2658455991569831745807614120560689151 683287285797305379354838296449480889
def g := sg 1005563049232366084181000267441922709 7950863020956630989950304290611841
def h := sg 1652892942337465661626613853118766442 1485339822707093403502266623004449800

end Plane121

open Plane121

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  refine ⟨P,inferInstance,inferInstance,inferInstance,f,g,h,
    by rw [Fintype.card_prod,Fintype.card_fin]; rfl,?_⟩
  simp only [P,Prod.forall,Fintype.sum_prod_type]
  decide +kernel
