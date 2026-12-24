import Mathlib

/-!
# Invertible Calabi-Yau Orbifolds over Finite Fields II

Source: Marco Aldi and Andrija Perunicic, *Invertible Calabi-Yau Orbifolds over Finite Fields II*, https://arxiv.org/abs/2602.23173 ,
the example labelled ex:3.3 in Section 3.

Credit: @pankajarm

What is stated: for the Berglund-Hubsch chain matrix A with rows (2,1,0), (0,2,1), (0,0,3),
the projective cubic curve X_A given by W_A = x^2 y + y^2 z + z^3 = 0 in the projective plane has
exactly 8 points over F_7 and exactly 20 points over F_13. These are the two brute-force point
counts of Example 3.3 (at p = 7 the supertrace is not an integer, while at p = 13 it equals 20).
Reading choices: the projective point count is expressed through the affine cone: a projective
plane curve has N points over F_p exactly when the number of nonzero triples (x,y,z) in F_p^3
with W_A(x,y,z) = 0 equals (p - 1) N, since each projective point has p - 1 nonzero
representatives. F_p is ZMod p.
-/

namespace OMA.S_arxiv_2602_23173

theorem main :
    ((Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).filter
        (fun v => v ≠ 0 ∧ v.1 ^ 2 * v.2.1 + v.2.1 ^ 2 * v.2.2 + v.2.2 ^ 3 = 0)).card = (7 - 1) * 8 ∧
    ((Finset.univ : Finset (ZMod 13 × ZMod 13 × ZMod 13)).filter
        (fun v => v ≠ 0 ∧ v.1 ^ 2 * v.2.1 + v.2.1 ^ 2 * v.2.2 + v.2.2 ^ 3 = 0)).card = (13 - 1) * 20 := by
  sorry

end OMA.S_arxiv_2602_23173
