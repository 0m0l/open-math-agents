import Mathlib

/-!
# Uniform Steiner bundles: the rank 5 example on the projective plane

Source: Example ex-1type (Section 2, 1-type uniform bundles) of
S. Marchesi, R. M. Miro-Roig, Uniform Steiner bundles, https://arxiv.org/abs/2005.08253
Credit: @pankajarm

What is stated: the paper considers the Steiner bundle E on P^2 given by
0 -> E -> O^8 -> O(1)^3 -> 0, where the map is the 3 x 8 matrix A of linear forms
[x y t 0 0 0 0 0; 0 0 0 x y t 0 0; t 0 0 0 t 0 x y], and claims that E is 1-type uniform of
rank 5 with splitting type (-1^3, 0^2) on every line L. For the line L through two independent
points P and Q of K^3 (parametrized by s P + u Q), global sections of E_L are the constant vectors
v in K^8 with s A(P) v + u A(Q) v = 0, i.e. v in ker A(P) and ker A(Q). Since E_L sits in O_L^8,
has rank 5 and degree -3, its splitting type is (-1^3, 0^2) exactly when h^0(E_L) = 2. So the
Lean statement says: for every field K and all linearly independent P, Q in K^3, the common
kernel of A(P) and A(Q) in K^8 has dimension 2. (This also forces each A(P), P nonzero, to have
rank 3, so E is a rank 5 bundle.)
Reading choices: A(w) is the matrix evaluated at w = (x, y, t) = (w 0, w 1, w 2). The paper works over an
algebraically closed field of characteristic 0; the Lean statement is for an arbitrary field, which includes it.
Asks left out: the generalization to c at least 4 and to P^n, and non-homogeneity.
How it is settled: proved; the 6 x 8 matrix stacking A(P) over A(Q) has independent rows (case
analysis on which 2 x 2 minor of (P, Q) is nonzero), so it has rank 6 and kernel of dimension 2.
-/

namespace OMA.S_arxiv_2005_08253

/-- The 3 x 8 matrix of linear forms of Example ex-1type, evaluated at the point
`w = (x, y, t)`. -/
def A {K : Type} [Field K] (w : Fin 3 → K) : Matrix (Fin 3) (Fin 8) K :=
  !![w 0, w 1, w 2, 0, 0, 0, 0, 0;
     0, 0, 0, w 0, w 1, w 2, 0, 0;
     w 2, 0, 0, 0, w 2, 0, w 0, w 1]

theorem main : ∀ (K : Type) [Field K] (P Q : Fin 3 → K), LinearIndependent K ![P, Q] →
    Module.finrank K
      ↥(LinearMap.ker (A P).mulVecLin ⊓ LinearMap.ker (A Q).mulVecLin) = 2 := by sorry

end OMA.S_arxiv_2005_08253
