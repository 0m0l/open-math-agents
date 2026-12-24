import Mathlib

/-!
# Airy Stress, Beltrami Stress, and Piola-Kirchhoff Equilibrium in Elasticity

Source: https://mathoverflow.net/questions/328017
(Question body: continuum elasticity on a `d`-dimensional Riemannian manifold, equilibrium
equation `delta^nabla tau = 0`, typical Piola-Kirchhoff tension field `tau = df((df)^T df - I)`,
and Airy/Beltrami stress representation `tau = df o delta^nabla (delta^nabla Psi)^T o ...`.)

What is formalized here (Euclidean model `R^2` and `R^3`, plus general `d`-dimensional
Piola-Kirchhoff algebra):
1. 2D Airy stress tensor `airyMat phi x = [[phi_11, -phi_01], [-phi_10, phi_00]]`:
   - Symmetric for any `C^2` stress function `phi : (Fin 2 -> R) -> R`.
   - Row-wise divergence-free `sum_j partial_j (airyMat phi x i j) = 0` for any `C^3` `phi`.
   - Trace equals `Delta phi` and determinant equals the Monge-Ampere Hessian determinant
     `phi_00 phi_11 - phi_01^2`.
   - Gauge invariance under affine stress functions `a + b_0 x_0 + b_1 x_1`.
   - Exact Saint-Venant isotropic Hooke compatibility: for `eps = (1 + nu) sigma - nu (tr sigma) I`,
     `partial_1^2 eps_00 + partial_0^2 eps_11 - 2 partial_0 partial_1 eps_01 = Delta(Delta phi)`
     independently of Poisson's ratio `nu` (for `C^4` `phi`), so `eps` is compatible iff `phi`
     is biharmonic.
   - Explicit nontrivial non-harmonic biharmonic Airy stress function
     `phi(x) = x_0 * (x_0^2 + x_1^2)` (`Delta phi = 8 x_0 != 0`, `Delta^2 phi = 0`).
2. General `d`-dimensional Piola-Kirchhoff stress `pkStress F = F * (F^T * F - 1)`:
   - Frame-indifference `pkStress (Q * F) = Q * pkStress F` for orthogonal `Q` (`Q^T * Q = 1`).
   - Material-symmetry equivariance `pkStress (F * Q) = pkStress F * Q` for orthogonal `Q`.
   - Zero stress iff `F` is orthogonal (for square `F` with `F` invertible, or always when `F^T F = 1`).
   - Symmetry of the associated Cauchy stress `F * (F^T * F - 1) * F^T`.
3. 3D vector calculus exactness and diagonal Beltrami stress tensor:
   - `div(curl w) = 0` for any `C^2` vector field `w : (Fin 3 -> R) -> (Fin 3 -> R)`.
   - Diagonal Beltrami stress `beltramiDiag a` (the symmetric `curl curl diag(a_0, a_1, a_2)`
     tensor) is symmetric and row-wise divergence-free for any `C^3` `a_0, a_1, a_2`.

What is NOT formalized:
- The global curved-manifold cohomology/exactness question for `delta^nabla tau = 0` on
  general Riemannian manifolds with boundary.

Conventions:
- `pDeriv d j f x = deriv (fun s => f (Function.update x j s)) (x j)`.
- `lap d f x = sum_{j : Fin d} pDeriv d j (pDeriv d j f) x`.

Credit: @yhay81
-/

namespace OMA.S_mo_328017

noncomputable def pDeriv (d : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def lap (d : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, pDeriv d j (pDeriv d j f) x

noncomputable def airyMat (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![pDeriv 2 1 (pDeriv 2 1 φ) x, -pDeriv 2 0 (pDeriv 2 1 φ) x],
    ![-pDeriv 2 1 (pDeriv 2 0 φ) x, pDeriv 2 0 (pDeriv 2 0 φ) x]]

noncomputable def hookeStrain (ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + ν) • σ - (ν * σ.trace) • 1

def pkStress {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  F * (Matrix.transpose F * F - 1)

noncomputable def curl3 (w : Fin 3 → (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  match j with
  | 0 => pDeriv 3 1 (w 2) x - pDeriv 3 2 (w 1) x
  | 1 => pDeriv 3 2 (w 0) x - pDeriv 3 0 (w 2) x
  | 2 => pDeriv 3 0 (w 1) x - pDeriv 3 1 (w 0) x

noncomputable def beltramiDiag (a : Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![pDeriv 3 2 (pDeriv 3 2 (a 1)) x + pDeriv 3 1 (pDeriv 3 1 (a 2)) x,
      -pDeriv 3 0 (pDeriv 3 1 (a 2)) x,
      -pDeriv 3 0 (pDeriv 3 2 (a 1)) x],
    ![-pDeriv 3 1 (pDeriv 3 0 (a 2)) x,
      pDeriv 3 0 (pDeriv 3 0 (a 2)) x + pDeriv 3 2 (pDeriv 3 2 (a 0)) x,
      -pDeriv 3 1 (pDeriv 3 2 (a 0)) x],
    ![-pDeriv 3 2 (pDeriv 3 0 (a 1)) x,
      -pDeriv 3 2 (pDeriv 3 1 (a 0)) x,
      pDeriv 3 1 (pDeriv 3 1 (a 0)) x + pDeriv 3 0 (pDeriv 3 0 (a 1)) x]]

theorem main : (∀ (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (ν a : ℝ) (b : Fin 2 → ℝ), (ContDiff ℝ 2 φ → Matrix.transpose (airyMat φ x) = airyMat φ x) ∧ (ContDiff ℝ 3 φ → ∀ i : Fin 2, ∑ j : Fin 2, pDeriv 2 j (fun y => airyMat φ y i j) x = 0) ∧ (airyMat φ x).trace = lap 2 φ x ∧ (ContDiff ℝ 2 φ → (airyMat φ x).det = pDeriv 2 0 (pDeriv 2 0 φ) x * pDeriv 2 1 (pDeriv 2 1 φ) x - (pDeriv 2 0 (pDeriv 2 1 φ) x) ^ 2) ∧ (ContDiff ℝ 1 φ → airyMat (fun y => φ y + (a + ∑ j : Fin 2, b j * y j)) x = airyMat φ x) ∧ (ContDiff ℝ 4 φ → pDeriv 2 1 (pDeriv 2 1 (fun y => hookeStrain ν (airyMat φ y) 0 0)) x + pDeriv 2 0 (pDeriv 2 0 (fun y => hookeStrain ν (airyMat φ y) 1 1)) x - 2 * pDeriv 2 0 (pDeriv 2 1 (fun y => hookeStrain ν (airyMat φ y) 0 1)) x = lap 2 (lap 2 φ) x) ∧ (lap 2 (fun y => y 0 * (y 0 ^ 2 + y 1 ^ 2)) x = 8 * x 0 ∧ lap 2 (lap 2 (fun y => y 0 * (y 0 ^ 2 + y 1 ^ 2))) x = 0)) ∧ (∀ (d : ℕ) (F Q : Matrix (Fin d) (Fin d) ℝ), (Matrix.transpose Q * Q = 1 → pkStress (Q * F) = Q * pkStress F) ∧ (Matrix.transpose Q * Q = 1 → Q * Matrix.transpose Q = 1 → pkStress (F * Q) = pkStress F * Q) ∧ (Matrix.transpose F * F = 1 → pkStress F = 0) ∧ Matrix.transpose (F * (Matrix.transpose F * F - 1) * Matrix.transpose F) = F * (Matrix.transpose F * F - 1) * Matrix.transpose F) ∧ (∀ (w a : Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), ((∀ j : Fin 3, ContDiff ℝ 2 (w j)) → ∑ j : Fin 3, pDeriv 3 j (curl3 w j) x = 0) ∧ ((∀ j : Fin 3, ContDiff ℝ 2 (a j)) → Matrix.transpose (beltramiDiag a x) = beltramiDiag a x) ∧ ((∀ j : Fin 3, ContDiff ℝ 3 (a j)) → ∀ i : Fin 3, ∑ j : Fin 3, pDeriv 3 j (fun y => beltramiDiag a y i j) x = 0)) := by sorry

end OMA.S_mo_328017
