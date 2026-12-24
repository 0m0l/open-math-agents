import Mathlib

/-!
# Symplectic Embeddings, Pullback Nondegeneracy, Orientation Obstruction, and R^4 Homotopy

Source: https://mathoverflow.net/questions/245099
(Question body: given symplectic embeddings `f_0, f_1 : N -> M` with `dim N <= dim M - 4` joined
by a smooth path of embeddings `h_t`, whether one can perturb the path so that `h_t^* omega_M`
stays nondegenerate for every `t in [0, 1]`.)

What is formalized here (exact pullback criterion, openness, IVT obstruction, and `R^4` homotopy):
1. Standard symplectic matrix `JMat n` on `R^{2n}` and pullback matrix `pullbackMat n A = A^T * JMat n * A`:
   - `stdOmega n u v = dotProduct u (JMat n *v v)` and `stdOmega n (A *v u) (A *v v) = dotProduct u (pullbackMat n A *v v)`.
   - `pullbackMat n A` is always skew-symmetric (`(A^T J A)^T = -(A^T J A)`).
   - Every odd-dimensional skew-symmetric real matrix has determinant `0` (so any symplectic
     submanifold must be even-dimensional!).
2. Openness of linear symplectic embeddings:
   - The set `{A : Matrix (Fin (2 * n)) (Fin (2 * k)) R | det (pullbackMat n A) != 0}` is open
     in the standard matrix topology (small perturbations of a symplectic embedding stay symplectic).
3. Exact path-of-linear-symplectic-embeddings orientation obstruction (`R^2 -> R^{2n}`, any `n >= 1`):
   - For any `A : Matrix (Fin (2 * n)) (Fin 2) R`, `det (pullbackMat n A) = (omega(A e_0, A e_1))^2 >= 0`!
   - By the intermediate value theorem, along ANY continuous path `A : [0, 1] -> Mat_{2n x 2}(R)`
     with `omega(A_t e_0, A_t e_1) != 0` for all `t in [0, 1]`, the sign of `omega(A_t e_0, A_t e_1)`
     is invariant — so no continuous perturbation through symplectic linear maps can connect
     `omega = +1` to `omega = -1` (e.g., `diag(1 - 2t, 1)` on `R^2` must degenerate at `t = 1/2`).
4. Codimension-2 bypass in `R^4` for orientation-preserving antipodal reversal:
   - The straight-line path `t |-> (1 - 2t) * (e_0, e_2)` connects `(e_0, e_2)` (`omega = +1`) to
     `(-e_0, -e_2)` (`omega = +1`) yet degenerates (`det = 0`) at `t = 1/2`.
   - The perturbed rotation path `u_1(t) = (cos(pi t), sin(pi t), 0, 0)`,
     `u_2(t) = (0, 0, cos(pi t), sin(pi t))` connects the exact same endpoints `(e_0, e_2)` and
     `(-e_0, -e_2)` while preserving `omega_2(u_1(t), u_2(t)) = 1` and `det (A_t^T J_2 A_t) = 1`
     identically for all `t in [0, 1]`!

What is NOT formalized:
- Gromov's parametric h-principle for nonlinear symplectic embeddings of compact manifolds
  `N -> M` in codimension `>= 4` (the question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_245099

def JMat (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j =>
    if i.val + n = j.val then 1
    else if j.val + n = i.val then -1
    else 0

def pullbackMat (n : ℕ) {m : ℕ} (A : Matrix (Fin (2 * n)) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.transpose A * JMat n * A

def stdOmega (n : ℕ) (u v : Fin (2 * n) → ℝ) : ℝ :=
  dotProduct u (Matrix.mulVec (JMat n) v)

noncomputable def rotPath4 (t : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => Real.cos (Real.pi * t)
    | 1, 0 => Real.sin (Real.pi * t)
    | 2, 1 => Real.cos (Real.pi * t)
    | 3, 1 => Real.sin (Real.pi * t)
    | _, _ => 0

def linePath4 (t : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => 1 - 2 * t
    | 2, 1 => 1 - 2 * t
    | _, _ => 0

theorem main : (∀ (n m : ℕ) (A : Matrix (Fin (2 * n)) (Fin m) ℝ) (u v : Fin m → ℝ), stdOmega n (Matrix.mulVec A u) (Matrix.mulVec A v) = dotProduct u (Matrix.mulVec (pullbackMat n A) v) ∧ Matrix.transpose (pullbackMat n A) = -pullbackMat n A ∧ (Odd m → Matrix.det (pullbackMat n A) = 0)) ∧ (∀ (n k : ℕ), IsOpen {A : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ | Matrix.det (pullbackMat n A) ≠ 0}) ∧ (∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin 2) ℝ), Matrix.det (pullbackMat n A) = (pullbackMat n A 0 1) ^ 2 ∧ 0 ≤ Matrix.det (pullbackMat n A)) ∧ (∀ (n : ℕ) (γ : ℝ → Matrix (Fin (2 * n)) (Fin 2) ℝ), ContinuousOn γ (Set.Icc 0 1) → (∀ t ∈ Set.Icc 0 1, Matrix.det (pullbackMat n (γ t)) ≠ 0) → 0 < pullbackMat n (γ 0) 0 1 → 0 < pullbackMat n (γ 1) 0 1) ∧ (∀ (t : ℝ), linePath4 0 = rotPath4 0 ∧ linePath4 1 = rotPath4 1 ∧ Matrix.det (pullbackMat 2 (linePath4 (1 / 2))) = 0 ∧ pullbackMat 2 (rotPath4 t) 0 1 = 1 ∧ Matrix.det (pullbackMat 2 (rotPath4 t)) = 1) := by sorry

end OMA.S_mo_245099
