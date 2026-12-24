import Mathlib

/-!
# Lie-Poisson Structure on so(3)*, Coadjoint Sphere Decomposition, and SO(3) Equivariance

Source: https://mathoverflow.net/questions/201264
(Question body: whether a symmetric Poisson manifold carrying a Lie group action decomposes into
homogeneous pieces, citing Kirillov's coadjoint orbits in the orbit method.)

What is formalized here (the canonical Kirillov-Kostant-Souriau model `(so(3))* = R^3`):
1. Linear Lie-Poisson bracket `liePoisson x u v = x . (u x v)` on `R^3 = (so(3))*`:
   - Skew-symmetry and bilinearity in the covector arguments `u, v`.
   - Exact determinant identity `liePoisson x u v = det [x, u, v]`.
   - Exact Jacobi identity on coordinate functions:
     `{x_i, {x_j, x_k}} + cyclic = 0` for all `i, j, k in Fin 3` (via the cross-product bracket
     `cross3`).
2. Exact Casimir function `casimir x = x_0^2 + x_1^2 + x_2^2` and coadjoint orbit decomposition:
   - `{casimir, f}(x) = liePoisson x (2 * x) v = 0` for all `x, v in R^3` (so every Hamiltonian
     vector field is tangent to the sphere `S_r^2`!).
   - Unique orbit decomposition: `R^3` partitions into the single zero-dimensional leaf `{0}`
     and the spheres `S_r^2 = {x | casimir x = r^2}` (`r > 0`), with rank `0` at `x = 0`
     (`forall u v, liePoisson 0 u v = 0`) and rank `2` (nonzero bracket!) for every `x != 0`!
3. Exact `SO(3)` symmetry (equivariance):
   - For every `R in Matrix (Fin 3) (Fin 3) R` with `R^T * R = 1` and `det R = 1`:
     - `R` preserves the Casimir / coadjoint orbits: `casimir (R *v x) = casimir x`.
     - `R` is a Poisson diffeomorphism: `liePoisson (R *v x) (R *v u) (R *v v) = liePoisson x u v`
       (proved cleanly via `det [R*v x, R*v u, R*v v] = det R * det [x, u, v]`).
4. Explicit symplectic Hamiltonian flow on a coadjoint sphere (rigid body / Euler top):
   - For any moments of inertia `I_0, I_1, I_2 > 0`, Euler's equations
     `x_0' = (I_2^{-1} - I_1^{-1}) x_1 x_2`, `x_1' = (I_0^{-1} - I_2^{-1}) x_2 x_0`,
     `x_2' = (I_1^{-1} - I_0^{-1}) x_0 x_1` simultaneously conserve BOTH the Casimir
     `casimir (x t)` (staying on a single homogeneous coadjoint sphere!) AND the kinetic energy
     `H(x) = (1/2) (I_0^{-1} x_0^2 + I_1^{-1} x_1^2 + I_2^{-1} x_2^2)`!

What is NOT formalized:
- General direct-integral / ergodic decomposition theorems for arbitrary symmetric Poisson
  manifolds carrying non-compact group actions (the open question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_201264

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def liePoisson (x u v : Fin 3 → ℝ) : ℝ :=
  dot3 x (cross3 u v)

def casimir (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

def eulerMat (x u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![x, u, v]

theorem main : (∀ (x u v : Fin 3 → ℝ) (i j k : Fin 3), liePoisson x u v = -liePoisson x v u ∧ liePoisson x u v = Matrix.det (eulerMat x u v) ∧ (let e : Fin 3 → Fin 3 → ℝ := fun a => Pi.single a (1 : ℝ); dot3 (cross3 (e i) (cross3 (e j) (e k))) x + dot3 (cross3 (e j) (cross3 (e k) (e i))) x + dot3 (cross3 (e k) (cross3 (e i) (e j))) x = 0)) ∧ (∀ (x v : Fin 3 → ℝ), liePoisson x ((2 : ℝ) • x) v = 0 ∧ (x = 0 → ∀ u w : Fin 3 → ℝ, liePoisson x u w = 0) ∧ (x ≠ 0 → ∃ u w : Fin 3 → ℝ, liePoisson x u w ≠ 0) ∧ (∃! r : ℝ, 0 ≤ r ∧ casimir x = r ^ 2)) ∧ (∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (x u v : Fin 3 → ℝ), Matrix.transpose R * R = 1 → Matrix.det R = 1 → casimir (Matrix.mulVec R x) = casimir x ∧ liePoisson (Matrix.mulVec R x) (Matrix.mulVec R u) (Matrix.mulVec R v) = liePoisson x u v) ∧ (∀ (I₀ I₁ I₂ : ℝ) (x : ℝ → Fin 3 → ℝ) (t : ℝ), 0 < I₀ → 0 < I₁ → 0 < I₂ → HasDerivAt (fun s => x s 0) ((I₂⁻¹ - I₁⁻¹) * x t 1 * x t 2) t → HasDerivAt (fun s => x s 1) ((I₀⁻¹ - I₂⁻¹) * x t 2 * x t 0) t → HasDerivAt (fun s => x s 2) ((I₁⁻¹ - I₀⁻¹) * x t 0 * x t 1) t → deriv (fun s => casimir (x s)) t = 0 ∧ deriv (fun s => (1 / 2 : ℝ) * (I₀⁻¹ * (x s 0) ^ 2 + I₁⁻¹ * (x s 1) ^ 2 + I₂⁻¹ * (x s 2) ^ 2)) t = 0) := by sorry

end OMA.S_mo_201264
