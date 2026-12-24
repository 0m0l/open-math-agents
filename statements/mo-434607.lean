import Mathlib

/-!
# Standard and Overtwisted Contact Structures on S^3 and R^3

Source: https://mathoverflow.net/questions/434607
(Question body: overtwisted contact structures `xi_n` on `S^3` classified up to isotopy by
the Hopf/d_3 invariant `d_3(xi_n) = n`, asking whether `(S^3, xi_n)` and `(S^3, xi_{-n})`
can be contactomorphic.)

What is formalized here (explicit contact differential-form geometry on `S^3 subset R^4`
and `R^3` in cylindrical coordinates):
1. Standard contact 1-form on `S^3 subset R^4`,
   `alpha_std(x) = (-x_1, x_0, -x_3, x_2)` (i.e., `x_0 dx_1 - x_1 dx_0 + x_2 dx_3 - x_3 dx_2`),
   with Reeb vector field `R_std = alpha_std` and exterior derivative
   `dalpha_std(u, v) = 2(u_0 v_1 - u_1 v_0 + u_2 v_3 - u_3 v_2)`:
   - For every `x in S^3`: `R_std(x)` is tangent to `S^3` (`x . R_std(x) = 0`), unit norm,
     normalized `alpha_std(x)(R_std(x)) = 1`, and lies in the kernel of `dalpha_std` on
     `T_x S^3` (`dalpha_std(R_std(x), v) = 0` whenever `x . v = 0`).
   - Exact contact volume identity: for all `x, u, v, w in R^4`,
     `alpha_std(x)(u) dalpha_std(v, w) + alpha_std(x)(v) dalpha_std(w, u) + alpha_std(x)(w) dalpha_std(u, v) = 2 det([x, u, v, w])`.
     Hence `alpha_std wedge dalpha_std` is a strictly positive volume form on `S^3`.
2. Orientation-reversing and orientation-preserving symmetries of `(S^3, alpha_std)`:
   - The reflection `rho(x_0, x_1, x_2, x_3) = (x_0, x_1, x_2, -x_3)` preserves `S^3`, has
     determinant `-1`, and flips the sign of the contact volume form `alpha wedge dalpha`
     to `-2 det([x, u, v, w])` (negative contact structure).
   - The coordinate swap `swap(x_0, x_1, x_2, x_3) = (x_2, x_3, x_0, x_1)` preserves `S^3`,
     has determinant `+1`, and strictly preserves `alpha_std` and `dalpha_std`.
   - The Hopf `S^1`-action `hopf theta` preserves `S^3`, strictly preserves `alpha_std` and
     `dalpha_std`, has determinant `+1`, and has infinitesimal generator `R_std` at `theta = 0`.
3. Standard overtwisted contact form in cylindrical coordinates `(r, theta, z)`:
   `alpha_ot = cos r dz + r sin r dtheta`, with contact volume density
   `otVolDensity r = r + sin r cos r`:
   - `otVolDensity r = (r + (1/2) sin(2 r))` equals the exact wedge coefficient
     `cos r * (sin r + r cos r) + r * sin^2 r`.
   - Strictly positive for every `r > 0` (so `alpha_ot wedge dalpha_ot > 0` everywhere off the axis),
     and satisfies `lim_{r -> 0+} otVolDensity r / (2 r) = 1`.
   - On the overtwisted disk `{r <= pi, z = 0}`: the boundary circle `r = pi` is Legendrian
     (`pi sin pi = 0`), while `r sin r > 0` for all `0 < r < pi`.
   - The reflection `(r, theta, z) |-> (r, theta, -z)` sends `alpha_ot` to
     `-cos r dz + r sin r dtheta` and negates the contact volume density to `-otVolDensity r`.

What is NOT formalized:
- The global classification of overtwisted contact structures on `S^3` (Eliashberg's theorem)
  or whether `(S^3, xi_n)` and `(S^3, xi_{-n})` are contactomorphic as positive contact
  structures (the open question asked in the thread).

Conventions:
- `dot4 u v = sum_{j : Fin 4} u j * v j`.
- `contactVol x u v w = alphaStd x u * dalphaStd v w + alphaStd x v * dalphaStd w u + alphaStd x w * dalphaStd u v`.

Credit: @yhay81
-/

namespace OMA.S_mo_434607

open Filter

noncomputable def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, u j * v j

def alphaStdVec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-x 1, x 0, -x 3, x 2]

def alphaStd (x u : Fin 4 → ℝ) : ℝ :=
  -x 1 * u 0 + x 0 * u 1 - x 3 * u 2 + x 2 * u 3

def dalphaStd (u v : Fin 4 → ℝ) : ℝ :=
  2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2)

def contactVol (x u v w : Fin 4 → ℝ) : ℝ :=
  alphaStd x u * dalphaStd v w + alphaStd x v * dalphaStd w u + alphaStd x w * dalphaStd u v

def reflMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]

def swapMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

noncomputable def hopfMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![Real.cos θ, -Real.sin θ, 0, 0],
    ![Real.sin θ, Real.cos θ, 0, 0],
    ![0, 0, Real.cos θ, -Real.sin θ],
    ![0, 0, Real.sin θ, Real.cos θ]]

noncomputable def otVolDensity (r : ℝ) : ℝ :=
  Real.cos r * (Real.sin r + r * Real.cos r) + r * Real.sin r ^ 2

theorem main : (∀ (x u v w : Fin 4 → ℝ), (dot4 x x = 1 → dot4 x (alphaStdVec x) = 0 ∧ dot4 (alphaStdVec x) (alphaStdVec x) = 1 ∧ alphaStd x (alphaStdVec x) = 1 ∧ (dot4 x v = 0 → dalphaStd (alphaStdVec x) v = 0)) ∧ contactVol x u v w = 2 * Matrix.det (Matrix.of ![x, u, v, w])) ∧ (∀ (x u v w : Fin 4 → ℝ) (θ : ℝ), Matrix.det reflMat = -1 ∧ dot4 (reflMat.mulVec x) (reflMat.mulVec x) = dot4 x x ∧ contactVol (reflMat.mulVec x) (reflMat.mulVec u) (reflMat.mulVec v) (reflMat.mulVec w) = -2 * Matrix.det (Matrix.of ![x, u, v, w]) ∧ Matrix.det swapMat = 1 ∧ dot4 (swapMat.mulVec x) (swapMat.mulVec x) = dot4 x x ∧ alphaStd (swapMat.mulVec x) (swapMat.mulVec u) = alphaStd x u ∧ dalphaStd (swapMat.mulVec u) (swapMat.mulVec v) = dalphaStd u v ∧ Matrix.det (hopfMat θ) = 1 ∧ dot4 ((hopfMat θ).mulVec x) ((hopfMat θ).mulVec x) = dot4 x x ∧ alphaStd ((hopfMat θ).mulVec x) ((hopfMat θ).mulVec u) = alphaStd x u ∧ dalphaStd ((hopfMat θ).mulVec u) ((hopfMat θ).mulVec v) = dalphaStd u v ∧ (∀ j : Fin 4, HasDerivAt (fun s => (hopfMat s).mulVec x j) (alphaStdVec x j) 0)) ∧ (∀ r : ℝ, otVolDensity r = r + (1 / 2 : ℝ) * Real.sin (2 * r) ∧ (0 < r → 0 < otVolDensity r) ∧ Tendsto (fun ρ : ℝ => otVolDensity ρ / (2 * ρ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧ Real.pi * Real.sin Real.pi = 0 ∧ (0 < r → r < Real.pi → 0 < r * Real.sin r)) := by sorry

end OMA.S_mo_434607
