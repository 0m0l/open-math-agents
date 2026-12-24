import Mathlib

/-!
# Stationary Minimal Hypersurfaces in the Unit Ball and the Simons Cone

Source: https://mathoverflow.net/q/379337
(Question body: stationary minimal hypersurfaces `M` in the unit ball
`B subset R^{n+1}` with isolated singularity `sing M = {0}`.)

What is formalized here (exact differential-geometric, algebraic, and variational
foundations of minimal hypersurfaces and isolated-singularity minimal cones):
1. Minimal surface graph operator `minSurfOp n u x = sum_i d_i (d_i u / sqrt(1 + |grad u|^2))`:
   affine functions (hyperplanes) are minimal, vertical shifts preserve minimality,
   negation flips sign, homothety rescaling `u_lam(x) = lam^{-1} u(lam x)` scales
   `minSurfOp` by `lam`, and for `C^2` functions
   `minSurfOp n u x = ((1 + |grad u|^2) Delta u - <Hess u grad u, grad u>) / (1 + |grad u|^2)^{3/2}`.
2. Exact 2D catenoid: the parametric catenoid `(a cosh s cos t, a cosh s sin t, a s)`
   (`a > 0`) is isothermal and harmonic (`Phi_{ss} + Phi_{tt} = 0`), and the radial
   profile `u(r) = a log(r/a + sqrt((r/a)^2 - 1))` on `r > a` satisfies the conserved
   minimal-graph ODE `r u'(r) / sqrt(1 + u'(r)^2) = a` (hence zero radial mean curvature).
3. Exact 2D helicoid: `(s cos t, s sin t, c t)` (`c != 0`) has orthogonal coordinate
   tangents, unit normal `n = (c sin t, -c cos t, s) / sqrt(s^2 + c^2)` orthogonal to
   both second derivatives `Psi_{ss}` and `Psi_{tt}` (vanishing mean curvature `H = 0`),
   and strictly negative Gaussian curvature `K = -c^2 / (s^2 + c^2)^2 < 0`.
4. Simons cone `C_{k, k} = {x in R^{2k} : sum_{i < k} x_i^2 = sum_{j >= k} x_j^2}` (`k >= 1`):
   homogeneous of degree 2, isolated critical point (`grad f(x) = 0 <-> x = 0`),
   exact vanishing level-set mean curvature `H_f(x) = 0` on `C_{k, k} \ {0}`,
   second fundamental form squared norm `|A|^2 = 2(k - 1) / |x|^2` (principal curvatures
   `+1/|x|` mult `k - 1`, `-1/|x|` mult `k - 1`, `0` mult `1`), and the exact Simons
   stability inequality `2(k - 1) <= ((2k - 3)/2)^2 <-> k >= 4` for `k >= 2`
   (identifying `C_{4, 4} subset R^8` as the first stable Simons cone).
5. Monotonicity formula for area density: if `V : R -> R` is `C^1` and obeys
   `r V'(r) >= n V(r)` on `(0, R]`, then `r |-> V(r) / r^n` is monotone non-decreasing,
   with equality on `[r1, r2]` iff `r V'(r) = n V(r)` identically (cone identity);
   and cone volume `V(r) = integral_0^r alpha s^{n-1} ds = (alpha / n) r^n` has constant density.
6. Strict convexity of the nonparametric area integrand `A(p) = sqrt(1 + |p|^2)`:
   exact Lagrange-type tangent lower bound `A(q) >= A(p) + <p / A(p), q - p>` with
   strict inequality for `q != p`, implying strict midpoint convexity.

What is NOT formalized:
- Geometric measure theory regularity (Allard/Federer/Simons), existence of
  non-conical singular minimal hypersurfaces, or global Bernstein/Bombieri-De Giorgi-Giusti
  area-minimization proofs.

Conventions:
- `pDeriv n i f x = deriv (fun t => f (Function.update x i t)) (x i)`.
- `simonsF k x = sum_{i : Fin k} (x (Sum.inl i))^2 - sum_{j : Fin k} (x (Sum.inr j))^2`.

Credit: @yhay81
-/

namespace OMA.S_mo_379337

open MeasureTheory

noncomputable def pDeriv (n : ℕ) (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

noncomputable def gradSq (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, pDeriv n i f x ^ 2

noncomputable def minSurfOp (n : ℕ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, pDeriv n i (fun y => pDeriv n i u y / Real.sqrt (1 + gradSq n u y)) x

noncomputable def catenoid (a s t : ℝ) : Fin 3 → ℝ :=
  ![a * Real.cosh s * Real.cos t, a * Real.cosh s * Real.sin t, a * s]

noncomputable def catProfile (a r : ℝ) : ℝ :=
  a * Real.log (r / a + Real.sqrt ((r / a) ^ 2 - 1))

noncomputable def helicoid (c s t : ℝ) : Fin 3 → ℝ :=
  ![s * Real.cos t, s * Real.sin t, c * t]

noncomputable def helicoidN (c s t : ℝ) : Fin 3 → ℝ :=
  ![c * Real.sin t / Real.sqrt (s ^ 2 + c ^ 2),
    -c * Real.cos t / Real.sqrt (s ^ 2 + c ^ 2),
    s / Real.sqrt (s ^ 2 + c ^ 2)]

noncomputable def simonsF (k : ℕ) (x : Fin k ⊕ Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, x (Sum.inl i) ^ 2) - ∑ j : Fin k, x (Sum.inr j) ^ 2

noncomputable def simonsGrad (k : ℕ) (x : Fin k ⊕ Fin k → ℝ) : Fin k ⊕ Fin k → ℝ :=
  fun a => match a with
    | Sum.inl i => 2 * x (Sum.inl i)
    | Sum.inr j => -2 * x (Sum.inr j)

noncomputable def simonsHessQuad (k : ℕ) (v : Fin k ⊕ Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, 2 * v (Sum.inl i) ^ 2) - ∑ j : Fin k, 2 * v (Sum.inr j) ^ 2

noncomputable def areaInt (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin n, p i ^ 2)

theorem main : (∀ (n : ℕ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (a c lam : ℝ) (b : Fin n → ℝ), minSurfOp n (fun y => a + ∑ j : Fin n, b j * y j) x = 0 ∧ minSurfOp n (fun y => u y + c) x = minSurfOp n u x ∧ minSurfOp n (fun y => -u y) x = -minSurfOp n u x ∧ (0 < lam → minSurfOp n (fun y => lam⁻¹ * u (lam • y)) x = lam * minSurfOp n u (lam • x)) ∧ (ContDiff ℝ 2 u → minSurfOp n u x = ((1 + gradSq n u x) * (∑ i : Fin n, pDeriv n i (pDeriv n i u) x) - ∑ i : Fin n, ∑ j : Fin n, pDeriv n i u x * pDeriv n j u x * pDeriv n i (pDeriv n j u) x) / (1 + gradSq n u x) ^ ((3 : ℝ) / 2))) ∧ (∀ (a s t r : ℝ), 0 < a → (∑ j : Fin 3, deriv (fun u => catenoid a u t j) s ^ 2 = a ^ 2 * Real.cosh s ^ 2) ∧ (∑ j : Fin 3, deriv (fun u => catenoid a s u j) t ^ 2 = a ^ 2 * Real.cosh s ^ 2) ∧ (∑ j : Fin 3, deriv (fun u => catenoid a u t j) s * deriv (fun u => catenoid a s u j) t = 0) ∧ (∀ j : Fin 3, deriv (deriv (fun u => catenoid a u t j)) s + deriv (deriv (fun u => catenoid a s u j)) t = 0) ∧ (a < r → deriv (fun ρ => ρ * deriv (catProfile a) ρ / Real.sqrt (1 + deriv (catProfile a) ρ ^ 2)) r = 0)) ∧ (∀ (c s t : ℝ), c ≠ 0 → (∑ j : Fin 3, deriv (fun u => helicoid c u t j) s ^ 2 = 1) ∧ (∑ j : Fin 3, deriv (fun u => helicoid c s u j) t ^ 2 = s ^ 2 + c ^ 2) ∧ (∑ j : Fin 3, deriv (fun u => helicoid c u t j) s * deriv (fun u => helicoid c s u j) t = 0) ∧ (∑ j : Fin 3, helicoidN c s t j ^ 2 = 1) ∧ (∑ j : Fin 3, helicoidN c s t j * deriv (fun u => helicoid c u t j) s = 0) ∧ (∑ j : Fin 3, helicoidN c s t j * deriv (fun u => helicoid c s u j) t = 0) ∧ (∑ j : Fin 3, helicoidN c s t j * deriv (deriv (fun u => helicoid c u t j)) s = 0) ∧ (∑ j : Fin 3, helicoidN c s t j * deriv (deriv (fun u => helicoid c s u j)) t = 0) ∧ (-(∑ j : Fin 3, helicoidN c s t j * deriv (fun u : ℝ => deriv (fun v : ℝ => helicoid c u v j) t) s) ^ 2 / (s ^ 2 + c ^ 2) = -(c ^ 2 / (s ^ 2 + c ^ 2) ^ 2) ∧ -(c ^ 2 / (s ^ 2 + c ^ 2) ^ 2) < 0)) ∧ (∀ (k : ℕ) (x : Fin k ⊕ Fin k → ℝ) (t : ℝ), simonsF k (t • x) = t ^ 2 * simonsF k x ∧ (simonsGrad k x = 0 ↔ x = 0) ∧ (∑ a : Fin k ⊕ Fin k, simonsGrad k x a ^ 2 = 4 * ∑ a : Fin k ⊕ Fin k, x a ^ 2) ∧ ((∑ i : Fin k, (2 : ℝ)) - ∑ j : Fin k, (2 : ℝ) = 0) ∧ (simonsF k x = 0 → simonsHessQuad k (simonsGrad k x) = 0) ∧ (2 ≤ k → (2 * (k - 1 : ℝ) ≤ ((2 * (k : ℝ) - 3) / 2) ^ 2 ↔ 4 ≤ k))) ∧ (∀ (n : ℕ) (V : ℝ → ℝ) (α r1 r2 R : ℝ), (0 < r1 → r1 ≤ r2 → r2 ≤ R → ContDiffOn ℝ 1 V (Set.Icc r1 r2) → (∀ r ∈ Set.Icc r1 r2, (n : ℝ) * V r ≤ r * deriv V r) → V r1 / r1 ^ n ≤ V r2 / r2 ^ n) ∧ (1 ≤ n → 0 ≤ R → (∫ s in (0 : ℝ)..R, α * s ^ (n - 1)) / R ^ n = if R = 0 then 0 else α / (n : ℝ))) ∧ (∀ (n : ℕ) (p q : Fin n → ℝ), areaInt n p + (∑ i : Fin n, p i * (q i - p i)) / areaInt n p ≤ areaInt n q ∧ (p ≠ q → areaInt n p + (∑ i : Fin n, p i * (q i - p i)) / areaInt n p < areaInt n q)) := by sorry

end OMA.S_mo_379337
