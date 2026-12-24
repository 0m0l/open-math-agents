import Mathlib

/-!
# Blow-Up Rescaling of the Second Fundamental Form and the Exact Simons Cone

Source: https://mathoverflow.net/questions/299693
(Question body and answer: if the second fundamental form `A` is uniformly bounded on the regular
set of a locally mass-minimizing `(n - 1)`-current, then the singular set is empty; the answer
sketches rescaling `B_eps(x_0)` to unit size so that `|A_eps| = eps * |A| <= C * eps -> 0`.)

What is formalized here (exact rescaling law and the canonical Simons cone example):
1. Blow-up rescaling of hypersurface graphs `u_eps(y) = eps^(-1) * u(eps * y)` (`eps > 0`):
   - First partial derivatives (gradient / unit normal slope) are strictly scale-invariant:
     `d_i u_eps(y) = d_i u(eps * y)`.
   - Second partial derivatives (Hessian / second fundamental form numerator) scale linearly:
     `d_i d_j u_eps(y) = eps * d_i d_j u(eps * y)`.
   - Hence if `|D^2 u|` is uniformly bounded by `C` on `B_r(0)`, then `|D^2 u_eps(y)| <= C * eps`
     (in squared Frobenius norm `<= C^2 * eps^2`), tending to `0` as `eps -> 0+` (flattening to
     a plane under blow-up, as in the answer).
   - Conversely, for any `1`-homogeneous `C^2` cone function (`u(lam * x) = lam * u(x)` for
     `lam > 0`), `d_i d_j u(eps * x) = eps^(-1) * d_i d_j u(x)`, so any nonzero curvature entry
     blows up to `+infinity` as `eps -> 0+`.
2. Exact Simons cone `C_m = {(x, y) in R^{2m} : sum_{i<m} x_i^2 = sum_{i<m} y_i^2}` (`m >= 2`):
   - Defining function `F(z) = sum_a simonsSign m a * z_a^2` (`+1` for `a < m`, `-1` for `a >= m`)
     has unit normal `nu(z)_a = simonsSign m a * z_a / |z|` with `|nu(z)|^2 = 1` and `z . nu(z) = 0`
     on `C_m \ {0}`.
   - Exact projected shape operator `simonsA m z a b = (s_b * delta_{ab} * |z|^2 - (s_a + s_b) * z_a * z_b) / |z|^3`:
     - Symmetric (`simonsA m z a b = simonsA m z b a`).
     - Annihilates both the normal vector (`sum_a A_{ab} nu_a = 0`) and the radial tangent
       vector (`sum_a A_{ab} z_a = 0`) on `C_m \ {0}`.
     - Exact minimality (vanishing mean curvature): `H = sum_a A_{aa} = 0` identically on `C_m \ {0}`.
     - Exact squared norm: `|A(z)|^2 = sum_{a,b} A_{ab}^2 = 2 * (m - 1) / |z|^2` identically on
       `C_m \ {0}` (matching the eigenvalues `+-1/|z|` each of multiplicity `m - 1`, and `0` twice!).
     - Exact blow-up at the vertex singularity `0`: `|A(eps * z)|^2 = 2 * (m - 1) / (eps^2 * |z|^2) -> +infinity`
       as `eps -> 0+` for every `m >= 2` and `z in C_m \ {0}`!

What is NOT formalized:
- Federer's regularity argument ruling out higher-multiplicity planes and the full GMT compactness
  theorem for locally mass-minimizing integral currents.

Credit: @yhay81
-/

namespace OMA.S_mo_299693

open Filter

noncomputable def pDeriv (d : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

noncomputable def normSq (n : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, (z a) ^ 2

def simonsSign (m : ℕ) (a : Fin (2 * m)) : ℝ :=
  if a.val < m then 1 else -1

noncomputable def simonsNu (m : ℕ) (z : Fin (2 * m) → ℝ) (a : Fin (2 * m)) : ℝ :=
  simonsSign m a * z a / Real.sqrt (normSq (2 * m) z)

noncomputable def simonsA (m : ℕ) (z : Fin (2 * m) → ℝ) (a b : Fin (2 * m)) : ℝ :=
  let r2 := normSq (2 * m) z
  let r := Real.sqrt r2
  ((if a = b then simonsSign m b * r2 else 0) -
    (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3

theorem main : (∀ (d : ℕ) (u : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (i j : Fin d) (ε C : ℝ), 0 < ε → (let uε := fun x => ε⁻¹ * u (ε • x); (pDeriv d i uε y = pDeriv d i u (ε • y)) ∧ (pDeriv d i (pDeriv d j uε) y = ε * pDeriv d i (pDeriv d j u) (ε • y)) ∧ ((∑ a : Fin d, ∑ b : Fin d, (pDeriv d a (pDeriv d b u) (ε • y)) ^ 2) ≤ C ^ 2 → (∑ a : Fin d, ∑ b : Fin d, (pDeriv d a (pDeriv d b uε) y) ^ 2) ≤ (C * ε) ^ 2)) ∧ ((∀ lam : ℝ, 0 < lam → ∀ x : Fin d → ℝ, u (lam • x) = lam * u x) → (pDeriv d i (pDeriv d j u) (ε • y) = ε⁻¹ * pDeriv d i (pDeriv d j u) y) ∧ (pDeriv d i (pDeriv d j u) y ≠ 0 → Tendsto (fun δ : ℝ => |pDeriv d i (pDeriv d j u) (δ • y)|) (nhdsWithin 0 (Set.Ioi 0)) atTop))) ∧ (∀ (m : ℕ) (z : Fin (2 * m) → ℝ), 2 ≤ m → z ≠ 0 → (∑ a : Fin (2 * m), simonsSign m a * (z a) ^ 2 = 0) → (normSq (2 * m) (simonsNu m z) = 1) ∧ (∑ a : Fin (2 * m), z a * simonsNu m z a = 0) ∧ (∀ a b : Fin (2 * m), simonsA m z a b = simonsA m z b a) ∧ (∀ b : Fin (2 * m), ∑ a : Fin (2 * m), simonsA m z a b * simonsNu m z a = 0) ∧ (∀ b : Fin (2 * m), ∑ a : Fin (2 * m), simonsA m z a b * z a = 0) ∧ (∑ a : Fin (2 * m), simonsA m z a a = 0) ∧ (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (simonsA m z a b) ^ 2 = 2 * ((m : ℝ) - 1) / normSq (2 * m) z) ∧ Tendsto (fun ε : ℝ => ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (simonsA m (ε • z) a b) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop) := by sorry

end OMA.S_mo_299693
