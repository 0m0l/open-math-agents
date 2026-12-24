import Mathlib

/-!
# Regularity of the approximating sequence for a semilinear elliptic equation with dynamical boundary condition

Source: https://mathoverflow.net/questions/454561

Following Section 2 of Fila, Ishige, Kawakami, Minimal solutions of a semilinear elliptic
equation with a dynamical boundary condition (J. Math. Pures Appl. 105 (2016), 788-809),
let `R^N_+ = {(x', x_N) : x' in R^(N-1), x_N > 0}` for `N >= 2`, with Poisson kernel `P`
and Green function `G`. Given measurable `phi >= 0`, `zeta in C_0^infty(R^N)` with
`0 <= zeta <= 1`, `zeta = 1` on `B(0, 1)`, `zeta = 0` outside `B(0, 2)`, and continuous
nondecreasing `f : R -> R` with `f(0) >= 0`, define `u_0 = 0` and inductively `u_k`.
The question asks whether `u_k(., t) in C^2(R^N_+)` for every `k` and every `t > 0`.
-/

namespace OMA.S_mo_454561

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `R^N` split as `(x', x_N) in R^(N-1) x R`. -/
abbrev Rn (N : ℕ) := (Fin (N - 1) → ℝ) × ℝ

/-- The open upper half-space `R^N_+ = {(x', x_N) : x_N > 0}`. -/
def halfSpace (N : ℕ) : Set (Rn N) := {x | 0 < x.2}

/-- Squared Euclidean norm on `R^N`. -/
def eucSqNorm {N : ℕ} (x : Rn N) : ℝ :=
  (∑ i : Fin (N - 1), (x.1 i) ^ 2) + x.2 ^ 2

/-- Euclidean norm on `R^N`. -/
noncomputable def eucNorm {N : ℕ} (x : Rn N) : ℝ :=
  Real.sqrt (eucSqNorm x)

/-- Reflection across the boundary hyperplane `x_N = 0`. -/
def reflect {N : ℕ} (y : Rn N) : Rn N := (y.1, -y.2)

/-- Surface area `omega_N = 2 pi^(N/2) / Gamma(N/2)` of the unit sphere `S^(N-1)`. -/
noncomputable def sphereArea (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

/-- The Poisson kernel of the upper half-space `R^N_+`. -/
noncomputable def poissonKernel (N : ℕ) (x' : Fin (N - 1) → ℝ) (xN : ℝ) : ℝ :=
  (2 / sphereArea N) * xN /
    ((∑ i : Fin (N - 1), (x' i) ^ 2) + xN ^ 2) ^ ((N : ℝ) / 2)

/-- The Dirichlet Green function of the upper half-space `R^N_+`. -/
noncomputable def greenFun (N : ℕ) (x y : Rn N) : ℝ :=
  if N = 2 then
    (1 / (2 * Real.pi)) * Real.log (eucNorm (x - reflect y) / eucNorm (x - y))
  else
    (1 / (((N : ℝ) - 2) * sphereArea N)) *
      (eucNorm (x - y) ^ (2 - (N : ℝ)) - eucNorm (x - reflect y) ^ (2 - (N : ℝ)))

/-- Scaled cutoff function `zeta_k(x) = zeta(2^(-k) x)`. -/
noncomputable def zetaK {N : ℕ} (ζ : Rn N → ℝ) (k : ℕ) (x : Rn N) : ℝ :=
  ζ (((2 : ℝ) ^ (-(k : ℤ))) • x)

/-- Truncated boundary data `phi_k(y') = zeta_k(y', 0) min(phi(y'), k)`. -/
noncomputable def phiK {N : ℕ} (φ : (Fin (N - 1) → ℝ) → ℝ) (ζ : Rn N → ℝ)
    (k : ℕ) (y' : Fin (N - 1) → ℝ) : ℝ :=
  zetaK ζ k (y', 0) * min (φ y') (k : ℝ)

/-- Truncated nonlinearity `f_k(y, s) = zeta_k(y) min(f(s), k)`. -/
noncomputable def fK {N : ℕ} (f : ℝ → ℝ) (ζ : Rn N → ℝ)
    (k : ℕ) (y : Rn N) (s : ℝ) : ℝ :=
  zetaK ζ k y * min (f s) (k : ℝ)

/-- Inductively defined approximating sequence `u_k(x, t)` for `x in R^N`, `t > 0`. -/
noncomputable def approxU (N : ℕ) (φ : (Fin (N - 1) → ℝ) → ℝ)
    (ζ : Rn N → ℝ) (f : ℝ → ℝ) : ℕ → Rn N → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, x, t =>
      (∫ y' : Fin (N - 1) → ℝ,
        poissonKernel N (x.1 - y') (x.2 + t) * phiK φ ζ (k + 1) y') +
      (∫ y in halfSpace N,
        greenFun N x y * fK f ζ (k + 1) y (approxU N φ ζ f k y t)) +
      (∫ s in Set.Ioo (0 : ℝ) t,
        ∫ y in halfSpace N,
          poissonKernel N (x.1 - y.1) (x.2 + y.2 + t - s) *
            fK f ζ (k + 1) y (approxU N φ ζ f k y s))

theorem main :
    ∀ (N : ℕ), 2 ≤ N →
      ∀ (φ : (Fin (N - 1) → ℝ) → ℝ) (ζ : Rn N → ℝ) (f : ℝ → ℝ),
        Measurable φ →
        (∀ y', 0 ≤ φ y') →
        ContDiff ℝ ∞ ζ →
        HasCompactSupport ζ →
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) →
        (∀ x, eucNorm x < 1 → ζ x = 1) →
        (∀ x, 2 ≤ eucNorm x → ζ x = 0) →
        Continuous f →
        Monotone f →
        0 ≤ f 0 →
        ∀ (k : ℕ) (t : ℝ), 0 < t →
          ContDiffOn ℝ 2 (fun x => approxU N φ ζ f k x t) (halfSpace N) := by
  sorry

end OMA.S_mo_454561
