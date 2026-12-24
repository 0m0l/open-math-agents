import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lyapunov–Perron Center-Stable Manifold Estimates for Cubic NLKG (mo-363298)

Formalizes the core quantitative estimates behind Nakanishi–Schlag (Theorem 3.22) for the
Lyapunov–Perron center-stable manifold construction of the focusing cubic nonlinear
Klein–Gordon equation `∂_{tt} u - Δ u + u - u^3 = 0`:

1. **Uniform-in-`T` Lyapunov–Perron `L¹(0,T) ∩ L∞(T,∞)` estimate**: for the exponential
   Green's operator
   `λ(t) = e^{-kt} (λ(0) + (1 / (2k)) ∫_0^∞ e^{-ks} N(s) ds) + (1 / (2k)) ∫_0^∞ e^{-k|t-s|} N(s) ds`,
   both the `L¹(0, T)` norm and the `L∞(T, ∞)` bound are controlled by
   `|λ(0)|`, `‖N‖_{L¹(0,T)}`, and `‖N‖_{L∞(T,∞)}` with explicit constants completely
   independent of `T > 0`.
2. **Nonlinearity linearization and continuous bootstrap closure**: explains why higher-order
   powers of `‖λ‖_{L¹(0,T)}` and `‖γ‖_{S_t(0,T)}` do not obstruct the Nakanishi–Schlag bound:
   (a) a priori `L∞` smallness (`|a|, |b| ≤ C₀ ν`) linearizes the cubic nonlinearity
   `3 q (a + b)^2 + (a + b)^3` into `O(ν)(|a| + |b|)` in `L¹(0, T)`, and
   (b) even when quadratic/cubic norm terms `C₃ X(T)^2 + C₄ X(T)^3` are present, any
   continuous norm functional `X : [0, ∞) → [0, ∞)` satisfying the bootstrap inequality closes
   uniformly to `X(T) ≤ 2 C₁ ν` for all `T ≥ 0`.
3. **Necessity of the `L∞(T, ∞)` tail term**: for a forcing `N(s) = M · 1_{(T, ∞)}(s)` that
   vanishes identically on `(0, T)` (`‖N‖_{L¹(0,T)} = 0`), the exact `L¹(0, T)` response is
   `M (1 - e^{-2kT}) / (2 k^3) > 0`, proving that `‖λ‖_{L¹(0,T)}` cannot be bounded by
   `‖N‖_{L¹(0,T)}` alone without including the `(T, ∞)` tail norm.
-/

namespace OMA.S_mo_363298

/-- Pointwise magnitude of the Lyapunov–Perron integral operator for the unstable mode `λ(t)`
with decay rate `k > 0`, initial value `lam0`, and nonlinear forcing `N : ℝ → ℝ`. -/
noncomputable def lpMagnitude (k lam0 : ℝ) (N : ℝ → ℝ) (t : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-k * t)) *
    (ENNReal.ofReal |lam0| +
      ENNReal.ofReal (1 / (2 * k)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|)) +
  ENNReal.ofReal (1 / (2 * k)) *
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)

/-- `L¹(0, T)` norm of a real-valued function on `(0, T)` with respect to Lebesgue measure. -/
noncomputable def l1NormReal (T : ℝ) (N : ℝ → ℝ) : ENNReal :=
  ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal |N t|

/-- Cubic NLKG nonlinearity `N_q(a, b) = 3 q (a + b)^2 + (a + b)^3` for `v = a + b`. -/
def cubicNonlin (q a b : ℝ) : ℝ :=
  3 * q * (a + b) ^ 2 + (a + b) ^ 3

theorem main :
    -- (1) Uniform-in-`T` Lyapunov–Perron `L¹(0, T)` and `L∞(T, ∞)` estimates
    (∀ (k T lam0 M : ℝ) (N : ℝ → ℝ),
      0 < k → 0 < T → 0 ≤ M → Measurable N →
      (∀ s : ℝ, T < s → |N s| ≤ M) →
      (∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k lam0 N t ≤
        ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
        ENNReal.ofReal (3 / (2 * k ^ 2)) * l1NormReal T N +
        ENNReal.ofReal (M / k ^ 3)) ∧
      (∀ t : ℝ, T < t →
        lpMagnitude k lam0 N t ≤
          ENNReal.ofReal |lam0| +
          ENNReal.ofReal (1 / k) * l1NormReal T N +
          ENNReal.ofReal (3 * M / (2 * k ^ 2)))) ∧
    -- (2a) A priori `L∞` smallness linearizes `3 q (a + b)^2 + (a + b)^3` in `L¹(0, T)`
    (∀ (T q C₀ ν : ℝ) (a b : ℝ → ℝ),
      0 ≤ C₀ → 0 ≤ ν → ν ≤ 1 →
      Measurable a → Measurable b →
      (∀ t : ℝ, |a t| ≤ C₀ * ν) →
      (∀ t : ℝ, |b t| ≤ C₀ * ν) →
      l1NormReal T (fun t => cubicNonlin q (a t) (b t)) ≤
        ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
          (l1NormReal T a + l1NormReal T b)) ∧
    -- (2b) Continuous bootstrap closure with quadratic and cubic norm terms
    (∀ (X : ℝ → ℝ) (C₁ C₂ C₃ C₄ ν : ℝ),
      ContinuousOn X (Set.Ici 0) →
      (∀ T : ℝ, 0 ≤ T → 0 ≤ X T) →
      0 < C₁ → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ C₄ → 0 < ν →
      X 0 ≤ C₁ * ν →
      C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2 < 1 / 2 →
      (∀ T : ℝ, 0 ≤ T →
        X T ≤ C₁ * ν + C₂ * ν * X T + C₃ * (X T) ^ 2 + C₄ * (X T) ^ 3) →
      ∀ T : ℝ, 0 ≤ T → X T ≤ 2 * C₁ * ν) ∧
    -- (3) Exact `L¹(0, T)` response to pure `(T, ∞)` tail forcing (necessity of `L∞(T, ∞)`)
    (∀ (k T M : ℝ),
      0 < k → 0 < T → 0 < M →
      let N : ℝ → ℝ := Set.indicator (Set.Ioi T) (fun _ => M)
      l1NormReal T N = 0 ∧
      ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
        ENNReal.ofReal (M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3)) ∧
      0 < ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t) := by
  sorry

end OMA.S_mo_363298
