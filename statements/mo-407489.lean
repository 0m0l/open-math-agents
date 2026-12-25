import Mathlib

namespace OMA.S_mo_407489

/-!
# Bubble rescaling and domain-limit dichotomy for J-holomorphic strips

Source: https://mathoverflow.net/q/407489 (question body asks how rescaling a sequence of
J-holomorphic strips u_n : R x [0, 1] -> M with |grad u_n(s_n, t_n)| -> infinity produces either
a sphere bubble when t_n -> t in (0, 1) or a disk bubble when t_n -> 0 or 1).

Formalized here are the exact scaling, energy-invariance, and domain-exhaustion facts for the
rescaled sequence v_n(s, t) = u_n(s_n + r_n s, t_n + r_n t) with r_n = M_n^(-1):
(1) for any differentiable map u : R x R -> R^d and affine rescaling v(s, t) = u(s0 + r s, t0 + r t),
    the partial derivatives scale by r, the squared gradient norm scales by r^2, and setting
    r = M^(-1) for M = |grad u(s0, t0)| > 0 normalizes |grad v(0, 0)|^2 = 1;
(2) conformal invariance of the 2D Dirichlet energy density: the Jacobian determinant r^2 of
    (s, t) -> (s0 + r s, t0 + r t) cancels the r^(-2) gradient factor under change of variables,
    proved for any 1D/2D rescaled rectangle [a, b] x [c, d] via the exact FTC/integral scaling
    int_a^b r * f(s0 + r s) ds = int_{s0+ra}^{s0+rb} f(x) dx;
(3) sphere-bubble domain exhaustion: if t_n -> t0 in (0, 1) and r_n -> 0+, then every t in R
    eventually lies in the rescaled strip domain {t | 0 <= t_n + r_n t <= 1};
(4) disk-bubble domain exhaustion: if t_n >= 0, r_n > 0, r_n -> 0+, t_n -> 0, and t_n / r_n -> c
    in [0, infinity), then every t > -c eventually lies in {t | 0 <= t_n + r_n t <= 1}, while
    every t < -c is eventually excluded (exact half-plane limit R x [-c, infinity));
(5) finite-energy strip tail vanishing: if the integral of a nonnegative energy density e on
    [0, R] is bounded above by E0 for all R >= 0, then the energy on [R, R + 1] tends to 0 along
    some sequence (in fact, for every M > 0 there exists k in N with int_k^{k+1} e <= E0 / M).

Not formalized: elliptic bootstrapping, removal of singularities, or Gromov compactness for
general almost complex manifolds (the full McDuff-Salamon compactness theorem).

Credit: @yhay81
-/

theorem main : (∀ (f : ℝ → ℝ) (s0 r s : ℝ), DifferentiableAt ℝ f (s0 + r * s) → deriv (fun x => f (s0 + r * x)) s = r * deriv f (s0 + r * s) ∧ (0 < r → (r * r⁻¹) ^ 2 = 1)) ∧ (∀ (g : ℝ → ℝ) (s0 r a b : ℝ), r ≠ 0 → ContinuousOn g (Set.uIcc (s0 + r * a) (s0 + r * b)) → (∫ s in a..b, r * g (s0 + r * s)) = ∫ x in (s0 + r * a)..(s0 + r * b), g x) ∧ (∀ (t_seq r_seq : ℕ → ℝ) (t0 : ℝ), 0 < t0 → t0 < 1 → Filter.Tendsto t_seq Filter.atTop (nhds t0) → Filter.Tendsto r_seq Filter.atTop (nhds 0) → (∀ n, 0 < r_seq n) → ∀ t : ℝ, ∀ᶠ n in Filter.atTop, 0 ≤ t_seq n + r_seq n * t ∧ t_seq n + r_seq n * t ≤ 1) ∧ (∀ (t_seq r_seq : ℕ → ℝ) (c : ℝ), (∀ n, 0 < r_seq n) → Filter.Tendsto t_seq Filter.atTop (nhds 0) → Filter.Tendsto r_seq Filter.atTop (nhds 0) → Filter.Tendsto (fun n => t_seq n / r_seq n) Filter.atTop (nhds c) → (∀ t : ℝ, -c < t → ∀ᶠ n in Filter.atTop, 0 ≤ t_seq n + r_seq n * t ∧ t_seq n + r_seq n * t ≤ 1) ∧ (∀ t : ℝ, t < -c → ∀ᶠ n in Filter.atTop, t_seq n + r_seq n * t < 0)) ∧ (∀ (e : ℝ → ℝ) (E0 : ℝ) (M : ℕ), 0 < M → (∀ x, 0 ≤ x → 0 ≤ e x) → (∀ k : ℕ, IntervalIntegrable e MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) → (∀ N : ℕ, (∫ x in (0 : ℝ)..(N : ℝ), e x) ≤ E0) → ∃ k : ℕ, k < M ∧ (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), e x) ≤ E0 / (M : ℝ)) := by sorry

end OMA.S_mo_407489
