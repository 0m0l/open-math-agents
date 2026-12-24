import Mathlib

/-!
# Positive scalar curvature via fiber shrinking, `ℍℙ^m` curvature, and spin-cobordism ideals

Source: https://mathoverflow.net/q/339568 (question body: simply-connected spin
manifolds of dimension `n ≥ 5` admit positive scalar curvature iff `α(M) = 0`
in `π_n KO`, equivalently iff spin-cobordant to the total space of an
`ℍℙ^2`-bundle, and why `ℍℙ^2`-bundles carry positive scalar curvature metrics).

Formalized results:
1. O'Neill Riemannian submersion fiber-shrinking theorem (explicit positive
   threshold!): for any submersion curvature profile `R(t) = R_B + t^{-2} R_F - t^2 A`
   with uniform bounds `-B_0 ≤ R_B`, `0 < F_0 ≤ R_F`, and `A ≤ A_0` (`B_0, A_0 ≥ 0`),
   there exists an explicit `t_0 > 0` (`min 1 √(F_0 / (2 (B_0 + A_0 + 1)))`) such
   that `1 < R(t)` (hence `0 < R(t)`) for ALL `0 < t < t_0`!
2. Product-metric scalar curvature positivity and sphere stabilization:
   - `R(M_1 × M_2) = R_1 + R_2 > 0` whenever `R_1 ≥ 0` and `R_2 > 0`.
   - For the round sphere `S^n(r)` (`n ≥ 2`, `r > 0`) with scalar curvature
     `n (n - 1) / r^2`, given ANY lower bound `R_M ≥ -B_0`, there exists `r_0 > 0`
     such that `R(S^n(r) × M) > 0` for all `0 < r < r_0`.
3. Exact standard scalar curvatures of round spheres `S^n` (`n (n - 1)`) and
   quaternionic projective spaces `ℍℙ^m` (`4 m (m + 2)`): strict positivity for
   `n ≥ 2` and `m ≥ 1`, exact value `32` for `ℍℙ^2` and `12` for `ℍℙ^1 = S^4`,
   and vanishing `0` on `S^1` (`n = 1`).
4. Cobordism-ring ideal structure of `ker α`: for any ring homomorphism
   `α : R →+* S` (modeling the Atiyah–Bott–Shapiro orientation `Ω_*^{Spin} → KO_*`),
   if `α(F) = 0`, then `α(x * F) = 0` and `α(F * y) = 0` for all `x, y ∈ R`, and
   `ker α` is closed under addition, negation, and multiplication by `R`.

Not formalized: Stolz's classification of `ker(Ω_*^{Spin} → KO_*)` as the ideal
of `ℍℙ^2`-bundles or the Gromov–Lawson surgery theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_339568

/-- O'Neill scalar curvature `R_B + t^{-2} R_F - t^2 A` of a fiber-shrunk Riemannian submersion. -/
noncomputable def oneillR (RB RF A t : ℝ) : ℝ :=
  RB + t⁻¹ ^ 2 * RF - t ^ 2 * A

/-- Scalar curvature `n (n - 1)` of the unit round `n`-sphere `S^n`. -/
noncomputable def sphereScal (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1)

/-- Scalar curvature `4 m (m + 2)` of the standard quaternionic projective space `ℍℙ^m`. -/
noncomputable def hpScal (m : ℕ) : ℝ :=
  4 * (m : ℝ) * ((m : ℝ) + 2)

/-- O'Neill fiber-shrinking PSC lemma with explicit threshold, sphere product stabilization, exact `S^n` and `ℍℙ^m` scalar curvatures, and ideal closure of `ker α`. -/
theorem main : (∀ (B₀ F₀ A₀ : ℝ), 0 ≤ B₀ → 0 < F₀ → 0 ≤ A₀ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (RB RF A t : ℝ), -B₀ ≤ RB → F₀ ≤ RF → A ≤ A₀ → 0 < t → t < t₀ → 1 < oneillR RB RF A t) ∧ (∀ (n : ℕ) (B₀ : ℝ), 2 ≤ n → 0 ≤ B₀ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (RM r : ℝ), -B₀ ≤ RM → 0 < r → r < r₀ → 0 < sphereScal n / r ^ 2 + RM) ∧ (∀ (n m : ℕ), (2 ≤ n → 0 < sphereScal n) ∧ sphereScal 1 = 0 ∧ (1 ≤ m → 0 < hpScal m) ∧ hpScal 2 = 32 ∧ hpScal 1 = 12) ∧ (∀ (R S : Type) [CommRing R] [CommRing S] (α : R →+* S) (x y F : R), α F = 0 → α (x * F) = 0 ∧ α (F * y) = 0 ∧ (α x = 0 → α y = 0 → α (x + y) = 0 ∧ α (-x) = 0)) := by sorry

end OMA.S_mo_339568
