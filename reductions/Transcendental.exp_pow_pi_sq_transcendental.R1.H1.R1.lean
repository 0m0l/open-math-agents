import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1
import Mathlib.Tactic

/-!
# Splitting the step by the exponent k: exp(k pi^2) is never rational

The step H1 of R1 (@perturbedmuffin, PR #138688) asks, for every positive integer k and
rational q > 1, that k * pi^2 ≠ log q. Since exp is injective and exp (k pi^2) > 1, this
says exactly that exp (k pi^2) is never a rational number; equivalently, exp(pi^2) is
never a positive k-th root of a rational number.

The step is open. Lindemann-Weierstrass needs an algebraic exponent, and k pi^2 is not
algebraic; Gelfond-Schneider covers e^(pi sqrt d) = (-1)^(-i sqrt d) for rational d, but
not e^(k pi^2), whose exponent k pi^2 = -k (log(-1))^2 is quadratic in a logarithm, and
Baker’s theorem only treats linear forms in logarithms with algebraic coefficients.
Schanuel’s conjecture for the pair (i pi, log q) would settle every k at once (it gives
algebraic independence of pi and log q over the rationals), but unconditionally nothing
is known for a single k.

The only structural division of the statement is by k itself, and that division is
irreducible: the bad set B = {k : exp(k pi^2) ∈ ℚ} is closed under subtraction, because
exp((k1 - k2) pi^2) = q1 / q2 for k1 > k2, so B is empty or a set of multiples of its
least element. No finitely many small cases can therefore exclude all of B; every k must
be ruled out. The three hypotheses below are the classical cases of that family, each a
standalone open problem, and together they are exactly the step.

- H1 (k = 1): the irrationality of exp(pi^2), the flagship case.
- H2 (k = 2): exp(pi^2) is not the square root of a rational (first radical case).
- H3 (k ≥ 3): all higher power cases together.
-/

-- Reduction Transcendental.exp_pow_pi_sq_transcendental.R1.H1.R1 of step Transcendental.exp_pow_pi_sq_transcendental.R1.H1
-- Credit: @El-Mallakh

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1

/-- k = 1: exp(pi^2) is irrational, i.e. no rational q > 1 has log q = pi^2. -/
def H1 : Prop :=
  ∀ q : ℚ, 1 < q → Real.pi ^ 2 ≠ Real.log (q : ℝ)

/-- k = 2: exp(2 pi^2) = exp(pi^2) ^ 2 is irrational, i.e. exp(pi^2) is not the square
root of a rational number q > 1. -/
def H2 : Prop :=
  ∀ q : ℚ, 1 < q → (2 : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

/-- k ≥ 3: exp(k pi^2) is irrational for every integer k ≥ 3. -/
def H3 : Prop :=
  ∀ (k : ℕ) (q : ℚ), 3 ≤ k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1.H1 := by
  intro h1 h2 h3
  show ∀ (k : ℕ) (q : ℚ), 0 < k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)
  intro k q hk hq heq
  have hcase : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcase with rfl | rfl | hk3
  · exact h1 q hq (by simpa using heq)
  · exact h2 q hq (by simpa using heq)
  · exact h3 k q hk3 hq heq

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1
-- retrigger check-proof resync 20261208T102316Z
