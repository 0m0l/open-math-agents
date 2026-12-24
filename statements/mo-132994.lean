import Mathlib

/-!
# Analytic, L-series, and Hecke properties of the extended Kohnen-Zagier Shimura lift

Source: https://mathoverflow.net/questions/132994
Title: Extending the Shimura Lift to Non-Cuspidal Classical Modular Forms of Higher Level
Claim location: Question body, the Kohnen-Zagier modified Shimura lift formula extended
to non-cuspidal forms in M_{k+1/2}^+(4):
  S_D^+(g)(z) = (1/2) L_D(1 - k) a(0)
    + sum_{n >= 1} (sum_{d | n} chi_D(d) d^{k-1} a(n^2 |D| / d^2)) q^n.

Conventions:
- `k : ℕ` with `1 ≤ k`, `D : ℕ` with `1 ≤ D` representing `|D|` for a fundamental
  discriminant with `(-1)^k D_signed > 0`.
- `χ : ℕ → ℂ` is a completely multiplicative function bounded by `1` (`χ 0 = 0`, `χ 1 = 1`,
  `χ (m * n) = χ m * χ n`, `‖χ d‖ ≤ 1`), capturing the Kronecker symbol `d ↦ (D_signed / d)`.
- `L0 : ℂ` represents the constant factor `L_D(1 - k)` in the extended constant term
  `(1/2) * L0 * a 0`.
- `liftCoeff k D χ a n = ∑ d ∈ n.divisors, χ d * d^(k-1) * a ((n/d)^2 * D)` encodes
  the `n`-th Fourier coefficient (`n ≥ 1`), noting `(n / d)^2 * D = n^2 * D / d^2` for `d ∣ n`.
- We prove:
  (1) Absolute convergence of the q-expansion on the upper half-plane, 1-periodicity,
      and convergence to the extended constant term `(1/2) * L0 * a 0` as `Im z → +∞`
      under polynomial coefficient growth `‖a m‖ ≤ C * (m + 1)^A`.
  (2) The exact Dirichlet-series / L-series factorization
      `∑_{n≥1} c(n) n^{-s} = (∑_{d≥1} χ(d) d^{k-1} d^{-s}) * (∑_{m≥1} a(m^2 D) m^{-s})`
      for `Re s > max (2 * A + 2) (k + 1)` (with absolute summability of all three series).
  (3) Exact preservation of Hecke eigenrelations: if `a` satisfies the half-integral-weight
      `T_{p^2}` eigenrelation with eigenvalue `λ` at a prime `p`, then `liftCoeff` satisfies
      the integral-weight `T_p` eigenrelation `c(p n) + [p ∣ n] p^{2k-1} c(n / p) = λ c(n)`
      for all `n ≥ 1`.

What is not formalized:
- Modularity of `S_D^+(g)` for `Γ_0(N)` or extensions to higher odd level `N > 1`.
- The analytic continuation defining `L_D(1 - k)`.

Credit: @yhay81
-/

namespace OMA.S_mo_132994

/-- Fourier coefficient `c(n)` (`n ≥ 1`) of the Kohnen-Zagier Shimura lift `S_D^+(g)`. -/
noncomputable def liftCoeff (k D : ℕ) (χ : ℕ → ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D)

/-- Extended Kohnen-Zagier Shimura lift `S_D^+(g)(z)` including the constant term `(1/2) L0 a(0)`. -/
noncomputable def shimuraLift (k D : ℕ) (χ : ℕ → ℂ) (L0 : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * L0 * a 0 +
    ∑' n : ℕ,
      liftCoeff k D χ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)

theorem main :
    ∀ (k D : ℕ), 1 ≤ k → 1 ≤ D →
    ∀ (χ : ℕ → ℂ), χ 0 = 0 → χ 1 = 1 →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ d : ℕ, ‖χ d‖ ≤ 1) →
    ∀ (L0 : ℂ) (a : ℕ → ℂ) (C : ℝ) (A : ℕ), 0 ≤ C →
      (∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A) →
    (∀ z : ℂ, 0 < z.im →
      Summable (fun n : ℕ ↦
        ‖liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖)) ∧
    (∀ z : ℂ, shimuraLift k D χ L0 a (z + 1) = shimuraLift k D χ L0 a z) ∧
    (∀ x : ℝ, Filter.Tendsto (fun y : ℝ ↦ shimuraLift k D χ L0 a ((x : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds ((1 / 2 : ℂ) * L0 * a 0))) ∧
    (∀ s : ℂ, max (2 * (A : ℝ) + 2) ((k : ℝ) + 1) < s.re →
      Summable (fun n : ℕ ↦ ‖liftCoeff k D χ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun d : ℕ ↦ ‖χ (d + 1) * ((d + 1 : ℕ) : ℂ) ^ (k - 1) / ((d + 1 : ℕ) : ℂ) ^ s‖) ∧
      Summable (fun m : ℕ ↦ ‖a ((m + 1) ^ 2 * D) / ((m + 1 : ℕ) : ℂ) ^ s‖) ∧
      (∑' n : ℕ, liftCoeff k D χ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) =
        (∑' d : ℕ, χ (d + 1) * ((d + 1 : ℕ) : ℂ) ^ (k - 1) / ((d + 1 : ℕ) : ℂ) ^ s) *
        (∑' m : ℕ, a ((m + 1) ^ 2 * D) / ((m + 1 : ℕ) : ℂ) ^ s)) ∧
    (∀ (p : ℕ), p.Prime → ∀ (ev : ℂ),
      (∀ m : ℕ, m ≠ 0 →
        a (p ^ 2 * m ^ 2 * D) +
          (if p ∣ m then 0 else χ p * (p : ℂ) ^ (k - 1) * a (m ^ 2 * D)) +
          (if p ∣ m then (p : ℂ) ^ (2 * k - 1) * a ((m / p) ^ 2 * D) else 0) =
        ev * a (m ^ 2 * D)) →
      ∀ n : ℕ, n ≠ 0 →
        liftCoeff k D χ a (p * n) +
          (if p ∣ n then (p : ℂ) ^ (2 * k - 1) * liftCoeff k D χ a (n / p) else 0) =
        ev * liftCoeff k D χ a n) := by
  sorry

end OMA.S_mo_132994
