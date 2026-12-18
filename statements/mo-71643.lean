import Mathlib

/-!
# Are these two antidifferences of `tan x` equal?

Source: https://mathoverflow.net/questions/71643

The MathOverflow post asks whether two proposed antidifferences (indefinite sums) of `tan x`,

  `f₁(x) = i x - ψ_{e^{2i}}^{(0)}(x + π/2) + C`

and

  `f₂(x) = -∑_{k=1}^∞ (ψ(k π - π/2 + 1 - x) + ψ(k π - π/2 + x) - ψ(k π - π/2 + 1) - ψ(k π - π/2)) + C`,

are equal (up to an additive constant), and if not, what their difference is — noting that
computer algebra systems cannot numerically evaluate the `q`-digamma function `ψ_q^{(0)}` at
`q = e^{2i}` where `|q| = 1`.

This file formalizes the full resolution of the question:

1. **Divergence of the conventional `q`-digamma series at `q = e^{2i}`:**
   For `|q| < 1` with `q = exp w`, the standard series is
   `ψ_q(z) = -log(1 - q) + w ∑_{n=0}^∞ exp(w (n + z)) / (1 - exp(w (n + z)))`.
   At `w = 2i` (`q = e^{2i}`), this series diverges for every `z ∈ ℂ`.

2. **Convergence, antidifference property, and exact `π`-shift of `f₂`:**
   Away from the discrete real pole set `f₂Poles`, the series defining `f₂(z)` converges
   absolutely, satisfies `f₂(z + 1) - f₂(z) = tan z`, and satisfies the exact `π`-shift formula
   `f₂(z + π) - f₂(z) = -π cot(π²/2 + π z)`.

3. **Radial regularization `q = r e^{2i} → e^{2i}` (`r → 1⁻`) on the upper half-plane `Im z > 0`:**
   Setting `f₁Reg r z = i z - ψ_{r e^{2i}}(z + π/2)`, for every `z` with `0 < z.im`:
   * `f₁Reg r (z + 1) - f₁Reg r z → tan z` as `r → 1⁻`;
   * `f₁Reg r (z + π) - f₁Reg r z → i π` as `r → 1⁻`;
   * consequently, the `π`-shift of the difference `f₁Reg r - f₂` converges to the nonzero
     1-periodic holomorphic function
     `i π + π cot(π²/2 + π z) = -2 π i ∑_{n=0}^∞ exp(2 π i (n + 1) (π/2 + z))`.

4. **Negative answer to equality:**
   * There is no family of constants `C : ℝ → ℂ` (in particular, no constant `C : ℂ`) such that
     `f₁Reg r z + C r → f₂ z` as `r → 1⁻` for all `z` with `0 < z.im`.
   * For any `π`-periodic interpretation `Ψ : ℂ → ℂ` of `ψ_{e^{2i}}^{(0)}` on the upper
     half-plane, there is no constant `C : ℂ` such that `i z - Ψ (z + π/2) + C = f₂ z`
     for all `z` with `0 < z.im`.
-/

namespace OMA.S_mo_71643

open Filter

/-- The `n`-th term `q^{n+z} / (1 - q^{n+z})` of the `q`-digamma series with `q = exp w`. -/
noncomputable def qDigammaTerm (w z : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (w * ((n : ℂ) + z)) / (1 - Complex.exp (w * ((n : ℂ) + z)))

/-- The standard `q`-digamma function `ψ_q^{(0)}(z)` evaluated at `q = r * exp (2i)` (`0 < r < 1`)
with branch `log q = log r + 2i`. -/
noncomputable def qDigammaReg (r : ℝ) (z : ℂ) : ℂ :=
  -Complex.log (1 - (r : ℂ) * Complex.exp (2 * Complex.I)) +
    ((Real.log r : ℂ) + 2 * Complex.I) *
      ∑' n : ℕ, qDigammaTerm ((Real.log r : ℂ) + 2 * Complex.I) z n

/-- The radially regularized first candidate `f₁(z) = i z - ψ_{r e^{2i}}^{(0)}(z + π/2)`. -/
noncomputable def f₁Reg (r : ℝ) (z : ℂ) : ℂ :=
  Complex.I * z - qDigammaReg r (z + (Real.pi : ℂ) / 2)

/-- The `k`-th summand (indexed from `k = 0`, corresponding to `k + 1 ≥ 1`) in `f₂(z)`. -/
noncomputable def f₂Term (z : ℂ) (k : ℕ) : ℂ :=
  let a : ℂ := ((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2
  Complex.digamma (a + 1 - z) + Complex.digamma (a + z) -
    Complex.digamma (a + 1) - Complex.digamma a

/-- The second candidate antidifference of `tan z`. -/
noncomputable def f₂ (z : ℂ) : ℂ :=
  -∑' k : ℕ, f₂Term z k

/-- The discrete real pole set where one of the digamma arguments in `f₂Term z k` is a
nonpositive integer. -/
def f₂Poles : Set ℂ :=
  {z : ℂ | ∃ k m : ℕ,
    let a : ℂ := ((k : ℂ) + 1) * (Real.pi : ℂ) - (Real.pi : ℂ) / 2
    a + 1 - z = -(m : ℂ) ∨ a + z = -(m : ℂ)}

theorem main :
    -- 1. The conventional q-digamma series diverges at q = e^{2i} for every z ∈ ℂ.
    (∀ z : ℂ, ¬ Summable (qDigammaTerm (2 * Complex.I) z)) ∧
    -- 2. Convergence, antidifference property, and exact π-shift of f₂.
    (∀ z : ℂ, z ∉ f₂Poles → Summable (f₂Term z)) ∧
    (∀ z : ℂ, z ∉ f₂Poles → z + 1 ∉ f₂Poles → f₂ (z + 1) - f₂ z = Complex.tan z) ∧
    (∀ z : ℂ, z ∉ f₂Poles → z + (Real.pi : ℂ) ∉ f₂Poles →
      f₂ (z + (Real.pi : ℂ)) - f₂ z =
        -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z)) ∧
    -- 3. Radial limit of the 1-shift and π-shift of f₁Reg on the upper half-plane,
    --    and the exact nonzero π-shift of the difference f₁Reg - f₂.
    (∀ z : ℂ, 0 < z.im →
      Tendsto (fun r : ℝ => f₁Reg r (z + 1) - f₁Reg r z)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.tan z))) ∧
    (∀ z : ℂ, 0 < z.im →
      Tendsto (fun r : ℝ => f₁Reg r (z + (Real.pi : ℂ)) - f₁Reg r z)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Complex.I * (Real.pi : ℂ)))) ∧
    (∀ z : ℂ, 0 < z.im →
      let Δ : ℂ :=
        Complex.I * (Real.pi : ℂ) +
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * z)
      Tendsto
        (fun r : ℝ => (f₁Reg r (z + (Real.pi : ℂ)) - f₂ (z + (Real.pi : ℂ))) -
          (f₁Reg r z - f₂ z))
        (nhdsWithin 1 (Set.Iio 1)) (nhds Δ) ∧
      Δ ≠ 0 ∧
      Δ = -2 * (Real.pi : ℂ) * Complex.I *
        ∑' n : ℕ,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((n : ℂ) + 1) * ((Real.pi : ℂ) / 2 + z)))) ∧
    -- 4. f₁ and f₂ are not equal up to any constant (neither in the radial limit nor for
    --    any π-periodic interpretation of ψ_{e^{2i}}^{(0)} on the upper half-plane).
    (¬ ∃ C : ℝ → ℂ, ∀ z : ℂ, 0 < z.im →
      Tendsto (fun r : ℝ => f₁Reg r z + C r) (nhdsWithin 1 (Set.Iio 1)) (nhds (f₂ z))) ∧
    (∀ Ψ : ℂ → ℂ,
      (∀ z : ℂ, 0 < z.im → Ψ (z + (Real.pi : ℂ)) = Ψ z) →
      ¬ ∃ C : ℂ, ∀ z : ℂ, 0 < z.im →
        Complex.I * z - Ψ (z + (Real.pi : ℂ) / 2) + C = f₂ z) := by
  sorry

end OMA.S_mo_71643
