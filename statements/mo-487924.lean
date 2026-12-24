import Mathlib

/-!
# Multiple Igusa zeta functions and joint congruence-count encoding

Source: https://mathoverflow.net/q/487924
Claim location: Question body (defining the Igusa zeta function `Z_φ(s, χ, f)` and its
multiple generalization `Z_φ(s₁, ..., sᵣ, χ, f₁, ..., fᵣ)` and noting that for `φ = 1_{R^n}`
and `χ = 1`, the multiple Igusa zeta function encodes the joint congruence counts of
`f₁(x) = ⋯ = fᵣ(x) = 0` modulo `π^m` and satisfies rationality in `q^{-s_i}` in the
monomial/coordinate case).

Formalized claims (specialized to `K = ℚ_p`, `R = ℤ_p`, `q = p` prime, `φ = 1_{ℤ_p^n}`, `χ = 1`,
expressed via the exact `p`-adic valuation-strata series over `ZMod (p^M)`):
1. Level-independence of joint congruence densities `c(m₁, m₂) = #{x ∈ (ℤ/p^M ℤ)^n : p^{mᵢ} ∣ fᵢ(x)} / p^{nM}`
   for all `M ≥ max m₁ m₂`, and identification of the diagonal `c(m, m)` with the solution
   density of `f₁(x) = f₂(x) = 0` in `(ℤ/p^m ℤ)^n`.
2. Nonnegativity and exact valuation-stratum interpretation of the bivariate inclusion–exclusion
   measure `μ(m₁, m₂) = c(m₁, m₂) - c(m₁+1, m₂) - c(m₁, m₂+1) + c(m₁+1, m₂+1)`, absolute
   convergence of both `Z_f(s)` (for `Re s > 0`) and `Z_{f₁, f₂}(s₁, s₂)` (for `Re s₁, Re s₂ > 0`),
   and the exact single- and two-variable Igusa–Poincaré series identities.
3. Exact marginal consistency `Z_{f₁, f₂}(s₁, 0) = Z_{f₁}(s₁)` and `Z_{f₁, f₂}(0, s₂) = Z_{f₂}(s₂)`.
4. Exact diagonal product specialization `Z_{f₁, f₂}(s, s) = Z_{f₁ · f₂}(s)` for all `Re s > 0`.
5. Explicit rational closed form for coordinate functions `f₁ = X₀, f₂ = X₁` (`n ≥ 2`):
   `Z_{X₀, X₁}(s₁, s₂) = ((1 - p⁻¹) / (1 - p^{-1-s₁})) · ((1 - p⁻¹) / (1 - p^{-1-s₂}))`.

Not formalized: arbitrary finite extensions `K / ℚ_p`, nontrivial characters `χ`, general
Schwartz–Bruhat functions `φ`, and Igusa's general resolution-of-singularities rationality
theorem for arbitrary systems `(f₁, ..., fᵣ)`.

Conventions: `p` is a prime (`[Fact p.Prime]`); polynomials are in `MvPolynomial (Fin n) ℤ`;
`eval₂ (RingHom.id ℤ)` evaluates integer lifts `(x j).val : ℤ`.
Credit: @yhay81
-/

namespace OMA.S_mo_487924

/-- Normalized density of solutions to `f(x) ≡ 0 (mod p^m)` in `(ℤ / p^m ℤ)^n`. -/
noncomputable def congDensity (p n : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin n) ℤ) (m : ℕ) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → ZMod (p ^ m) ↦
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m))) x f = 0).card : ℝ) /
    ((p : ℝ) ^ (n * m))

/-- Normalized joint density of `p^{m₁} ∣ f₁(x)` and `p^{m₂} ∣ f₂(x)` in `(ℤ / p^M ℤ)^n`. -/
noncomputable def jointDensity2 (p n : ℕ) [Fact p.Prime]
    (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m₁ m₂ M : ℕ) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → ZMod (p ^ M) ↦
      ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
      ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
    ((p : ℝ) ^ (n * M))

/-- The valuation-stratum measure `μ(m₁, m₂)` of `{v_p(f₁(x)) = m₁, v_p(f₂(x)) = m₂}`. -/
noncomputable def stratum2 (p n : ℕ) [Fact p.Prime]
    (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m₁ m₂ : ℕ) : ℝ :=
  let M := max m₁ m₂ + 1
  jointDensity2 p n f₁ f₂ m₁ m₂ M -
    jointDensity2 p n f₁ f₂ (m₁ + 1) m₂ M -
    jointDensity2 p n f₁ f₂ m₁ (m₂ + 1) M +
    jointDensity2 p n f₁ f₂ (m₁ + 1) (m₂ + 1) M

/-- Single-polynomial Igusa zeta series `Z_f(s)` over `ℤ_p^n`. -/
noncomputable def igusaZeta (p n : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin n) ℤ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, ((congDensity p n f m - congDensity p n f (m + 1) : ℝ) : ℂ) *
    (p : ℂ) ^ (-(m : ℂ) * s)

/-- Bivariate multiple Igusa zeta series `Z_{f₁, f₂}(s₁, s₂)` over `ℤ_p^n`. -/
noncomputable def multiIgusaZeta2 (p n : ℕ) [Fact p.Prime]
    (f₁ f₂ : MvPolynomial (Fin n) ℤ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' m : ℕ × ℕ, (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
    ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂))

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime] (f₁ f₂ : MvPolynomial (Fin n) ℤ),
      (∀ m₁ m₂ M₁ M₂ : ℕ, max m₁ m₂ ≤ M₁ → M₁ ≤ M₂ →
        jointDensity2 p n f₁ f₂ m₁ m₂ M₁ = jointDensity2 p n f₁ f₂ m₁ m₂ M₂) ∧
      (∀ m : ℕ,
        jointDensity2 p n f₁ f₂ m m m =
          ((Finset.univ.filter fun x : Fin n → ZMod (p ^ m) ↦
              MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m))) x f₁ = 0 ∧
              MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m))) x f₂ = 0).card : ℝ) /
            ((p : ℝ) ^ (n * m))) ∧
      (∀ m₁ m₂ : ℕ,
        stratum2 p n f₁ f₂ m₁ m₂ =
          ((Finset.univ.filter fun x : Fin n → ZMod (p ^ (max m₁ m₂ + 1)) ↦
              ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ¬ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
              ¬ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
            ((p : ℝ) ^ (n * (max m₁ m₂ + 1))) ∧
        0 ≤ stratum2 p n f₁ f₂ m₁ m₂ ∧
        stratum2 p n f₁ f₂ m₁ m₂ ≤ 1) ∧
      (∀ s : ℂ, 0 < s.re →
        Summable (fun m : ℕ ↦ ((congDensity p n f₁ m - congDensity p n f₁ (m + 1) : ℝ) : ℂ) *
          (p : ℂ) ^ (-(m : ℂ) * s)) ∧
        igusaZeta p n f₁ s =
          1 - (1 - (p : ℂ) ^ (-s)) *
            ∑' m : ℕ, (congDensity p n f₁ (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s)) ∧
      (∀ s₁ s₂ : ℂ, 0 < s₁.re → 0 < s₂.re →
        Summable (fun m : ℕ × ℕ ↦ (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
          ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂))) ∧
        multiIgusaZeta2 p n f₁ f₂ s₁ s₂ =
          1 - (1 - (p : ℂ) ^ (-s₁)) *
              (∑' m₁ : ℕ, (jointDensity2 p n f₁ f₂ (m₁ + 1) 0 (m₁ + 1) : ℂ) *
                (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) -
            (1 - (p : ℂ) ^ (-s₂)) *
              (∑' m₂ : ℕ, (jointDensity2 p n f₁ f₂ 0 (m₂ + 1) (m₂ + 1) : ℂ) *
                (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) +
            (1 - (p : ℂ) ^ (-s₁)) * (1 - (p : ℂ) ^ (-s₂)) *
              (∑' m : ℕ × ℕ, (jointDensity2 p n f₁ f₂ (m.1 + 1) (m.2 + 1) (max m.1 m.2 + 1) : ℂ) *
                ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂)))) ∧
      (Filter.Tendsto (congDensity p n f₂) Filter.atTop (nhds 0) →
        ∀ s₁ : ℂ, 0 < s₁.re → multiIgusaZeta2 p n f₁ f₂ s₁ 0 = igusaZeta p n f₁ s₁) ∧
      (Filter.Tendsto (congDensity p n f₁) Filter.atTop (nhds 0) →
        ∀ s₂ : ℂ, 0 < s₂.re → multiIgusaZeta2 p n f₁ f₂ 0 s₂ = igusaZeta p n f₂ s₂) ∧
      (∀ s : ℂ, 0 < s.re → multiIgusaZeta2 p n f₁ f₂ s s = igusaZeta p n (f₁ * f₂) s) ∧
      (∀ (hn : 2 ≤ n) (s₁ s₂ : ℂ), 0 < s₁.re → 0 < s₂.re →
        multiIgusaZeta2 p n (MvPolynomial.X ⟨0, by omega⟩) (MvPolynomial.X ⟨1, by omega⟩) s₁ s₂ =
          ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s₁))) *
          ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s₂)))) := by
  sorry

end OMA.S_mo_487924
