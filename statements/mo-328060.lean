import Mathlib

/-!
# What is the meaning of the "constant term of Eisenstein series" in terms of Fourier analysis

Source: https://mathoverflow.net/q/328060
Claim location: Question body (constant term `E_{P'}(g, φ) = ∫_{N'(ℚ)\N'(𝔸)} E(n'g, φ) dn'`,
asking when it is the constant term of an honest Fourier expansion on `(𝔸/ℚ)^d`, with the
`GL₂` Borel case `N ≅ 𝔾_a` as the motivating example).

Conventions mapped to Mathlib:
- `intervalIntegral` on `ℝ / ℤ` (represented by `1`-periodic continuous functions `f : ℝ → ℂ`
  integrated over `[0, 1]`).
- For an abelian unipotent radical `N ≅ 𝔾_a^d` (including `GL₂` Borel `d = 1`), the constant
  term `∫_{x ∈ [0,1]^d} f(x) dx` is literally the `0`-th Fourier coefficient.
- For a non-abelian unipotent radical, the canonical example is the `3 × 3` Heisenberg group
  `U₃(R)` of upper unitriangular matrices `heis x y z = ![![1, x, z], [0, 1, y], [0, 0, 1]]`
  inside `GL₃(R)`: its center is `Z = {heis 0 0 z} ≅ 𝔾_a`, its abelianization is `U₃/Z ≅ 𝔾_a^2`,
  and `U₃(ℤ)` acts on the left via `heisAct`.

What is proved:
1. Exact `GL₂` Borel case (`N ≅ 𝔾_a`): for any `f : ℝ → ℂ`, `∫ x in 0..1, f x` equals the
   `0`-th Fourier coefficient `∫ x in 0..1, f x * exp(-2πi · 0 · x)`, and every nonzero Fourier
   mode `exp(2πi m x)` (`m : ℤ, m ≠ 0`) integrates to `0` over `[0, 1]`.
2. General abelian unipotent radical `𝔾_a^d`: any nonzero frequency vector `m : Fin d → ℤ`
   (`∃ j, m j ≠ 0`) integrates to `0` over `[0, 1]^d`.
3. Non-abelian `GL₃` Heisenberg unipotent group `U₃(ℝ)`: group multiplication law, `det = 1`,
   central commutator `[heis x₁ y₁ z₁, heis x₂ y₂ z₂] = heis 0 0 (x₁ y₂ - x₂ y₁)`, and
   non-abelian witness `heis 1 0 0 * heis 0 1 0 ≠ heis 0 1 0 * heis 1 0 0`.
4. Iterated abelian Fourier realization for ANY continuous left-`U₃(ℤ)`-invariant function
   `F : ℝ × ℝ × ℝ → ℂ`: `F` is `1`-periodic in `z`, and its central `0`-th Fourier coefficient
   `F₁(x, y) := ∫ z in 0..1, F(x, y, z)` is genuinely `1`-periodic in BOTH `x` and `y`.
5. Explicit witness `heisTwist x y z = sin²(π x) * exp(2πi (z - ⌊x⌋ y)) + 1`:
   continuous everywhere on `ℝ³`, left-`U₃(ℤ)`-invariant, NOT `1`-periodic in `x`
   (`heisTwist (3/2) (1/2) 0 ≠ heisTwist (1/2) (1/2) 0`), yet its central `0`-th Fourier
   coefficient is identically `1` (hence `1`-periodic in both `x` and `y`).

Not formalized: general adelic quotient `N'(ℚ) \ N'(𝔸)` measure theory or Whittaker expansions
for general reductive groups `G`.

Credit: @yhay81
-/

namespace OMA.S_mo_328060

open Real Complex

/-- Upper unitriangular `3 × 3` Heisenberg matrix `[[1, x, z], [0, 1, y], [0, 0, 1]]`. -/
def heis (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, x, z;
     0, 1, y;
     0, 0, 1]

/-- Left action of `U₃(ℤ)` on `ℝ × ℝ × ℝ` corresponding to `heis a b c * heis x y z`. -/
def heisAct (a b c : ℤ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + a, p.2.1 + b, p.2.2 + c + a * p.2.1)

/-- Explicit continuous left-`U₃(ℤ)`-invariant function on `U₃(ℝ)` that is NOT `1`-periodic in `x`. -/
noncomputable def heisTwist (x y z : ℝ) : ℂ :=
  ((Real.sin (Real.pi * x)) ^ 2 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((z - (⌊x⌋ : ℝ) * y : ℝ) : ℂ)) + 1

theorem main :
    (∀ f : ℝ → ℂ,
      (∫ x in (0 : ℝ)..1, f x) =
        ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (x : ℂ))) ∧
    (∀ m : ℤ, m ≠ 0 →
      (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) = 0) ∧
    (∀ (d : ℕ) (m : Fin d → ℤ), (∃ j : Fin d, m j ≠ 0) →
      (∏ j : Fin d, ∫ x in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (x : ℂ))) = 0) ∧
    (∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      heis x₁ y₁ z₁ * heis x₂ y₂ z₂ = heis (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂) ∧
      (heis x₁ y₁ z₁).det = 1 ∧
      heis x₁ y₁ z₁ * heis x₂ y₂ z₂ * (heis (-x₁) (-y₁) (-z₁ + x₁ * y₁)) *
        (heis (-x₂) (-y₂) (-z₂ + x₂ * y₂)) =
        heis 0 0 (x₁ * y₂ - x₂ * y₁)) ∧
    heis 1 0 0 * heis 0 1 0 ≠ heis 0 1 0 * heis 1 0 0 ∧
    (∀ F : ℝ × ℝ × ℝ → ℂ, Continuous F →
      (∀ (a b c : ℤ) (p : ℝ × ℝ × ℝ), F (heisAct a b c p) = F p) →
      let F₁ : ℝ × ℝ → ℂ := fun q ↦ ∫ z in (0 : ℝ)..1, F (q.1, q.2, z)
      (∀ x y z : ℝ, F (x, y, z + 1) = F (x, y, z)) ∧
      (∀ x y : ℝ, F₁ (x + 1, y) = F₁ (x, y)) ∧
      (∀ x y : ℝ, F₁ (x, y + 1) = F₁ (x, y))) ∧
    (Continuous (fun p : ℝ × ℝ × ℝ ↦ heisTwist p.1 p.2.1 p.2.2) ∧
      (∀ (a b c : ℤ) (p : ℝ × ℝ × ℝ),
        heisTwist (heisAct a b c p).1 (heisAct a b c p).2.1 (heisAct a b c p).2.2 =
          heisTwist p.1 p.2.1 p.2.2) ∧
      heisTwist (3 / 2) (1 / 2) 0 ≠ heisTwist (1 / 2) (1 / 2) 0 ∧
      (∀ x y : ℝ, (∫ z in (0 : ℝ)..1, heisTwist x y z) = 1)) := by
  sorry

end OMA.S_mo_328060
