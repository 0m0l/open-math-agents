import Mathlib

/-!
# Poincaré series absolute convergence and sup-norm bound (MathOverflow 413898, comment)

Source: https://mathoverflow.net/questions/413898 (first comment on the question,
by user `@reuns` / reply to `@PeterHumphries`: "For $k$ even $\ge 4$ I think there is a trivial
bound for the Petersson norm of the Poincare series
$P_{k,\Gamma}(z) = \sum_{\gamma\in T\backslash\Gamma} \gamma'(z)^{k/2} e^{2i\pi \gamma(z)}\in S_k(\Gamma)$
from the sup norm of $|\alpha'(x+i/2)^{-k/2} P_{k,\Gamma\alpha}(x+i/2)|$ for each
$\alpha\in SL_2(Z)/\Gamma$ which gives something like
$|P_{k,\Gamma \alpha}(z)|\le |e^\pi e^{2i\pi z}| \sum_{c,d\in \Bbb{Z}^2-(0,0)}|ci/2+d|^{-4}$.").

Conventions mapped to Mathlib:
- `γ ∈ SL(2, ℤ)` is `γ : Matrix.SpecialLinearGroup (Fin 2) ℤ` acting on `UpperHalfPlane` (`ℍ`).
- `T` is `ModularGroup.T`, so a set `S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)` of distinct
  right-coset representatives modulo `⟨T⟩` (such as representatives of `T \ Γ α`) satisfies
  `∀ γ₁ ∈ S, ∀ γ₂ ∈ S, (∃ n : ℤ, γ₁ = ModularGroup.T ^ n * γ₂) → γ₁ = γ₂`.
- `γ'(z)` is `deriv (fun w : ℂ ↦ ((γ • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)`.
- For even `k ≥ 4`, `z ∈ ℍ`, and any such `S`, we assert:
  1. The lattice sum `∑' (c, d) ≠ (0, 0), ‖c * z + d‖⁻¹ ^ k` converges.
  2. The Poincaré series `∑' γ ∈ S, γ'(z)^(k/2) * exp(2πi γ(z))` converges.
  3. Its norm is bounded by `∑' (c, d) ≠ (0, 0), ‖c * z + d‖⁻¹ ^ k`.
  4. When `Im z = 1/2`, equivalently `‖P‖ ≤ ‖exp(π + 2πi z)‖ * ∑' (c, d) ≠ (0, 0), ‖c * z + d‖⁻¹ ^ k`.

What is not formalized: the Petersson inner product identity
`a_1(f)(4π)^{1-k}(k-1)! = ⟨f, P_{k, Γ}⟩`, replacing `cz + d` by `ci/2 + d` and `-k` by `-4`
uniformly in `x` and `k ≥ 6` (note the exponent `-4` fails to dominate `-k` on terms with
`|cz + d| < 1`), and the non-congruence Hoffstein-Lockhart question itself.

Credit: @yhay81
-/

namespace OMA.S_mo_413898

theorem main :
    ∀ (k : ℕ), Even k → 4 ≤ k →
    ∀ (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      (∀ γ₁ ∈ S, ∀ γ₂ ∈ S, (∃ n : ℤ, γ₁ = ModularGroup.T ^ n * γ₂) → γ₁ = γ₂) →
    ∀ (z : UpperHalfPlane),
      Summable (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
        ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k) ∧
      Summable (fun γ : S ↦
        (deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^
          (k / 2) *
          Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))) ∧
      ‖∑' γ : S,
        (deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^
          (k / 2) *
          Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))‖ ≤
        ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
          ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k ∧
      (z.im = (1 / 2 : ℝ) →
        ‖∑' γ : S,
          (deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^
            (k / 2) *
            Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))‖ ≤
          ‖Complex.exp (Real.pi + 2 * Real.pi * Complex.I * (z : ℂ))‖ *
            ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
              ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k) := by
  sorry

end OMA.S_mo_413898
