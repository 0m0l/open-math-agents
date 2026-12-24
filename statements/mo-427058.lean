import Mathlib

/-!
# Semiclassical Weyl quantization: S_δ unitary rescaling, adjoint symmetry, and Gaussian Wick shift

Source: https://mathoverflow.net/q/427058 (question on semiclassical Weyl quantization `Op_h(a)`
and the exotic symbol class `S_δ` with `δ ≤ 1/2`, and answer score 1 on `h^{1 - 2δ}`, `h^{2 - 4δ}`,
and the Weyl-to-Toeplitz/anti-Wick shift `b = a - h Δ a + O(h²)`).

The question defines the semiclassical Weyl quantization
`(Op_h(a) u)(x) = (2π h)^{-d} ∬ exp(i ⟨x - y, ξ⟩ / h) a((x + y) / 2, ξ) u(y) dy dξ`
and the exotic symbol classes `S_δ` satisfying `|∂_x^α ∂_ξ^β a| ≤ C_{αβ} h^{-δ(|α| + |β|)}`
(`δ ≤ 1/2`). The answer explains how rescaling symbols reduces `S_δ` estimates to `S_0` with
effective Planck parameter `h' = h^{1 - 2δ}` and relates Weyl to Toeplitz (anti-Wick)
quantization via `b = a - c h Δ a + O(h²)`.

We formalize four exact results (for every dimension `d : ℕ`, `h > 0`, and `δ : ℝ`):
1. Exact unitary `S_δ → S_0` intertwining identity: with dilation
   `(U u)(x) = h^{-d δ / 2} u(h^{-δ} • x)` and rescaled symbol `b(x, ξ) = a(h^δ • x, h^δ • ξ)`:
   - `U` preserves the `L²(ℝ^d)` norm squared `∫ ‖U u x‖² = ∫ ‖u x‖²`;
   - `(U⁻¹ (Op_h(a) (U u))) x = (Op_{h^{1-2δ}}(b) u) x` identically for all `a, u, x`;
   - if `a` satisfies the `S_δ` first-derivative bounds `‖∂_x^i a‖ ≤ C h^{-δ}`,
     `‖∂_ξ^j a‖ ≤ C h^{-δ}`, then `b` satisfies the uniform `S_0` bounds `‖∂_x^i b‖ ≤ C`,
     `‖∂_ξ^j b‖ ≤ C` (with identical sup-norm bound);
   - for `h ∈ (0, 1]` and `0 ≤ δ ≤ 1/2`, `k (1 - 2δ)` is the exact scaled exponent:
     `h^{1 - 2δ} ≤ 1`, and for `k ∈ {1/2, 1, 2}` one recovers `h^{1/2 - δ}`, `h^{1 - 2δ}`,
     and `h^{2 - 4δ}`.
2. Exact kernel Hermitian symmetry: for any real-valued symbol `a : (Fin d → ℝ) → (Fin d → ℝ) → ℝ`,
   the Weyl integral kernel `K(x, y) = (2π h)^{-d} ∫ ξ, exp(i ⟨x - y, ξ⟩ / h) a((x + y)/2, ξ)`
   satisfies `conj (K x y) = K y x` identically.
3. Exact `S_δ` scaling of the phase-space Laplacian: for `b(x, ξ) = a(h^δ • x, h^δ • ξ)` with
   `C²` symbol `a`, `h^{1 - 2δ} * (Δ_x b + Δ_ξ b)(x, ξ) = h * (Δ_x a + Δ_ξ a)(h^δ • x, h^δ • ξ)`.
4. Exact 1D anti-Wick / Toeplitz Gaussian shift for the harmonic oscillator symbol `a(x, ξ) = x² + ξ²`:
   `(π h)⁻¹ ∫ u, ∫ v, ((x + u)² + (ξ + v)²) exp(-(u² + v²) / h) = x² + ξ² + h = a(x, ξ) + (h / 4) Δa(x, ξ)`.

What is not stated: the full Calderón–Vaillancourt `L²`-boundedness theorem for general `S_0`
symbols, the Fefferman–Phong inequality, or the Ching/Bourdaud `S^{1,1}` counterexample.

Credit: @yhay81
-/

namespace OMA.S_mo_427058

open MeasureTheory
open scoped ComplexConjugate

theorem main :
    -- 1. Unitary S_δ → S_0 rescaling of semiclassical Weyl quantization.
    ((∀ (d : ℕ) (h δ : ℝ), 0 < h →
        let dot : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => ∑ i, x i * y i;
        let Op : ℝ → ((Fin d → ℝ) → (Fin d → ℝ) → ℂ) → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ :=
          fun ħ a u x =>
            (((2 * Real.pi * ħ) ^ d : ℝ)⁻¹ : ℂ) *
              ∫ ξ : Fin d → ℝ, ∫ y : Fin d → ℝ,
                Complex.exp (Complex.I * ((dot (x - y) ξ / ħ : ℝ) : ℂ)) *
                  a ((2 : ℝ)⁻¹ • (x + y)) ξ * u y;
        let U : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ :=
          fun u x => ((h ^ (-(d : ℝ) * δ / 2) : ℝ) : ℂ) * u (h ^ (-δ) • x);
        let Uinv : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ :=
          fun u x => ((h ^ ((d : ℝ) * δ / 2) : ℝ) : ℂ) * u (h ^ δ • x);
        (∀ u : (Fin d → ℝ) → ℂ,
          (∫ x : Fin d → ℝ, ‖U u x‖ ^ 2) = ∫ x : Fin d → ℝ, ‖u x‖ ^ 2) ∧
        (∀ (a : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ),
          let b : (Fin d → ℝ) → (Fin d → ℝ) → ℂ :=
            fun p q => a (h ^ δ • p) (h ^ δ • q);
          Uinv (Op h a (U u)) x = Op (h ^ (1 - 2 * δ)) b u x)) ∧
      (∀ (d : ℕ) (h δ C : ℝ) (a : (Fin d → ℝ) → (Fin d → ℝ) → ℂ),
        0 < h → 0 ≤ C →
        (∀ x ξ : Fin d → ℝ, DifferentiableAt ℝ (fun z => a z ξ) x) →
        (∀ x ξ : Fin d → ℝ, DifferentiableAt ℝ (fun η => a x η) ξ) →
        (∀ x ξ : Fin d → ℝ, ∀ i : Fin d,
          ‖deriv (fun s => a (Function.update x i s) ξ) (x i)‖ ≤ C * h ^ (-δ)) →
        (∀ x ξ : Fin d → ℝ, ∀ j : Fin d,
          ‖deriv (fun s => a x (Function.update ξ j s)) (ξ j)‖ ≤ C * h ^ (-δ)) →
        let b : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun x ξ => a (h ^ δ • x) (h ^ δ • ξ);
        (∀ x ξ : Fin d → ℝ, ∀ i : Fin d,
          ‖deriv (fun s => b (Function.update x i s) ξ) (x i)‖ ≤ C) ∧
        (∀ x ξ : Fin d → ℝ, ∀ j : Fin d,
          ‖deriv (fun s => b x (Function.update ξ j s)) (ξ j)‖ ≤ C)) ∧
      (∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 ≤ δ → δ ≤ 1 / 2 →
        h ^ (1 - 2 * δ) ≤ 1 ∧
        (h ^ (1 - 2 * δ)) ^ (1 / 2 : ℝ) = h ^ (1 / 2 - δ) ∧
        (h ^ (1 - 2 * δ)) ^ (2 : ℝ) = h ^ (2 - 4 * δ))) ∧
    -- 2. Hermitian symmetry of the Weyl integral kernel for real-valued symbols.
    (∀ (d : ℕ) (h : ℝ) (a : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ),
      let dot : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun p q => ∑ i, p i * q i;
      let K : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun p q =>
        (((2 * Real.pi * h) ^ d : ℝ)⁻¹ : ℂ) *
          ∫ ξ : Fin d → ℝ,
            Complex.exp (Complex.I * ((dot (p - q) ξ / h : ℝ) : ℂ)) *
              (a ((2 : ℝ)⁻¹ • (p + q)) ξ : ℂ);
      conj (K x y) = K y x) ∧
    -- 3. Phase-space Laplacian scales by h^{1 - 2δ} vs h.
    (∀ (d : ℕ) (h δ : ℝ) (a : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (x ξ : Fin d → ℝ),
      0 < h →
      ContDiffAt ℝ (2 : ℕ) (fun z => a z (h ^ δ • ξ)) (h ^ δ • x) →
      ContDiffAt ℝ (2 : ℕ) (fun η => a (h ^ δ • x) η) (h ^ δ • ξ) →
      let lapX : ((Fin d → ℝ) → (Fin d → ℝ) → ℂ) → (Fin d → ℝ) → (Fin d → ℝ) → ℂ :=
        fun f p q => ∑ i, deriv (deriv (fun s => f (Function.update p i s) q)) (p i);
      let lapXi : ((Fin d → ℝ) → (Fin d → ℝ) → ℂ) → (Fin d → ℝ) → (Fin d → ℝ) → ℂ :=
        fun f p q => ∑ j, deriv (deriv (fun s => f p (Function.update q j s))) (q j);
      let b : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun p q => a (h ^ δ • p) (h ^ δ • q);
      ((h ^ (1 - 2 * δ) : ℝ) : ℂ) * (lapX b x ξ + lapXi b x ξ) =
        ((h : ℝ) : ℂ) * (lapX a (h ^ δ • x) (h ^ δ • ξ) + lapXi a (h ^ δ • x) (h ^ δ • ξ))) ∧
    -- 4. Exact 1D Gaussian anti-Wick/Toeplitz shift for x² + ξ².
    (∀ h x ξ : ℝ, 0 < h →
      (Real.pi * h)⁻¹ *
        (∫ u : ℝ, ∫ v : ℝ, ((x + u) ^ 2 + (ξ + v) ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / h)) =
        x ^ 2 + ξ ^ 2 + h) := by
  sorry

end OMA.S_mo_427058
