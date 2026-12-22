import Mathlib

/-!
# Reflection positivity on weighted $L^2$-spaces

Source: https://mathoverflow.net/questions/389420 (S.Z., 5 April 2021)
Credit: @sobrien032

Question (MathOverflow 389420). Write `x = (t, x₁, …, x_{d-1})` for the coordinates of
`x ∈ ℝ^d`, let `ℝ^d_+ = {x ∈ ℝ^d | t > 0}`, and let `θ` be the reflection
`(t, x₁, …, x_{d-1}) ↦ (-t, x₁, …, x_{d-1})`, also acting on functions by `(θ f)(x) = f (θ x)`.
The resolvent `C = (1 - Δ)⁻¹` is known to be reflection positive on `L²(ℝ^d)`, i.e.
`⟨C f, θ f⟩_{L²} ≥ 0` for all `f ∈ C_c^∞(ℝ^d_+)`. The question:
"Fix s ∈ ℝ and set ρ(x) = (1 + ‖x‖)^s where x ∈ ℝ^d. Is C reflection positive on the weighted
L²-space with weight ρ? In other words, is it true that ⟨C f, ρ θ f⟩_{L²} ≥ 0 for all
f ∈ C_c^∞(ℝ^d_+)?"

`main` states the affirmative answer: for every dimension `d ≥ 1`, every `s ∈ ℝ` and every
`f ∈ C_c^∞(ℝ^d_+)`, `⟨C f, ρ θ f⟩_{L²} ≥ 0`.

Conventions and readings:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`, with the Euclidean norm `‖x‖` and Lebesgue measure
  (`volume`). The dimension satisfies `d ≥ 1` (hypothesis `hd : 0 < d`), so that the coordinate
  `t` exists; `t` is the coordinate `x ⟨0, hd⟩` and `x₁, …, x_{d-1}` are the other coordinates.
  `ℝ^d_+` is the open half-space `{x | 0 < x ⟨0, hd⟩}`.
* `θ` is `reflect hd`: it negates the coordinate `t` and keeps the others.
* `C = (1 - Δ)⁻¹` is `resolvent d`: the Fourier multiplier with symbol `(1 + 4π²‖ξ‖²)⁻¹` on the
  Schwartz space `𝓢(ℝ^d, ℂ)`, built with Mathlib's `SchwartzMap.fourierMultiplierCLM`. Mathlib's
  Fourier transform is `𝓕 f (ξ) = ∫ e^{-2πi⟨x, ξ⟩} f(x) dx`; with this normalization `Δ` is the
  Fourier multiplier `-4π²‖ξ‖²` (Mathlib's `SchwartzMap.laplacian_eq_fourierMultiplierCLM`),
  so `1 - Δ` is the multiplier `1 + 4π²‖ξ‖²` and `resolvent d` is its inverse. This is how the
  bounded operator `(1 - Δ)⁻¹` of `L²(ℝ^d)` acts on `C_c^∞(ℝ^d) ⊆ 𝓢(ℝ^d)`.
* `f ∈ C_c^∞(ℝ^d_+)` is a function `f : ℝ^d → ℝ` with `ContDiff ℝ ∞ f` (smooth),
  `HasCompactSupport f` and `tsupport f ⊆ ℝ^d_+`, i.e. a compactly supported smooth function on
  the open half-space, extended by zero. Test functions are real-valued (as for the real scalar
  field of Euclidean field theory, where reflection positivity is stated), so the pairing is a real
  number. `toSchwartz f hf hc` is `f` viewed as a complex-valued Schwartz function, and
  `(resolvent d (toSchwartz f hf hc) x).re` is `(C f)(x)`; `C f` is real-valued because the symbol
  is real and even, so taking the real part discards nothing.
* `ρ` is `weight s`, `ρ(x) = (1 + ‖x‖) ^ s` (real power of a base `≥ 1`).
* `⟨C f, ρ θ f⟩_{L²} = ∫ (C f)(x) ρ(x) f(θ x) dx`, i.e. the inner product of `L²(ℝ^d)` (equivalently
  `⟨C f, θ f⟩` in `L²(ρ dx)`). The integrand is continuous with compact support, so the integral
  is a genuine Lebesgue integral (no junk value).
* `s` ranges over all of `ℝ` and `d` over all dimensions `≥ 1`, as in the question, where both are
  fixed but arbitrary. For `s = 0` the inequality is the known reflection positivity of `C`.
* Nothing is dropped: the phrase about the weighted `L²`-space is restated by the asker as the
  displayed inequality, which is what `main` formalizes (the only comments on the question
  rephrase it as reflection positivity of `ρ C`, the same claim).
-/

open scoped SchwartzMap ContDiff Real

namespace OMA.S_mo_389420

/-- The resolvent `C = (1 - Δ)⁻¹` on `𝓢(ℝ^d, ℂ)`: the Fourier multiplier with symbol
`(1 + 4π²‖ξ‖²)⁻¹` (Mathlib's normalization `𝓕 f (ξ) = ∫ e^{-2πi⟨x, ξ⟩} f(x) dx`). -/
noncomputable def resolvent (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹)

/-- A real-valued smooth compactly supported function, viewed as a complex-valued Schwartz
function (its values are `(f x : ℂ)`). -/
noncomputable def toSchwartz {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

/-- The reflection `θ (t, x₁, …, x_{d-1}) = (-t, x₁, …, x_{d-1})`, where `t = x ⟨0, hd⟩`. -/
noncomputable def reflect {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if i = ⟨0, hd⟩ then -x i else x i)

/-- The weight `ρ(x) = (1 + ‖x‖) ^ s`. -/
noncomputable def weight {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖x‖) ^ s

/-- Weighted reflection positivity of `C = (1 - Δ)⁻¹`: for every `d ≥ 1`, every `s ∈ ℝ` and
every real `f ∈ C_c^∞(ℝ^d_+)`, `⟨C f, ρ θ f⟩_{L²} = ∫ (C f)(x) ρ(x) f(θ x) dx ≥ 0`. -/
theorem main : ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
    tsupport f ⊆ {x | 0 < x ⟨0, hd⟩} →
    0 ≤ ∫ x, (resolvent d (toSchwartz f hf hc) x).re * weight s x * f (reflect hd x) := by
  sorry

end OMA.S_mo_389420
