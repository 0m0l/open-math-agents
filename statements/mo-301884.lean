import Mathlib

/-!
# Poles and residues of the Rankin-Selberg transform from small-`τ₂` asymptotics (MathOverflow 301884)

Source: https://mathoverflow.net/questions/301884 (question body, opening paragraphs:
"The Rankin-Selberg transform can be defined by
$\mathcal{R}(f,s) := \int_0^\infty \tau_2^{s-2} a_0(\tau_2) d\tau_2 = \mathcal{M}(\tau_2^{-1} a_0,s)$
(where $\mathcal{M}$ is the Mellin transform). ...
Suppose that the constant term $a_0(\tau_2) = C_0 \tau_2^{\lambda_0}+C_1 \tau_2^{\lambda_1}+\cdots$
as $\tau_2 \rightarrow 0$. Then the Rankin-Selberg transform gives poles at $s=1-\lambda_j$
with residue $C_j$.").

Conventions mapped to Mathlib:
- `a₀ : ℝ → ℂ` is `MeasureTheory.AEStronglyMeasurable` on `Set.Ioi 0`.
- On `Set.Ioc 0 1`, `a₀ t = (∑ j : Fin N, C j * (t : ℂ) ^ (λ j : ℂ)) + r t`, where `λ : Fin N → ℝ`
  are distinct (`Function.Injective λ`), `∀ j, λ j < μ`, `r : ℝ → ℂ` is `MeasureTheory.AEStronglyMeasurable`
  on `Set.Ioc 0 1`, and `∃ B : ℝ, ∀ t ∈ Set.Ioc 0 1, ‖r t‖ ≤ B * t ^ μ`.
- On `Set.Ioi 1`, `a₀` satisfies the integrability bound
  `IntegrableOn (fun t : ℝ ↦ t ^ (σHi - 2) * ‖a₀ t‖) (Set.Ioi 1)` for some `σHi : ℝ` with
  `∀ j, 1 - λ j < σHi` and `1 - μ < σHi`.
- We define the continuation term
  `H s := (∫ t in Set.Ioc 0 1, (t : ℂ) ^ (s - 2) * r t) + (∫ t in Set.Ioi 1, (t : ℂ) ^ (s - 2) * a₀ t)`
  and assert:
  1. For every `s : ℂ` with `1 - μ < s.re`, `s.re < σHi`, and `∀ j, 1 - λ j < s.re`,
     the Rankin-Selberg integrand `(t : ℂ) ^ (s - 2) * a₀ t` is `IntegrableOn` `Set.Ioi 0`
     and equals `mellin (fun t ↦ (t : ℂ)⁻¹ * a₀ t) s` (since `t^(s-2) * a₀ t = t^(s-1) * (t⁻¹ * a₀ t)`).
  2. On the same half-plane,
     `∫ t in Set.Ioi 0, (t : ℂ) ^ (s - 2) * a₀ t = (∑ j : Fin N, C j / (s - (1 - (λ j : ℂ)))) + H s`.
  3. `H` is continuous on the strip `{s : ℂ | 1 - μ < s.re ∧ s.re < σHi}`.
  4. For every `j₀ : Fin N`, the meromorphic continuation `(∑ j, C j / (s - (1 - λ j))) + H s`
     has a simple pole at `s = 1 - λ j₀` with residue `C j₀`:
     `(s - (1 - λ j₀)) * ((∑ j, C j / (s - (1 - λ j))) + H s) → C j₀` as `s → 1 - λ j₀`, `s ≠ 1 - λ j₀`.

What is not formalized: the converse problem asked in the question (recovering the asymptotic
expansion of `a₀(τ₂)` as `τ₂ → 0` from the poles of `R(f, s)` at zeta zeros) or the unfolding
identity `κ = (π/3) ∫_F f dμ`.

Credit: @yhay81
-/

namespace OMA.S_mo_301884

theorem main :
    ∀ (N : ℕ) (C : Fin N → ℂ) (lam : Fin N → ℝ), Function.Injective lam →
    ∀ (mu sigmaHi B : ℝ), (∀ j : Fin N, lam j < mu) → (∀ j : Fin N, 1 - lam j < sigmaHi) →
      1 - mu < sigmaHi →
    ∀ (a0 r : ℝ → ℂ),
      MeasureTheory.AEStronglyMeasurable a0 (MeasureTheory.volume.restrict (Set.Ioi 0)) →
      MeasureTheory.AEStronglyMeasurable r (MeasureTheory.volume.restrict (Set.Ioc 0 1)) →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, a0 t = (∑ j : Fin N, C j * (t : ℂ) ^ (lam j : ℂ)) + r t) →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖r t‖ ≤ B * t ^ mu) →
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (sigmaHi - 2) * ‖a0 t‖) (Set.Ioi 1) →
      let H : ℂ → ℂ := fun s ↦
        (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * r t) +
        (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 2) * a0 t)
      (∀ s : ℂ, 1 - mu < s.re → s.re < sigmaHi → (∀ j : Fin N, 1 - lam j < s.re) →
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioi 0) ∧
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
          (∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) + H s ∧
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
          (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((t : ℂ)⁻¹ * a0 t))) ∧
      (∀ s0 : ℂ, 1 - mu < s0.re → s0.re < sigmaHi → ContinuousAt H s0) ∧
      (∀ j0 : Fin N, Filter.Tendsto
        (fun s : ℂ ↦ (s - (1 - (lam j0 : ℂ))) *
          ((∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) + H s))
        (nhdsWithin (1 - (lam j0 : ℂ)) {1 - (lam j0 : ℂ)}ᶜ)
        (nhds (C j0))) := by
  sorry

end OMA.S_mo_301884
