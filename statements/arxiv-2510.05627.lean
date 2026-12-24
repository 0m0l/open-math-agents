import Mathlib

/-!
# Volume Functions and Boundary Data of 3D Hyperbolic Manifolds: Schlafli Legendre Transform and Gradient Bounds

Source: https://arxiv.org/abs/2510.05627
(Jean-Marc Schlenker, "Volume functions and boundary data of 3-dimensional hyperbolic manifolds":
Section 2.1 equations `eq:sem` and `eq:HE`, Section 2.2 Bonahon-Schlafli formula
`eq:bonahon-schafli` and dual Bonahon-Schlafli formula `eq:bs-dual`, and Section 3.3
Weil-Petersson gradient bound `eq:gradient`.)

Conventions mapped to Mathlib:
- The Legendre transform between `V_C` and dual volume `V^*_C = V_C - (1/2) L_m(l)` is
  formalized for finite-dimensional bilinear pairings `L(m, l) = ∑ i : Fin k, m i * l i` along a
  differentiable 1-parameter deformation `t ↦ (m t, l t)`.
- The traceless second fundamental form `II₀ = II - (tr II / 2) • 1` on a surface is formalized
  for `2 × 2` real matrices with the Frobenius inner product `frob A B = (Aᵀ * B).trace`.
- The source compares `eq:sem` (`V̇ = -½ ∫ Ḣ + ½ ⟨İ, II⟩ da`) with `eq:HE`
  (`V̇ + ½ ℋ̇ = -¼ ∫ ⟨İ, II₀⟩ da`); we record the exact algebraic identities relating `frob dI II`,
  `frob dI II₀`, and the area-element variation `½ H tr dI`.
- The Weil-Petersson gradient bound `eq:gradient` is combined with the mean-value theorem to
  yield the global Lipschitz bound along any differentiable path of bounded speed, and evaluated
  for a closed surface of genus `g ≥ 2` (`χ = 2 - 2g`).

Not stated:
- Hyperbolic 3-manifolds, convex cores, measured bending laminations, Ahlfors-Bers theory,
  renormalized volume, the proof of `eq:gradient` itself (taken as an explicit derivative bound
  hypothesis), the universal Liouville action, Loewner energy, and Lorentzian analogues.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2510_05627

open Matrix

def frob (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Aᵀ * B).trace

noncomputable def traceless (II : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  II - (II.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def wpGradConst (χ : ℤ) : ℝ :=
  3 * Real.sqrt (Real.pi * |(χ : ℝ)| / 2)

def MainClaim : Prop :=
  (∀ (k : ℕ) (V : ℝ → ℝ) (m l : ℝ → Fin k → ℝ) (m' l' : Fin k → ℝ) (t : ℝ),
    (∀ i : Fin k, HasDerivAt (fun s => m s i) (m' i) t) →
    (∀ i : Fin k, HasDerivAt (fun s => l s i) (l' i) t) →
    HasDerivAt V ((1 / 2) * ∑ i : Fin k, m t i * l' i) t →
    HasDerivAt (fun s => V s - (1 / 2) * ∑ i : Fin k, m s i * l s i)
      (-(1 / 2) * ∑ i : Fin k, m' i * l t i) t) ∧
  (∀ (k : ℕ) (Vstar : ℝ → ℝ) (m l : ℝ → Fin k → ℝ) (m' l' : Fin k → ℝ) (t : ℝ),
    (∀ i : Fin k, HasDerivAt (fun s => m s i) (m' i) t) →
    (∀ i : Fin k, HasDerivAt (fun s => l s i) (l' i) t) →
    HasDerivAt Vstar (-(1 / 2) * ∑ i : Fin k, m' i * l t i) t →
    HasDerivAt (fun s => Vstar s + (1 / 2) * ∑ i : Fin k, m s i * l s i)
      ((1 / 2) * ∑ i : Fin k, m t i * l' i) t) ∧
  (∀ (II dI : Matrix (Fin 2) (Fin 2) ℝ),
    let H := II.trace
    let II₀ := traceless II
    II₀.trace = 0 ∧
    frob 1 II₀ = 0 ∧
    frob dI II₀ = frob dI II - (H / 2) * dI.trace ∧
    frob II II = frob II₀ II₀ + H ^ 2 / 2 ∧
    H ^ 2 / 2 ≤ frob II II ∧
    ∀ dH : ℝ,
      (-(1 / 2) * dH - (1 / 4) * frob dI II - (1 / 8) * H * dI.trace) +
        (1 / 2) * (dH + (1 / 2) * H * dI.trace) =
        -(1 / 4) * frob dI II₀) ∧
  (∀ (g : ℕ), 2 ≤ g →
    let χ : ℤ := 2 - 2 * (g : ℤ)
    wpGradConst χ = 3 * Real.sqrt (Real.pi * ((g : ℝ) - 1)) ∧ 0 < wpGradConst χ) ∧
  (∀ (χ : ℤ) (V : ℝ → ℝ) (a b v : ℝ),
    a ≤ b → 0 ≤ v →
    (∀ t ∈ Set.Icc a b, HasDerivAt V (deriv V t) t) →
    (∀ t ∈ Set.Icc a b, |deriv V t| ≤ wpGradConst χ * v) →
    |V b - V a| ≤ wpGradConst χ * v * (b - a))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2510_05627
