import Mathlib

/-!
# Uniqueness for porous-medium flow with fractional pressure

Source: https://arxiv.org/abs/1001.0410
Credit: @nlhoahiep

Question, as the problem states it: for `d ≥ 2`, `s ∈ (0,1)`, `T > 0` and a nonnegative, bounded,
compactly supported `u₀`, for the Cauchy problem `∂ₜu = ∇·(u ∇p)`, `p = (−Δ)^{-s}u`, `u(·,0) = u₀`,
"must any two bounded weak solutions agree almost everywhere on `Q_T`?"

Conventions:
* Space is `E d = EuclideanSpace ℝ (Fin d)`; a solution is `u : E d → ℝ → ℝ`, written `u x t`.
* `(−Δ)^{-s}` is the Riesz potential, i.e. convolution with `c(d,s) ‖x − y‖^{2s − d}`, where
  `c(d,s) = Γ(d/2 − s) / (4^s π^{d/2} Γ(s))` is the constant of the multiplier `|ξ|^{-2s}`;
  `pressure` applies it at each time.
* `IsWeakGrad u q` says the vector field `q` is the spatial gradient of the pressure in the weak
  sense tested on `C¹` functions of compact support: `∫ p ∂ᵢφ = −∫ qᵢ φ` at each time, with
  `∂ᵢφ` the derivative in the direction `EuclideanSpace.single i 1`. "Its pressure belongs to
  `L¹(0,T;W^{1,1}_loc)`" is this, together with local integrability of `p` and `q` in space for
  almost every time, and `u ∇p ∈ L¹(Q_T)` is integrability of `fun (x, t) => u x t * q x t i`.
* `IsBoundedWeakSolution` collects the problem's conditions: `u ≥ 0` almost everywhere,
  `u ∈ L^∞(0,T;L¹) ∩ L^∞(Q_T)`, the pressure conditions above, and the stated identity for every
  `φ ∈ C^∞_c(ℝ^d × [0,T))` — here `φ : E d → ℝ → ℝ` smooth with compact support and `φ x t = 0`
  for `t ≥ T`, which is what support in `[0, T)` means for the identity.

`main` states the positive answer (uniqueness). Its negation (two bounded weak solutions that differ
on a set of positive measure) is the negative answer.
-/

namespace OMA.S_uniqueness_porous_medium_flow_fractional_pressure

open MeasureTheory

/-- Space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The constant of the Riesz potential of order `2s` in dimension `d`. -/
noncomputable def rieszConst (d : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 - s) / (4 ^ s * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma s)

/-- The fractional pressure `p = (−Δ)^{-s}u` at time `t`. -/
noncomputable def pressure (d : ℕ) (s : ℝ) (u : E d → ℝ → ℝ) (x : E d) (t : ℝ) : ℝ :=
  rieszConst d s * ∫ y, u y t * ‖x - y‖ ^ (2 * s - (d : ℝ))

/-- `q` is the weak spatial gradient of the pressure at time `t`. -/
def IsWeakGrad (d : ℕ) (s : ℝ) (u : E d → ℝ → ℝ) (q : E d → ℝ → Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ (φ : E d → ℝ) (i : Fin d), ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x, pressure d s u x t * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x, q x t i * φ x

/-- `φ` is a test function on `ℝ^d × [0, T)`. -/
def IsTest (d : ℕ) (T : ℝ) (φ : E d → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun z : E d × ℝ => φ z.1 z.2) ∧
    HasCompactSupport (fun z : E d × ℝ => φ z.1 z.2) ∧ ∀ x, ∀ t, T ≤ t → φ x t = 0

/-- `u`, with pressure gradient `q`, is a bounded weak solution with initial datum `u₀`. -/
def IsBoundedWeakSolution (d : ℕ) (s T : ℝ) (u₀ : E d → ℝ) (u : E d → ℝ → ℝ)
    (q : E d → ℝ → Fin d → ℝ) : Prop :=
  (∀ x, ∀ t, 0 ≤ u x t) ∧
  (∃ M : ℝ, ∀ x, ∀ t, u x t ≤ M) ∧
  (∃ C : ℝ, ∀ t ∈ Set.Ioo 0 T, Integrable (fun x => u x t) ∧ ∫ x, u x t ≤ C) ∧
  (∀ᵐ t, t ∈ Set.Ioo 0 T → IsWeakGrad d s u q t) ∧
  (∀ i, Integrable (fun z : E d × ℝ => u z.1 z.2 * q z.1 z.2 i)
    (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) ∧
  ∀ φ : E d → ℝ → ℝ, IsTest d T φ →
    (∫ t in (0 : ℝ)..T, ∫ x, (u x t * deriv (fun r => φ x r) t
        - ∑ i, u x t * q x t i * fderiv ℝ (fun y => φ y t) x (EuclideanSpace.single i 1)))
      + ∫ x, u₀ x * φ x 0 = 0

/-- Bounded weak solutions of the fractional-pressure porous-medium equation are unique. -/
theorem main : ∀ (d : ℕ) (s T : ℝ), 2 ≤ d → s ∈ Set.Ioo (0 : ℝ) 1 → 0 < T →
    ∀ u₀ : E d → ℝ, (∀ x, 0 ≤ u₀ x) → (∃ M, ∀ x, u₀ x ≤ M) → HasCompactSupport u₀ →
      ∀ u v q r, IsBoundedWeakSolution d s T u₀ u q → IsBoundedWeakSolution d s T u₀ v r →
        ∀ᵐ z : E d × ℝ, z.2 ∈ Set.Ioo 0 T → u z.1 z.2 = v z.1 z.2 := by
  sorry

end OMA.S_uniqueness_porous_medium_flow_fractional_pressure
