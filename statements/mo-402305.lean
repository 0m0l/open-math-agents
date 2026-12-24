import Mathlib

open MeasureTheory

/-!
# Regularity of Solutions to a First-Order Time-Dependent Variational Problem (MO 402305)

Source: https://mathoverflow.net/questions/402305

Given a regular bounded domain `Ω ⊂ ℝ^d` (in particular, a smooth Euclidean open ball
`B(0, r) ⊂ ℝ^d`), `T > 0`, initial datum `φ₀ ∈ H¹(Ω)`, forcing `f ∈ L²(0, T; H¹(Ω))`,
velocity field `V ∈ L²(0, T; H¹(Ω))^d`, and a function `φ ∈ L²(0, T; H¹(Ω))` satisfying
the integrated variational formulation of the transport equation
`∂_t φ + V · ∇φ = f` for almost all `t ∈ (0, T)` and all test functions `v ∈ H¹(Ω)`:
```
∫_Ω (φ(x, t) - φ₀(x)) v(x) dx
  = -∫_0^t ∫_Ω (V(x, s) · ∇φ(x, s)) v(x) dx ds + ∫_0^t ∫_Ω f(x, s) v(x) dx ds,
```
does it necessarily follow that `φ ∈ H¹(0, T; L²(Ω))`?

We formalize the affirmative regularity claim as `OMA.S_mo_402305.main` (which is false,
even on the smooth two-dimensional unit disk `B(0, 1) ⊂ ℝ²` with `T = 1`, `f = 0`,
smooth `φ₀`, and spatially constant `V`).
-/

namespace OMA.S_mo_402305

/-- The Euclidean open ball `{x ∈ ℝ^d | ∑ i, (x i)² < r²}` of radius `r`, a smooth (`C^∞`)
bounded domain in `ℝ^d` for `r > 0`. -/
def euclideanBall (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | ∑ i : Fin d, (x i) ^ 2 < r ^ 2}

/-- `g` is the weak spatial gradient of `u` on `Ω` in `H¹(Ω)`: `u` and all components `g i`
belong to `L²(Ω)`, and integration by parts holds against every smooth (`C^∞`) compactly
supported test function `ψ` with `tsupport ψ ⊆ Ω`. -/
def IsWeakGrad {d : ℕ} (Ω : Set (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  (∀ i : Fin d, MemLp (g i) 2 (volume.restrict Ω)) ∧
  ∀ (ψ : (Fin d → ℝ) → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∀ i : Fin d,
      (∫ x in Ω, u x * fderiv ℝ ψ x (Pi.single i 1)) =
        -(∫ x in Ω, g i x * ψ x)

/-- Membership in the spatial Sobolev space `H¹(Ω)`. -/
def InH1 {d : ℕ} (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ g : Fin d → (Fin d → ℝ) → ℝ, IsWeakGrad Ω u g

/-- `u ∈ L²(0, T; H¹(Ω))` with weak spatial gradient `gu`: `u` and every `gu i` belong to
`L²(Ω × (0, T))`, and for almost every `s ∈ (0, T)`, `gu · · s` is the weak spatial gradient
of `u · s` on `Ω`. -/
def HasL2H1Grad {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (u : (Fin d → ℝ) → ℝ → ℝ) (gu : Fin d → (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 T)) ∧
  (∀ i : Fin d, MemLp (Function.uncurry (gu i)) 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 T))) ∧
  ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
    IsWeakGrad Ω (fun x => u x s) (fun i x => gu i x s)

/-- Membership in the Bochner space `L²(0, T; H¹(Ω))`. -/
def InL2H1 {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : ℝ) (u : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∃ gu : Fin d → (Fin d → ℝ) → ℝ → ℝ, HasL2H1Grad Ω T u gu

/-- Integrated variational formulation (equation (2) of MO 402305):
for almost every `t ∈ (0, T)` and every `v ∈ H¹(Ω)`,
`∫_Ω (φ(x, t) - φ₀(x)) v(x) dx = -∫_0^t ∫_Ω (V(x, s) · ∇φ(x, s)) v(x) dx ds + ∫_0^t ∫_Ω f(x, s) v(x) dx ds`. -/
def SatisfiesIntegratedVarForm {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (φ₀ : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ → ℝ)
    (V : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (φ : (Fin d → ℝ) → ℝ → ℝ) (gφ : Fin d → (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
    ∀ v : (Fin d → ℝ) → ℝ, InH1 Ω v →
      (∫ x in Ω, (φ x t - φ₀ x) * v x) =
        -(∫ s in Set.Ioo 0 t, ∫ x in Ω, (∑ i : Fin d, V i x s * gφ i x s) * v x) +
          (∫ s in Set.Ioo 0 t, ∫ x in Ω, f x s * v x)

/-- Membership in `H¹(0, T; L²(Ω))`: `φ` belongs to `L²(Ω × (0, T))` and admits a weak
time derivative `g ∈ L²(Ω × (0, T))` satisfying integration by parts against all tensor
test functions `ψ(t) w(x)` with `ψ ∈ C_c^∞(0, T)` and `w ∈ C_c^∞(Ω)`. -/
def InH1L2 {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : ℝ) (φ : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∃ g : (Fin d → ℝ) → ℝ → ℝ,
    MemLp (Function.uncurry φ) 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 T)) ∧
    MemLp (Function.uncurry g) 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 T)) ∧
    ∀ (ψ : ℝ → ℝ) (w : (Fin d → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 T →
      ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w → tsupport w ⊆ Ω →
      (∫ t in Set.Ioo 0 T, ∫ x in Ω, φ x t * deriv ψ t * w x) =
        -(∫ t in Set.Ioo 0 T, ∫ x in Ω, g x t * ψ t * w x)

/-- Affirmative statement of MO 402305: for every smooth Euclidean open ball `B(0, r) ⊂ ℝ^d`
(`d ≥ 1`, `r > 0`) and `T > 0`, any `φ ∈ L²(0, T; H¹(Ω))` solving the integrated variational
transport equation with `φ₀ ∈ H¹(Ω)`, `f ∈ L²(0, T; H¹(Ω))`, and `V ∈ L²(0, T; H¹(Ω))^d`
also belongs to `H¹(0, T; L²(Ω))`. -/
theorem main :
    ∀ (d : ℕ) (_ : 1 ≤ d) (r T : ℝ) (_ : 0 < r) (_ : 0 < T)
      (φ₀ : (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ → ℝ)
      (V : Fin d → (Fin d → ℝ) → ℝ → ℝ)
      (φ : (Fin d → ℝ) → ℝ → ℝ) (gφ : Fin d → (Fin d → ℝ) → ℝ → ℝ),
      InH1 (euclideanBall d r) φ₀ →
      InL2H1 (euclideanBall d r) T f →
      (∀ i : Fin d, InL2H1 (euclideanBall d r) T (V i)) →
      HasL2H1Grad (euclideanBall d r) T φ gφ →
      SatisfiesIntegratedVarForm (euclideanBall d r) T φ₀ f V φ gφ →
      InH1L2 (euclideanBall d r) T φ := by
  sorry

end OMA.S_mo_402305
