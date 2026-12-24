import Mathlib

/-!
# Existence of a certain Morse function

Source: https://mathoverflow.net/questions/391203

Given the closed unit 4-ball `B^4 = {x ∈ ℝ^4 | ‖x‖^2 ≤ 1}` and the standard Morse function
`f(x₁, x₂, x₃, x₄) = (x₁^2 + x₂^2 - x₃^2 - x₄^2) / 2`, we ask whether there exists a smooth
Morse function `g` on `B^4` whose level sets `Γ_t = {x ∈ B^4 | g x = t}` agree with those of `f`
at the extremal levels (`±1/2`, as well as the literal `±1` written in the post where both sets
are empty since `f(B^4) = [-1/2, 1/2]`), whose boundary level sets `{x ∈ ∂B^4 | g x = t}` agree
with the boundary tori `σ_t = {x ∈ ∂B^4 | f x = t}` (fixing the post's minor typo `≤` for `=` in
the definition of `σ_t`), for which `0` is a regular value, and such that neither generator
`γ₀¹, γ₀²` of `π₁(σ₀)` is contractible in `Γ₀`.
-/

namespace OMA.S_mo_391203

/-- Squared Euclidean norm on `ℝ^4`. -/
def normSq (x : Fin 4 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2

/-- Closed unit 4-ball `B^4`. -/
def unitBall4 : Set (Fin 4 → ℝ) :=
  { x | normSq x ≤ 1 }

/-- Boundary 3-sphere `∂B^4 = S^3`. -/
def unitSphere3 : Set (Fin 4 → ℝ) :=
  { x | normSq x = 1 }

/-- The reference Morse function `f(x₁, x₂, x₃, x₄) = (x₁^2 + x₂^2 - x₃^2 - x₄^2) / 2`. -/
noncomputable def modelMorse (x : Fin 4 → ℝ) : ℝ :=
  ((x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2) / 2

/-- Level set `{x ∈ B^4 | h x = t}`. -/
def levelSet (h : (Fin 4 → ℝ) → ℝ) (t : ℝ) : Set (Fin 4 → ℝ) :=
  { x ∈ unitBall4 | h x = t }

/-- Boundary level set `{x ∈ ∂B^4 | h x = t}`. -/
def boundaryLevelSet (h : (Fin 4 → ℝ) → ℝ) (t : ℝ) : Set (Fin 4 → ℝ) :=
  { x ∈ unitSphere3 | h x = t }

/-- `g` is a smooth Morse function on `B^4`: `g` is `C^∞` on `ℝ^4` and every critical point in
`B^4` has nondegenerate Hessian (equivalently injective second Fréchet derivative). -/
def IsMorseOnBall (g : (Fin 4 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧
    ∀ x ∈ unitBall4, fderiv ℝ g x = 0 → Function.Injective (fderiv ℝ (fderiv ℝ g) x)

/-- `t` is a regular value of `g` on `B^4`. -/
def IsRegularValueOnBall (g : (Fin 4 → ℝ) → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ unitBall4, g x = t → fderiv ℝ g x ≠ 0

/-- First generator `γ₀¹` of `π₁(σ₀)` (contractible in `ω₀ = {x ∈ S^3 | f x ≤ 0}`). -/
noncomputable def gamma1 (s : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (2 * Real.pi * s) / Real.sqrt 2,
    Real.sin (2 * Real.pi * s) / Real.sqrt 2,
    1 / Real.sqrt 2, 0]

/-- Second generator `γ₀²` of `π₁(σ₀)` (not contractible in `ω₀ = {x ∈ S^3 | f x ≤ 0}`). -/
noncomputable def gamma2 (s : ℝ) : Fin 4 → ℝ :=
  ![1 / Real.sqrt 2, 0,
    Real.cos (2 * Real.pi * s) / Real.sqrt 2,
    Real.sin (2 * Real.pi * s) / Real.sqrt 2]

/-- A loop `γ : [0, 1] → S` is (freely) contractible in `S`. -/
def IsContractibleIn (S : Set (Fin 4 → ℝ)) (γ : ℝ → Fin 4 → ℝ) : Prop :=
  ∃ H : ℝ × ℝ → Fin 4 → ℝ,
    ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (s, τ) ∈ S) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = γ s) ∧
    (∃ c ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = c) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, H (0, τ) = H (1, τ))

theorem main :
    ∃ g : (Fin 4 → ℝ) → ℝ,
      IsMorseOnBall g ∧
      levelSet g (1 / 2) = levelSet modelMorse (1 / 2) ∧
      levelSet g (-(1 / 2)) = levelSet modelMorse (-(1 / 2)) ∧
      levelSet g 1 = levelSet modelMorse 1 ∧
      levelSet g (-1) = levelSet modelMorse (-1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, boundaryLevelSet g t = boundaryLevelSet modelMorse t) ∧
      IsRegularValueOnBall g 0 ∧
      ¬ IsContractibleIn (levelSet g 0) gamma1 ∧
      ¬ IsContractibleIn (levelSet g 0) gamma2 := by
  sorry

end OMA.S_mo_391203
