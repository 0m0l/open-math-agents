import Mathlib

/-!
# Density of function spaces

Source: https://mathoverflow.net/questions/181816

Question: let `Ω ⊆ ℝⁿ` (`n ≥ 3`) and let `V₁ ⊆ V₂ ⊆ ⋯ ⊆ Ω` with `⋃ Vᵢ = Ω` up to a null set.
Put `A(Ω) = {f ∈ W^{1,2}_c : f = 0 off Ω}`. When is `⋃ A(Vᵢ)` dense in `A(Ω)`? The asker
notes that it holds for `Vᵢ = Ω ∖ B_{1/i}` and asks whether it holds for general (open, or
merely measurable) `Vᵢ`.

Answer formalized here: not in general, even when `Ω` and every `Vᵢ` are open and bounded.
For the open cube `Ω = (-1,1)ⁿ` and `Vᵢ = {x ∈ Ω : 1/(i+1) < |x₀|}` (the cube minus a slab
shrinking to the hyperplane `x₀ = 0`, a null set), every element of `⋃ A(Vᵢ)` has zero trace
on that hyperplane, so `⋃ A(Vᵢ)` stays at positive `W^{1,2}` distance from a bump function
that is positive at the origin.

Modelling choices:
* `ℝⁿ` is `Fin n → ℝ` with Lebesgue measure `volume`.
* An element of `W^{1,2}` is a pair `(f, g)` of a function `f ∈ L²` and a weak gradient
  `g` with components in `L²`, tested against smooth compactly supported functions.
* Compact support and vanishing off `V` are almost-everywhere conditions, as is natural for
  Sobolev classes.
* The squared `W^{1,2}` distance is `∫ |f - h|² + ∑ⱼ ∫ |∂ⱼf - ∂ⱼh|²`; non-density means a
  uniform positive lower bound on it over all of `⋃ A(Vᵢ)`.
-/

namespace OMA.S_mo_181816

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `ℝⁿ` in coordinates. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Smooth compactly supported test functions. -/
def IsTest {n : ℕ} (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- The derivative of a (differentiable) function in the `i`-th coordinate direction. -/
noncomputable def coordDeriv {n : ℕ} (φ : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

/-- `f ∈ W^{1,2}(ℝⁿ)` with weak gradient `g`. -/
def HasWeakGradient {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n) : Prop :=
  MemLp f 2 volume ∧ (∀ i, MemLp (fun x => g x i) 2 volume) ∧
    ∀ φ : Space n → ℝ, IsTest φ → ∀ i : Fin n,
      (∫ x, f x * coordDeriv φ x i) = -(∫ x, g x i * φ x)

/-- `(f, g)` represents an element of `A(V)`: a `W^{1,2}` function with compact (essential)
support that vanishes almost everywhere outside `V`. -/
def InA {n : ℕ} (V : Set (Space n)) (f : Space n → ℝ) (g : Space n → Space n) : Prop :=
  HasWeakGradient f g ∧
    (∃ K : Set (Space n), IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → f x = 0) ∧
    ∀ᵐ x ∂volume, x ∉ V → f x = 0

/-- The squared `W^{1,2}` distance between `(f, g)` and `(h, k)`. -/
noncomputable def sobolevDistSq {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (h : Space n → ℝ) (k : Space n → Space n) : ℝ :=
  (∫ x, (f x - h x) ^ 2) + ∑ j, ∫ x, (g x j - k x j) ^ 2

/-- In every dimension `n ≥ 3` there are bounded open sets `V₀ ⊆ V₁ ⊆ ⋯ ⊆ Ω` with
`⋃ Vᵢ = Ω` up to a null set such that `⋃ A(Vᵢ)` is not dense in `A(Ω)`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ (Ω : Set (Space n)) (V : ℕ → Set (Space n)),
        IsOpen Ω ∧ Bornology.IsBounded Ω ∧ (∀ i, IsOpen (V i)) ∧ Monotone V ∧
        (∀ i, V i ⊆ Ω) ∧ (⋃ i, V i) =ᵐ[volume] Ω ∧
        ∃ (f : Space n → ℝ) (g : Space n → Space n), InA Ω f g ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (i : ℕ) (h : Space n → ℝ) (k : Space n → Space n),
              InA (V i) h k → ε ≤ sobolevDistSq f g h k := by
  sorry

end OMA.S_mo_181816
