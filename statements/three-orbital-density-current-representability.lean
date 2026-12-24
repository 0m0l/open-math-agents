import Mathlib

/-!
# Can three orbitals reproduce any electron density together with any current?

Source: https://arxiv.org/abs/1308.2664 (E. H. Lieb, R. Schrader, 2013), where four or more orbitals are treated and the
case of three orbitals is left open.
Problem page: https://lefttosolve.com/chemistry/p/three-orbital-density-current-representability

The conjecture: let `ρ > 0` be smooth on `ℝ³` with `∫ ρ = 3` and `∫ |∇√ρ|² < ∞`, let `v` be a smooth vector field with
`∫ ρ |v|² < ∞`, and suppose that the components of `w = curl v` and their first derivatives are bounded by a constant times
`∏ₘ (1 + xₘ²)^(-(1+δ)/2)` for some `δ > 0`. Then there are `C¹` functions `ηₖ ≥ 0` and real `χₖ`, `k = 1, 2, 3`, with
`η₁ + η₂ + η₃ = 1`, such that the orbitals `φₖ = √(ρ ηₖ) e^{iχₖ}` lie in `H¹`, are orthonormal in `L²` and satisfy
`∑ₖ Im (conj φₖ ∇φₖ) = ρ v`.

`main` states the conjecture itself, so the problem is answered by a proof of `main` or of its negation.

Points of `ℝ³` are functions `Fin 3 → ℝ`. Only smoothness and Lebesgue measure are used, neither of which depends on the
choice of a norm; all lengths of vectors are written out as sums of squares of components.
-/

open MeasureTheory

namespace OMA.S_three_orbital_density_current_representability

/-- The space `ℝ³`. -/
abbrev E := Fin 3 → ℝ

/-- The partial derivative `∂ᵢ f` at `x`. -/
noncomputable def pd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (Pi.single i 1)

/-- The curl `∇ × v` of a vector field. -/
noncomputable def curl (v : E → E) (x : E) : E :=
  ![pd 1 (fun y => v y 2) x - pd 2 (fun y => v y 1) x,
    pd 2 (fun y => v y 0) x - pd 0 (fun y => v y 2) x,
    pd 0 (fun y => v y 1) x - pd 1 (fun y => v y 0) x]

/-- The hypotheses on the density `ρ` and the velocity field `v`. -/
structure Admissible (ρ : E → ℝ) (v : E → E) : Prop where
  /-- `ρ` is smooth. -/
  smooth_ρ : ContDiff ℝ (⊤ : ℕ∞) ρ
  /-- `ρ > 0`. -/
  pos : ∀ x, 0 < ρ x
  /-- `ρ` is integrable, -/
  integrable_ρ : Integrable ρ
  /-- with integral 3. -/
  mass : ∫ x, ρ x = 3
  /-- `∫ |∇√ρ|² < ∞`. -/
  kinetic : Integrable fun x => ∑ i, (pd i (fun y => √(ρ y)) x) ^ 2
  /-- `v` is smooth. -/
  smooth_v : ContDiff ℝ (⊤ : ℕ∞) v
  /-- `∫ ρ |v|² < ∞`. -/
  integrable_v : Integrable fun x => ρ x * ∑ i, (v x i) ^ 2
  /-- The decay of `w = curl v` and of its first derivatives. -/
  decay : ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ x j, |curl v x j| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2) ∧
    ∀ i, |pd i (fun y => curl v y j) x| ≤ C * ∏ m, (1 + (x m) ^ 2) ^ (-(1 + δ) / 2)

/-- `g` is the weak gradient of `φ`: `∫ (∂ᵢψ) φ = - ∫ ψ gᵢ` for all smooth compactly supported `ψ` and all `i`. -/
def IsWeakGradient (φ : E → ℂ) (g : Fin 3 → E → ℂ) : Prop :=
  ∀ (ψ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → ∀ i,
    ∫ x, ((pd i ψ x : ℝ) : ℂ) * φ x = - ∫ x, ((ψ x : ℝ) : ℂ) * g i x

/-- The orbital `√(ρ η) e^{iχ}`. -/
noncomputable def orbital (ρ η χ : E → ℝ) (x : E) : ℂ := (√(ρ x * η x) : ℝ) * Complex.exp (Complex.I * (χ x : ℝ))

/-- The conclusion for `(ρ, v)`: there are `ηₖ`, `χₖ` as in the conjecture. Here `g k` is the gradient of the `k`-th
orbital. An orbital lies in `H¹` if it lies in `L²` and has a weak gradient in `L²`; the weak gradient is unique up to
sets of measure zero (and is the classical gradient wherever `ηₖ > 0`), so the current identity is stated almost
everywhere. -/
def Representable (ρ : E → ℝ) (v : E → E) : Prop :=
  ∃ (η χ : Fin 3 → E → ℝ) (g : Fin 3 → Fin 3 → E → ℂ),
    (∀ k, ContDiff ℝ 1 (η k)) ∧ (∀ k, ContDiff ℝ 1 (χ k)) ∧ (∀ k x, 0 ≤ η k x) ∧ (∀ x, ∑ k, η k x = 1) ∧
    (∀ k, MemLp (orbital ρ (η k) (χ k)) 2) ∧ (∀ k i, MemLp (g k i) 2) ∧
    (∀ k, IsWeakGradient (orbital ρ (η k) (χ k)) (g k)) ∧
    (∀ k l, ∫ x, starRingEnd ℂ (orbital ρ (η k) (χ k) x) * orbital ρ (η l) (χ l) x = if k = l then 1 else 0) ∧
    (∀ᵐ x, ∀ i, ∑ k, (starRingEnd ℂ (orbital ρ (η k) (χ k) x) * g k i x).im = ρ x * v x i)

/-- Every admissible pair of a density and a velocity field is represented by three orbitals. -/
theorem main : ∀ (ρ : E → ℝ) (v : E → E), Admissible ρ v → Representable ρ v := by
  sorry

end OMA.S_three_orbital_density_current_representability
