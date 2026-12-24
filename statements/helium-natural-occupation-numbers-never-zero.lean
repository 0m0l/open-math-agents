import Mathlib

/-!
# Does helium use every orbital? No vanishing natural occupation number

Source: https://arxiv.org/abs/1306.4142
Problem: https://lefttosolve.com/p/helium-natural-occupation-numbers-never-zero
Credit: @nlhoahiep

Question, as the source states it: "Let ψ(x,y), x,y∈ℝ³, be the normalised ground state of helium: the unique positive eigenfunction
for the lowest eigenvalue of −½Δ_x−½Δ_y−2/|x|−2/|y|+1/|x−y| on L²(ℝ⁶). The natural orbitals and
occupation numbers of helium are the eigenfunctions and eigenvalues of the positive operator on
L²(ℝ³) with kernel γ(x,x')=2∫ψ(x,y)ψ(x',y)dy. Problem. Prove or disprove that no occupation number
vanishes: if f∈L²(ℝ³) satisfies ∫ψ(x,y)f(y)dy=0 for almost every x, then f=0."

Conventions:
* Positions are `x : Fin 2 → ℝ³` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`); `ψ ![x, y]` is `ψ(x, y)`. A
  function lies in `H¹(ℝ⁶)` when it is in `L²` and has weak first derivatives `∂_{x_i^a}` in `L²`
  (tested against real `C¹` functions of compact support); the kinetic energy
  `½ ∑_{i,a} ∫ |∂_{x_i^a} ψ|²` is the infimum (`sInf`) over weak gradients, which all agree.
* The ground state is a normalised minimiser of the form energy of the helium Hamiltonian on
  `H¹(ℝ⁶)`. It is unique up to a constant phase (the positive eigenfunction of the source times
  `e^{iα}`), and the condition on `f` does not depend on the phase, so `main` is stated for every
  ground state.

`main` states the positive answer. Its negation (a nonzero `f`) disproves it.

-/

namespace OMA.S_helium_natural_occupation_numbers_never_zero

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit vector along coordinate `a` of particle `i`. -/
noncomputable def dir (i : Fin 2) (a : Fin 3) : Fin 2 → E3 :=
  Pi.single i (EuclideanSpace.single a 1)

/-- `g` is a weak gradient of `ψ`. -/
def IsWeakGrad (ψ : (Fin 2 → E3) → ℂ) (g : Fin 2 → Fin 3 → (Fin 2 → E3) → ℂ) : Prop :=
  ∀ φ : (Fin 2 → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
    ∫ x, ψ x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, g i a x * (φ x : ℂ)

/-- `ψ` is a normalised function of `H¹(ℝ⁶)`. -/
def Admissible (ψ : (Fin 2 → E3) → ℂ) : Prop :=
  MemLp ψ 2 ∧ (∃ g, (∀ i a, MemLp (g i a) 2) ∧ IsWeakGrad ψ g) ∧ ∫ x, ‖ψ x‖ ^ 2 = 1

/-- The kinetic energy `½ ∫ |∇ψ|²`. -/
noncomputable def kinetic (ψ : (Fin 2 → E3) → ℂ) : ℝ :=
  sInf {e | ∃ g, (∀ i a, MemLp (g i a) 2) ∧ IsWeakGrad ψ g ∧
    e = (1 / 2 : ℝ) * ∑ i, ∑ a, ∫ x, ‖g i a x‖ ^ 2}

/-- The form energy of the helium Hamiltonian. -/
noncomputable def energy (ψ : (Fin 2 → E3) → ℂ) : ℝ :=
  kinetic ψ + ∫ x, (-(2 / ‖x 0‖) - 2 / ‖x 1‖ + 1 / dist (x 0) (x 1)) * ‖ψ x‖ ^ 2

/-- `ψ` is a ground state of helium. -/
def IsGroundState (ψ : (Fin 2 → E3) → ℂ) : Prop :=
  Admissible ψ ∧ ∀ ψ', Admissible ψ' → energy ψ ≤ energy ψ'

/-- No natural occupation number of helium vanishes. -/
theorem main :
    ∀ ψ : (Fin 2 → E3) → ℂ, IsGroundState ψ → ∀ f : E3 → ℂ, MemLp f 2 →
      (∀ᵐ x, ∫ y, ψ ![x, y] * f y = 0) → f =ᵐ[volume] 0 := by
  sorry

end OMA.S_helium_natural_occupation_numbers_never_zero
