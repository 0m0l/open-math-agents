import Mathlib

/-!
# Can the gradient-corrected kinetic energy bound have exactly the Thomas-Fermi constant in three dimensions (mixed states)?

Source: https://arxiv.org/abs/1903.04046
Problem: https://lefttosolve.com/p/march-young-kinetic-energy-upper-bound
Credit: @nlhoahiep

Question, as the source states it: "For ρ≥0 with ρ∈L¹(ℝ³) and √ρ∈H¹(ℝ³) define
T(ρ)=inf{Tr(−Δγ): γ=γ*, 0≤γ≤1 on L²(ℝ³), ρ_γ=ρ}, where ρ_γ(x)=γ(x,x) is the density of γ. Let
c_TF=(3/5)(6π²)^{2/3}. Conjecture. There is a constant κ such that for every such ρ,
T(ρ) ≤ c_TF ∫ρ^{5/3} + κ ∫|∇√ρ|²."

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* A density matrix `0 ≤ γ ≤ 1` with `Tr(−Δγ) < ∞` is written by its spectral decomposition
  `γ = ∑_j λ_j |φ_j⟩⟨φ_j|` with `λ_j ∈ [0, 1]` and orthonormal `φ_j ∈ H¹` (indexed by `ℕ`; finite
  rank is the case of eventually zero `λ_j`). Then `ρ_γ = ∑_j λ_j |φ_j|²` a.e. and
  `Tr(−Δγ) = ∑_j λ_j ∫ |∇φ_j|²`, a summable series. Density matrices with `Tr(−Δγ) = ∞` do not
  change the infimum. `T(ρ)` is the infimum (`sInf`) of these traces.

`main` states the conjecture. Its negation (no constant `κ` works) disproves it.
-/

namespace OMA.S_march_young_kinetic_energy_upper_bound

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `g` is a weak gradient of `f`: `∫ f ∂_a φ = -∫ g_a φ` for all `C¹` test functions `φ`. -/
def IsWeakGrad (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
    ∫ x, f x * (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) = -∫ x, g a x * (φ x : ℂ)

/-- `f ∈ H¹(ℝ³)`. -/
def H1 (f : E3 → ℂ) : Prop :=
  MemLp f 2 ∧ ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g

/-- `∫ |∇f|²` for `f ∈ H¹(ℝ³)`. -/
noncomputable def dirichlet (f : E3 → ℂ) : ℝ :=
  sInf {e | ∃ g : Fin 3 → E3 → ℂ, (∀ a, MemLp (g a) 2) ∧ IsWeakGrad f g ∧
    e = ∑ a, ∫ x, ‖g a x‖ ^ 2}

/-- The `L²` inner product `⟨f, g⟩ = ∫ conj f · g`. -/
noncomputable def inner2 (f g : E3 → ℂ) : ℂ :=
  ∫ x, star (f x) * g x

/-- The Thomas–Fermi constant `c_TF = (3/5)(6π²)^{2/3}`. -/
noncomputable def cTF : ℝ := 3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- `T(ρ)`: the least kinetic energy `Tr(−Δγ)` of a density matrix `0 ≤ γ ≤ 1` with density `ρ`. -/
noncomputable def kineticMin (ρ : E3 → ℝ) : ℝ :=
  sInf {e | ∃ (lam : ℕ → ℝ) (φ : ℕ → E3 → ℂ),
    (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) ∧ (∀ j, H1 (φ j)) ∧
    (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) ∧
    (∀ᵐ x, ρ x = ∑' j, lam j * ‖φ j x‖ ^ 2) ∧
    Summable (fun j => lam j * dirichlet (φ j)) ∧
    e = ∑' j, lam j * dirichlet (φ j)}

/-- The March–Young bound with exactly the Thomas–Fermi constant (mixed states). -/
theorem main :
    ∃ κ : ℝ, ∀ ρ : E3 → ℝ, (∀ x, 0 ≤ ρ x) → Integrable ρ →
      H1 (fun x => (Real.sqrt (ρ x) : ℂ)) →
        kineticMin ρ ≤ cTF * ∫ x, ρ x ^ (5 / 3 : ℝ) +
          κ * dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) := by
  sorry

end OMA.S_march_young_kinetic_energy_upper_bound
