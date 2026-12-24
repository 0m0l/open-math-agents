import Mathlib

/-!
# Is the kinetic energy of N orbitals with a given density bounded by the Thomas-Fermi and gradient terms, with one constant for all N?

Source: https://arxiv.org/abs/1912.10424
Problem: https://lefttosolve.com/p/march-young-kinetic-energy-upper-bound-three-dimensions
Credit: @nlhoahiep

Question, as the source states it: "For an integer N≥1 and a density ρ≥0 on ℝ³ with √ρ∈H¹(ℝ³) and ∫ρ=N, define
T_S[ρ]=inf{½∑_j ∫|∇φ_j|² : φ_j∈H¹(ℝ³,ℂ), ⟨φ_i,φ_j⟩=δ_ij, ∑_j |φ_j|²=ρ}. Problem. Prove or disprove:
there is a universal constant C, independent of N and ρ, such that for every such ρ
T_S[ρ] ≤ C(∫ρ^{5/3} + ∫|∇√ρ|²)."

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* The constraint `∑_j |φ_j|² = ρ` holds almost everywhere. `T_S[ρ]` is the infimum (`sInf`) over
  all such orthonormal families `φ : Fin N → E3 → ℂ` in `H¹`.

`main` states the positive answer. Its negation (densities with unbounded ratio) disproves it.
-/

namespace OMA.S_march_young_kinetic_energy_upper_bound_three_dimensions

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

/-- `T_S[ρ]`: the least kinetic energy of `N` orthonormal orbitals with density `ρ`. -/
noncomputable def kineticS (N : ℕ) (ρ : E3 → ℝ) : ℝ :=
  sInf {e | ∃ φ : Fin N → E3 → ℂ, (∀ j, H1 (φ j)) ∧
    (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) ∧
    (∀ᵐ x, ρ x = ∑ j, ‖φ j x‖ ^ 2) ∧
    e = (1 / 2 : ℝ) * ∑ j, dirichlet (φ j)}

/-- The Slater-determinant kinetic energy is bounded by the Thomas–Fermi and gradient terms. -/
theorem main :
    ∃ C : ℝ, ∀ (N : ℕ) (ρ : E3 → ℝ), 1 ≤ N → (∀ x, 0 ≤ ρ x) →
      H1 (fun x => (Real.sqrt (ρ x) : ℂ)) → ∫ x, ρ x = N →
        kineticS N ρ ≤ C * ((∫ x, ρ x ^ (5 / 3 : ℝ)) +
          dirichlet (fun x => (Real.sqrt (ρ x) : ℂ))) := by
  sorry

end OMA.S_march_young_kinetic_energy_upper_bound_three_dimensions
