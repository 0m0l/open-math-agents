import Mathlib

/-!
# Is one electron the worst case for the exchange-energy Lieb-Oxford bound?

Source: https://arxiv.org/abs/2612.19596
Problem: https://lefttosolve.com/p/exchange-only-lieb-oxford-constant
Credit: @nlhoahiep

Question, as the source states it: "For ρ≥0 on ℝ³ let D(ρ)=½∬ρ(x)ρ(y)/|x−y| dx dy, and let C_1=sup D(ρ)/∫ρ^{4/3} over all ρ≥0,
ρ≠0, with ∫ρ=1 and ρ∈L^{4/3}. Let φ_1,…,φ_N∈H¹(ℝ³;ℂ²) be orthonormal in L², let
γ(x,σ;y,τ)=∑_i φ_i(x,σ) conj(φ_i(y,τ)) and ρ(x)=∑_σ γ(x,σ;x,σ). Prove or disprove: for every N
and every such family, ½∑_{σ,τ}∬|γ(x,σ;y,τ)|²/|x−y| dx dy ≤ C_1 ∫ρ^{4/3}."

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* A spin-orbital is `φ : Fin 2 → E3 → ℂ` (spin first), with both components in `H¹`; the inner
  product is `∑_σ ⟨φ σ, ψ σ⟩`. `C_1` is the supremum (`sSup`) of the ratios; the densities in its
  definition are measurable, nonnegative, integrable with `∫ ρ = 1`, and in `L^{4/3}`.

`main` states the positive answer. Its negation (one family with larger exchange energy)
disproves it.
-/

namespace OMA.S_exchange_only_lieb_oxford_constant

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

/-- The Hartree energy `D(ρ) = ½ ∬ ρ(x) ρ(y) / |x - y|`. -/
noncomputable def hartree (ρ : E3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / dist x y

/-- The constant `C_1 = sup D(ρ) / ∫ ρ^{4/3}` over one-electron densities. -/
noncomputable def C₁ : ℝ :=
  sSup {r | ∃ ρ : E3 → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧ MemLp ρ (4 / 3) ∧
    r = hartree ρ / ∫ x, ρ x ^ (4 / 3 : ℝ)}

/-- The inner product of two spin-orbitals. -/
noncomputable def innerSO (φ ψ : Fin 2 → E3 → ℂ) : ℂ :=
  ∑ σ, inner2 (φ σ) (ψ σ)

/-- The one-body density matrix `γ(x, σ; y, τ)` of the orbitals `φ`. -/
def gamma {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) (σ : Fin 2) (y : E3) (τ : Fin 2) : ℂ :=
  ∑ i, φ i σ x * star (φ i τ y)

/-- The density `ρ(x) = ∑_σ γ(x, σ; x, σ)`. -/
noncomputable def density {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) : ℝ :=
  ∑ i, ∑ σ, ‖φ i σ x‖ ^ 2

/-- `φ` is an orthonormal family of `H¹` spin-orbitals. -/
def Admissible {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) : Prop :=
  (∀ i σ, H1 (φ i σ)) ∧ ∀ i j, innerSO (φ i) (φ j) = if i = j then 1 else 0


/-- The exchange energy of any Slater determinant is at most `C_1 ∫ ρ^{4/3}`. -/
theorem main :
    ∀ (N : ℕ) (φ : Fin N → Fin 2 → E3 → ℂ), Admissible φ →
      (1 / 2 : ℝ) * (∑ σ, ∑ τ, ∫ x, ∫ y, ‖gamma φ x σ y τ‖ ^ 2 / dist x y) ≤
        C₁ * ∫ x, density φ x ^ (4 / 3 : ℝ) := by
  sorry

end OMA.S_exchange_only_lieb_oxford_constant
