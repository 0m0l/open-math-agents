import Mathlib

/-!
# Is the Hartree-Fock ground state of helium unique, with both electrons in one orbital?

Source: https://arxiv.org/abs/1012.5179
Problem: https://lefttosolve.com/p/helium-hartree-fock-ground-state-unique
Credit: @nlhoahiep

Question, as the source states it: "For orthonormal φ_1,…,φ_N∈H¹(ℝ³;ℂ²) let γ(x,σ;y,τ)=∑_i φ_i(x,σ) conj(φ_i(y,τ)) and
ρ(x)=∑_σ γ(x,σ;x,σ). The Hartree-Fock energy of these spin-orbitals in the field of a nucleus of
charge Z is E_Z=∑_i ∫(½|∇φ_i|² − Z/|x| |φ_i|²) + ½∬ (ρ(x)ρ(y) − ∑_{σ,τ}|γ(x,σ;y,τ)|²)/|x−y| dx dy.
Take N=2. Problem. Prove or disprove: for every integer Z with 2≤Z≤34, the minimum of E_Z over all
orthonormal pairs is attained only by pairs whose span is {φ⊗χ : χ∈ℂ²} for one spatial function
φ, and φ is unique up to a constant phase factor."

Conventions:
* `H¹(ℝ³)` is defined by weak derivatives: `f ∈ L²` and there are `g_a ∈ L²` (`a = 1, 2, 3`) with
  `∫ f ∂_a φ = -∫ g_a φ` for every real `C¹` test function `φ` of compact support. The weak
  gradient is unique a.e., so `∫ |∇f|² = ∑_a ∫ |g_a|²` is well defined; it is written as the
  infimum (`sInf`) over all weak gradients, all of which give the same value.
* A spin-orbital is `φ : Fin 2 → E3 → ℂ` (spin first), with both components in `H¹`; the inner
  product is `∑_σ ⟨φ σ, ψ σ⟩`.
* The answer "yes" for one `Z` reads: some orthonormal pair minimises `E_Z`, and there is one
  spatial function `ϕ` such that both orbitals of every minimising pair have the form
  `σ ↦ χ σ · ϕ` a.e. (`χ ∈ ℂ²`). Such a pair spans exactly `{ϕ ⊗ χ}`, and a fixed `ϕ` for all
  minimisers is the uniqueness of `ϕ` up to a constant factor (of modulus one after normalising).

`main` states the positive answer. Its negation (one `Z` in the range with no minimiser, a
second minimiser, or a non-closed-shell one) disproves it.
-/

namespace OMA.S_helium_hartree_fock_ground_state_unique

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

/-- The inner product of two spin-orbitals. -/
noncomputable def innerSO (φ ψ : Fin 2 → E3 → ℂ) : ℂ :=
  ∑ σ, inner2 (φ σ) (ψ σ)

/-- The one-body density matrix `γ(x, σ; y, τ)` of the orbitals `φ`. -/
def gamma {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) (σ : Fin 2) (y : E3) (τ : Fin 2) : ℂ :=
  ∑ i, φ i σ x * star (φ i τ y)

/-- The density `ρ(x) = ∑_σ γ(x, σ; x, σ)`. -/
noncomputable def density {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) : ℝ :=
  ∑ i, ∑ σ, ‖φ i σ x‖ ^ 2

/-- The Hartree–Fock energy `E_Z` of the orbitals `φ`. -/
noncomputable def hfEnergy {N : ℕ} (Z : ℝ) (φ : Fin N → Fin 2 → E3 → ℂ) : ℝ :=
  (∑ i, ∑ σ, ((1 / 2 : ℝ) * dirichlet (φ i σ) - ∫ x, Z / ‖x‖ * ‖φ i σ x‖ ^ 2)) +
    (1 / 2 : ℝ) * ∫ x, ∫ y,
      (density φ x * density φ y - ∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2) / dist x y

/-- `φ` is an orthonormal family of `H¹` spin-orbitals. -/
def Admissible {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) : Prop :=
  (∀ i σ, H1 (φ i σ)) ∧ ∀ i j, innerSO (φ i) (φ j) = if i = j then 1 else 0

/-- `φ` minimises `E_Z` among orthonormal families of the same size. -/
def IsMinimiser {N : ℕ} (Z : ℝ) (φ : Fin N → Fin 2 → E3 → ℂ) : Prop :=
  Admissible φ ∧ ∀ ψ : Fin N → Fin 2 → E3 → ℂ, Admissible ψ → hfEnergy Z φ ≤ hfEnergy Z ψ

/-- For `2 ≤ Z ≤ 34` the unrestricted Hartree–Fock ground state of two electrons exists and is
the unique closed shell. -/
theorem main :
    ∀ Z : ℕ, 2 ≤ Z → Z ≤ 34 →
      (∃ φ : Fin 2 → Fin 2 → E3 → ℂ, IsMinimiser Z φ) ∧
      ∃ ϕ : E3 → ℂ, ∀ φ : Fin 2 → Fin 2 → E3 → ℂ, IsMinimiser Z φ →
        ∀ i, ∃ χ : Fin 2 → ℂ, ∀ σ, ∀ᵐ x, φ i σ x = χ σ * ϕ x := by
  sorry

end OMA.S_helium_hartree_fock_ground_state_unique
