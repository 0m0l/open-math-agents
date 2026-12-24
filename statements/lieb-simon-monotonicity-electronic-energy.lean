import Mathlib

/-!
# Does the electronic energy of a neutral molecule always rise when it is stretched?

Source: https://math.caltech.edu/SimonPapers/97.pdf
Problem: https://lefttosolve.com/p/lieb-simon-monotonicity-electronic-energy
Credit: @nlhoahiep

Question, as the source states it: "Let M≥2, let z_1,…,z_M be positive integers (nuclear charges), let
R_1,…,R_M∈ℝ³ be distinct, and let k=z_1+⋯+z_M (neutral molecule). For λ>0 let
H(λ)=∑_i (−½Δ_{x_i} − ∑_j z_j/|x_i−λR_j|) + ∑_{i<l} 1/|x_i−x_l| act on the antisymmetric subspace
of L²((ℝ³×{↑,↓})^k), and let e(λ)=inf spec H(λ) be the electronic ground-state energy (nuclear
repulsion not included). Conjecture. For all such z_j,R_j, the function λ↦e(λ) is nondecreasing on
(0,∞)."

Conventions:
* Electron positions are `x : Fin N → ℝ³` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`), spins `s : Fin N → Fin 2`;
  a wave function is `ψ : (Fin N → Fin 2) → (Fin N → ℝ³) → ℂ`, antisymmetric under simultaneous
  permutations of positions and spins.
* The infimum of the spectrum is computed by the variational principle on trial functions: each
  `ψ s` is `C¹` with compact support, and the energy is the quadratic form
  `∑_s ∫ (½ ∑_{i,a} |∂_{x_i^a} ψ|² + V |ψ|²)` divided by `∑_s ∫ |ψ|²`, where `V` is the Coulomb
  potential (electron–nucleus attraction and electron–electron repulsion, no nucleus–nucleus
  repulsion). Compactly supported smooth functions are a form core of the Coulomb Hamiltonian
  (Kato), and `C¹` functions of compact support lie in the form domain, so this infimum (`sInf`) is
  the bottom of the spectrum. For `N = 0` it is `0`.
* Nuclei have charges `Z m` at positions `R m`; an atom is one nucleus at the origin.

`main` states the conjecture. Its negation (one neutral molecule whose electronic energy decreases somewhere) disproves it.
-/

namespace OMA.S_lieb_simon_monotonicity_electronic_energy

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A trial wave function of `N` electrons: `C¹`, compactly supported and antisymmetric. -/
def Admissible {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  (∀ s, ContDiff ℝ 1 (ψ s) ∧ HasCompactSupport (ψ s)) ∧
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 2) (x : Fin N → E3),
    ψ (s ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ψ s x

/-- `∑_s ∫ |ψ|²`. -/
noncomputable def normSq {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : ℝ :=
  ∑ s, ∫ x, ‖ψ s x‖ ^ 2

/-- The kinetic energy `∑_s ∫ ½ ∑_{i,a} |∂_{x_i^a} ψ|²`. -/
noncomputable def kinetic {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : ℝ :=
  ∑ s, ∫ x, (1 / 2 : ℝ) *
    ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2

/-- The Coulomb potential of `N` electrons at `x` and nuclei of charges `Z` at `R`. -/
noncomputable def coulomb {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3) (x : Fin N → E3) : ℝ :=
  (∑ i, ∑ m, -(Z m / dist (x i) (R m))) +
    ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

/-- The potential energy `∑_s ∫ V |ψ|²`. -/
noncomputable def potential {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3)
    (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : ℝ :=
  ∑ s, ∫ x, coulomb Z R x * ‖ψ s x‖ ^ 2

/-- The ground-state energy of `N` electrons around nuclei of charges `Z` at `R`. -/
noncomputable def groundEnergy (N : ℕ) {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → E3) : ℝ :=
  sInf {e | ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
    e = (kinetic ψ + potential Z R ψ) / normSq ψ}

/-- The electronic energy of a neutral molecule is nondecreasing under uniform stretching. -/
theorem main :
    ∀ (M : ℕ) (z : Fin M → ℕ) (R : Fin M → E3), 2 ≤ M → (∀ j, 1 ≤ z j) → Function.Injective R →
      ∀ l₁ l₂ : ℝ, 0 < l₁ → l₁ ≤ l₂ →
        groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) (l₁ • R) ≤
          groundEnergy (∑ j, z j) (fun j => (z j : ℝ)) (l₂ • R) := by
  sorry

end OMA.S_lieb_simon_monotonicity_electronic_energy
