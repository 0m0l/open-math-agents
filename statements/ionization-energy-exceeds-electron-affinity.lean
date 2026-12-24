import Mathlib

/-!
# Does moving an electron between two distant atoms always cost energy?

Source: https://arxiv.org/abs/2611.20206
Problem: https://lefttosolve.com/p/ionization-energy-exceeds-electron-affinity
Credit: @nlhoahiep

Question, as the source states it: "For integers Z≥1 and N≥0 let E(N,Z) be the infimum of the spectrum of
H=∑_i (−½Δ_{x_i} − Z/|x_i|) + ∑_{i<j} 1/|x_i−x_j| on the antisymmetric subspace of
L²((ℝ³×{↑,↓})^N), with E(0,Z)=0. Conjecture (Condition (E') of Anapolitanos and Sigal). For all
integers Z_1,Z_2≥1, all d∈{1,…,Z_1} and all integers a≥Z_2,
E(d−1,Z_1)+E(a+1,Z_2) > E(d,Z_1)+E(a,Z_2)."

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

`main` states the conjecture. Its negation (one violating choice) disproves it.
-/

namespace OMA.S_ionization_energy_exceeds_electron_affinity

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

/-- `E(N, Z)`: the ground-state energy of `N` electrons around one nucleus of charge `Z`. -/
noncomputable def atomEnergy (N Z : ℕ) : ℝ :=
  groundEnergy N (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0)

/-- Moving an electron from a donor to an acceptor atom always costs energy. -/
theorem main :
    ∀ Z₁ Z₂ d a : ℕ, 1 ≤ Z₁ → 1 ≤ Z₂ → 1 ≤ d → d ≤ Z₁ → Z₂ ≤ a →
      atomEnergy d Z₁ + atomEnergy a Z₂ < atomEnergy (d - 1) Z₁ + atomEnergy (a + 1) Z₂ := by
  sorry

end OMA.S_ionization_energy_exceeds_electron_affinity
