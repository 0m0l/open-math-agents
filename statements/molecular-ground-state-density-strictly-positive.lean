import Mathlib

/-!
# Is the ground-state electron density of a neutral molecule strictly positive at every point?

Source: https://arxiv.org/abs/2611.21431
Problem: https://lefttosolve.com/p/molecular-ground-state-density-strictly-positive
Credit: @nlhoahiep

Question, as the source states it: "Fix integers M≥1, nuclear charges Z_1,…,Z_M∈ℤ_{≥1}, pairwise distinct nuclear positions
R_1,…,R_M∈ℝ³, and let N=Z_1+⋯+Z_M (a neutral molecule). Consider the clamped-nuclei Hamiltonian
H=∑_i(−½Δ_{x_i}−∑_k Z_k/|x_i−R_k|)+∑_{i<j}1/|x_i−x_j| acting on the antisymmetric subspace of
L²((ℝ³×{↑,↓})^N). A ground state is a normalised eigenfunction ψ with eigenvalue inf spec H (such
states exist for neutral molecules, and are continuous). Its electron density is
ρ_ψ(x)=N∑_{s}∫|ψ(x,s_1,x_2,s_2,…,x_N,s_N)|²dx_2⋯dx_N. Prove or disprove: for every such molecule,
every ground state ψ and every x∈ℝ³, one has ρ_ψ(x)>0."

Conventions:
* Electron positions are `x : Fin N → ℝ³` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`), spins `s : Fin N → Fin 2`;
  a wave function is `ψ : (Fin N → Fin 2) → (Fin N → ℝ³) → ℂ`. It lies in `H¹` when each `ψ s` is in
  `L²` and has weak first derivatives `∂_{x_i^a}` in `L²` (tested against real `C¹` functions of
  compact support); the weak gradient is unique a.e., and the kinetic energy
  `½ ∑_{s,i,a} ∫ |∂_{x_i^a} ψ s|²` is written as the infimum (`sInf`) over all weak gradients, which
  all give the same value. It is antisymmetric when `ψ (s ∘ σ) (x ∘ σ) = sign σ · ψ s x` a.e. for
  every permutation `σ`, and normalised when `∑_s ∫ |ψ s|² = 1`.
* A ground state is a normalised antisymmetric `ψ ∈ H¹` whose form energy (kinetic plus potential)
  is at most that of every other such function, i.e. equals the infimum of the spectrum.
* With `N = n + 1`, the density is `ρ_ψ(y) = N ∑_s ∫ |ψ s (y, x_2, …, x_N)|² dx_2 ⋯ dx_N`, the
  first position being `y` (`Fin.cons y x'`).
* The one-body potential is `v(x) = -∑_k Z_k / |x - R_k|`. An eigenfunction for the bottom of the
  spectrum is exactly a minimiser of the form energy. Ground states are taken in their continuous
  version (each `ψ s` continuous), for which `ρ_ψ` is defined at every point; every ground state
  has one, so this covers all ground states.
* We write `N = n + 1`; the neutrality `N = ∑ Z_k` reads `n + 1 = ∑ Z_k`.

`main` states the positive answer. Its negation (a neutral molecule, a ground state and a point
of zero density) disproves it.

-/

namespace OMA.S_molecular_ground_state_density_strictly_positive

open BigOperators MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit vector along coordinate `a` of particle `i`. -/
noncomputable def dir {N : ℕ} (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a 1)

/-- `g` is a weak gradient of `ψ`: `∫ ψ ∂_{i,a} φ = -∫ g_{i,a} φ` for all `C¹` test functions. -/
def IsWeakGrad {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ) : Prop :=
  ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ s i a,
    ∫ x, ψ s x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, g s i a x * (φ x : ℂ)

/-- `ψ ∈ H¹`. -/
def H1 {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  (∀ s, MemLp (ψ s) 2) ∧ ∃ g, (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad ψ g

/-- The kinetic energy `½ ∑ ∫ |∇ψ|²`. -/
noncomputable def kinetic {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : ℝ :=
  sInf {e | ∃ g, (∀ s i a, MemLp (g s i a) 2) ∧ IsWeakGrad ψ g ∧
    e = (1 / 2 : ℝ) * ∑ s, ∑ i, ∑ a, ∫ x, ‖g s i a x‖ ^ 2}

/-- `ψ` is a normalised antisymmetric function in `H¹`. -/
def Admissible {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  H1 ψ ∧ (∑ s, ∫ x, ‖ψ s x‖ ^ 2) = 1 ∧
    ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 2),
      ∀ᵐ x, ψ (s ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ψ s x

/-- The form energy of `ψ` with one-body potential `v` and Coulomb repulsion. -/
noncomputable def energy {N : ℕ} (v : E3 → ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : ℝ :=
  kinetic ψ + ∑ s, ∫ x, ((∑ i, v (x i)) +
    ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖ψ s x‖ ^ 2

/-- `ψ` is a ground state for the one-body potential `v`. -/
def IsGroundState {N : ℕ} (v : E3 → ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) : Prop :=
  Admissible ψ ∧ ∀ ψ' : (Fin N → Fin 2) → (Fin N → E3) → ℂ, Admissible ψ' → energy v ψ ≤ energy v ψ'

/-- The density `ρ_ψ(y)` of an `(n + 1)`-electron wave function. -/
noncomputable def density {n : ℕ} (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ)
    (y : E3) : ℝ :=
  (n + 1 : ℝ) * ∑ s, ∫ x' : Fin n → E3, ‖ψ s (Fin.cons y x')‖ ^ 2

/-- The ground-state density of every neutral molecule is positive everywhere. -/
theorem main :
    ∀ (M : ℕ) (Z : Fin M → ℕ) (R : Fin M → E3) (n : ℕ), 1 ≤ M → (∀ k, 1 ≤ Z k) →
      Function.Injective R → n + 1 = ∑ k, Z k →
      ∀ ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
        IsGroundState (fun x => -∑ k, (Z k : ℝ) / dist x (R k)) ψ → (∀ s, Continuous (ψ s)) →
          ∀ y : E3, 0 < density ψ y := by
  sorry

end OMA.S_molecular_ground_state_density_strictly_positive
