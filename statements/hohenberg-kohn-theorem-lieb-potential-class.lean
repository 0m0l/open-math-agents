import Mathlib

/-!
# Does the Hohenberg-Kohn theorem hold for all potentials of Lieb's class?

Source: https://arxiv.org/abs/1912.10424
Problem: https://lefttosolve.com/p/hohenberg-kohn-theorem-lieb-potential-class
Credit: @nlhoahiep

Question, as the source states it: "Let N≥3 and let V be the set of real functions v=v_1+v_2 on ℝ³ with v_1∈L^{3/2}(ℝ³) and
v_2∈L^∞(ℝ³). For v∈V let H(v)=∑_i(−½Δ_{x_i}+v(x_i))+∑_{i<j}1/|x_i−x_j| on the antisymmetric
subspace of L²((ℝ³×{↑,↓})^N), defined by its quadratic form on H¹. A ground state is a normalised
Ψ∈H¹ whose form energy equals the infimum of the spectrum. Problem. Prove or disprove: for every
N≥3, if v,v'∈V are such that H(v) and H(v') have ground states Ψ,Ψ' with the same electron density
ρ_Ψ=ρ_Ψ' almost everywhere, then v−v' is constant almost everywhere."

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
* We write `N = n + 1` with `n ≥ 2`.

`main` states the positive answer. Its negation (two potentials of the class, not differing by a
constant, with ground states of equal density) disproves it.

-/

namespace OMA.S_hohenberg_kohn_theorem_lieb_potential_class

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

/-- Lieb's class of potentials `L^{3/2} + L^∞`. -/
def LiebClass (v : E3 → ℝ) : Prop :=
  ∃ v₁ v₂ : E3 → ℝ, MemLp v₁ (3 / 2) ∧ MemLp v₂ ⊤ ∧ v = v₁ + v₂

/-- The Hohenberg–Kohn theorem for Lieb's class of potentials. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ v v' : E3 → ℝ, LiebClass v → LiebClass v' →
      ∀ ψ ψ' : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ,
        IsGroundState v ψ → IsGroundState v' ψ' → density ψ =ᵐ[volume] density ψ' →
          ∃ c : ℝ, (fun x => v x - v' x) =ᵐ[volume] fun _ => c := by
  sorry

end OMA.S_hohenberg_kohn_theorem_lieb_potential_class
