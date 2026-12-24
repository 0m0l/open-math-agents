import Mathlib

/-!
# Can every atom hold extra electronic charge in Müller density-matrix theory?

Source: https://arxiv.org/abs/0705.1587
Credit: @nlhoahiep

Question, as the problem states it: "Let H = L²(ℝ³;ℂ²) (one electron with spin). For nuclei of
charges z_j > 0 at points R_j let V(x) = ∑_j z_j/|x − R_j|. For a self-adjoint γ with 0 ≤ γ ≤ 1,
finite trace and finite kinetic energy, define the Müller (Buijse-Baerends) energy
E_V(γ) = Tr((−½Δ − V)γ) + ½∬ρ_γ(x)ρ_γ(y)/|x−y| dx dy − ½∑_{σ,τ}∬|γ^{1/2}(x,σ;y,τ)|²/|x−y| dx dy,
where γ^{1/2} is the operator square root and ρ_γ(x) = ∑_σ γ(x,σ;x,σ). Let
E_V(N) = inf{E_V(γ) : Tr γ = N}. Take a single nucleus of charge Z at the origin and write E_Z(N)
for E_V(N). […] Let N_c(Z) be the supremum of the numbers N > 0 for which E_Z(N) is attained by
some γ with Tr γ = N. So Z ≤ N_c(Z) ≤ Z + C. Question. Is N_c(Z) > Z for every integer Z ≥ 1?
(The electron number N is a real number.)"

Conventions:
* One-electron states with spin are `f : Fin 2 → E3 → ℂ` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`), with
  `f σ` in `L²` for each spin `σ`. Coulomb terms `1/|x − y|` are `1 / dist x y`.
* A density matrix `γ` (self-adjoint, `0 ≤ γ ≤ 1`, finite trace, finite kinetic energy) is encoded by
  the integral kernel `K σ τ x y` of its positive square root `γ^{1/2}`, which is Hilbert–Schmidt
  because `Tr γ < ∞`; conversely such a kernel determines `γ = (γ^{1/2})²`. `IsState K N` asks
  that `K` be square integrable, hermitian (`K τ σ y x = conj (K σ τ x y)` a.e.), that the operator
  `S` with kernel `K` be positive (`⟨f, S f⟩ ≥ 0`) with `S² ≤ 1` (`‖S f‖ ≤ ‖f‖`), that
  `Tr γ = ∑ ∬ |K|² = N`, and that `K` have weak `x`-derivatives in `L²` (finite kinetic energy).
* In these terms: `ρ_γ(x) = ∑_{σ,τ} ∫ |K σ τ x y|² dy` (as `γ(x,x) = ∫ γ^{1/2}(x,y) γ^{1/2}(y,x) dy`),
  `Tr(−½Δγ) = ½ ∑_{σ,τ,a} ∬ |∂_{x_a} K σ τ x y|²` (the infimum over weak gradients, which all
  agree), and `|γ^{1/2}(x,σ; y,τ)|² = |K σ τ x y|²` in the exchange term. Weak derivatives are
  tested against real `C¹` functions of compact support on `ℝ³ × ℝ³`.
* `energy V K` is the Müller energy and `groundEnergy V N` is `E_V(N)`, the infimum (`sInf`) over
  states of trace `N`.
* `N_c(Z) > Z` holds exactly when `E_Z(N)` is attained for some real `N > Z`, which is how `main`
  states it.

`main` states the positive answer. Its negation (an integer `Z ≥ 1` with `E_Z(N)` attained for no
`N > Z`) answers it negatively.
-/

namespace OMA.S_mueller_functional_negative_ions

open MeasureTheory

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Kernels `K σ τ x y` on `L²(ℝ³; ℂ²)`. -/
abbrev Kernel := Fin 2 → Fin 2 → E3 → E3 → ℂ

/-- The Coulomb potential `V(x) = ∑_j z_j / |x − R_j|` of nuclei of charges `z` at `R`. -/
noncomputable def coulomb {m : ℕ} (z : Fin m → ℝ) (R : Fin m → E3) (x : E3) : ℝ :=
  ∑ j, z j / dist x (R j)

/-- The `x`-direction `a` in `ℝ³ × ℝ³`. -/
noncomputable def dirX (a : Fin 3) : E3 × E3 := (EuclideanSpace.single a 1, 0)

/-- `G σ τ a` is a weak derivative of `K σ τ` in the variable `x_a`. -/
def IsWeakGradX (K : Kernel) (G : Fin 2 → Fin 2 → Fin 3 → E3 → E3 → ℂ) : Prop :=
  ∀ φ : E3 × E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ σ τ a,
    ∫ p : E3 × E3, K σ τ p.1 p.2 * (fderiv ℝ φ p (dirX a) : ℂ) =
      -∫ p : E3 × E3, G σ τ a p.1 p.2 * (φ p : ℂ)

/-- The operator with kernel `K` applied to `f`. -/
noncomputable def apply (K : Kernel) (f : Fin 2 → E3 → ℂ) : Fin 2 → E3 → ℂ :=
  fun σ x => ∑ τ, ∫ y, K σ τ x y * f τ y

/-- `∬ |K|²`, the trace `Tr γ = ‖γ^{1/2}‖²_{HS}`. -/
noncomputable def trace (K : Kernel) : ℝ :=
  ∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2

/-- `K` is the kernel of `γ^{1/2}` for an admissible `γ` with `Tr γ = N`. -/
def IsState (K : Kernel) (N : ℝ) : Prop :=
  (∀ σ τ, MemLp (fun p : E3 × E3 => K σ τ p.1 p.2) 2) ∧
  (∀ σ τ, ∀ᵐ p : E3 × E3, K τ σ p.2 p.1 = starRingEnd ℂ (K σ τ p.1 p.2)) ∧
  (∀ f : Fin 2 → E3 → ℂ, (∀ σ, MemLp (f σ) 2) →
    0 ≤ (∑ σ, ∫ x, starRingEnd ℂ (f σ x) * apply K f σ x).re ∧
    ∑ σ, ∫ x, ‖apply K f σ x‖ ^ 2 ≤ ∑ σ, ∫ x, ‖f σ x‖ ^ 2) ∧
  trace K = N ∧
  ∃ G, (∀ σ τ a, MemLp (fun p : E3 × E3 => G σ τ a p.1 p.2) 2) ∧ IsWeakGradX K G

/-- The kinetic energy `Tr(−½Δγ) = ½ ∑ ∬ |∇_x K|²`. -/
noncomputable def kinetic (K : Kernel) : ℝ :=
  sInf {e | ∃ G, (∀ σ τ a, MemLp (fun p : E3 × E3 => G σ τ a p.1 p.2) 2) ∧ IsWeakGradX K G ∧
    e = (1 / 2 : ℝ) * ∑ σ, ∑ τ, ∑ a, ∫ p : E3 × E3, ‖G σ τ a p.1 p.2‖ ^ 2}

/-- The spin-summed density `ρ_γ(x) = ∑_{σ,τ} ∫ |K σ τ x y|² dy`. -/
noncomputable def density (K : Kernel) (x : E3) : ℝ :=
  ∑ σ, ∑ τ, ∫ y, ‖K σ τ x y‖ ^ 2

/-- The Müller energy `Tr((−½Δ − V)γ) + D(ρ_γ) − ½ ∑ ∬ |γ^{1/2}|² / |x − y|`. -/
noncomputable def energy (V : E3 → ℝ) (K : Kernel) : ℝ :=
  kinetic K - ∫ x, V x * density K x +
    (1 / 2 : ℝ) * ∫ p : E3 × E3, density K p.1 * density K p.2 / dist p.1 p.2 -
    (1 / 2 : ℝ) * ∑ σ, ∑ τ, ∫ p : E3 × E3, ‖K σ τ p.1 p.2‖ ^ 2 / dist p.1 p.2

/-- `E_V(N)`: the infimum of the Müller energy over states of trace `N`. -/
noncomputable def groundEnergy (V : E3 → ℝ) (N : ℝ) : ℝ :=
  sInf {e | ∃ K, IsState K N ∧ e = energy V K}

/-- One nucleus of charge `Z` at the origin. -/
noncomputable def atomPotential (Z : ℝ) : E3 → ℝ := coulomb ![Z] ![0]

/-- `E_Z(N)` is attained by some state of trace `N`. -/
def IsAttained (Z N : ℝ) : Prop :=
  ∃ K, IsState K N ∧ energy (atomPotential Z) K = groundEnergy (atomPotential Z) N

/-- Every nucleus of positive integer charge binds a slightly negative ion: `N_c(Z) > Z`. -/
theorem main : ∀ Z : ℕ, 1 ≤ Z → ∃ N : ℝ, (Z : ℝ) < N ∧ IsAttained Z N := by
  sorry

end OMA.S_mueller_functional_negative_ions
