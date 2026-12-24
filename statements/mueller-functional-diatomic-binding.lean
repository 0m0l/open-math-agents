import Mathlib

/-!
# Do two neutral atoms always bind into a molecule in Müller density-matrix theory

Source: https://arxiv.org/abs/0705.1587
Credit: @nlhoahiep

Conjecture, as the problem states it: "Let H = L²(ℝ³;ℂ²) (one electron with spin). For nuclei of
charges z_j > 0 at points R_j let V(x) = ∑_j z_j/|x − R_j|. For a self-adjoint γ with 0 ≤ γ ≤ 1,
finite trace and finite kinetic energy, define the Müller (Buijse-Baerends) energy
E_V(γ) = Tr((−½Δ − V)γ) + ½∬ρ_γ(x)ρ_γ(y)/|x−y| dx dy − ½∑_{σ,τ}∬|γ^{1/2}(x,σ;y,τ)|²/|x−y| dx dy,
where γ^{1/2} is the operator square root and ρ_γ(x) = ∑_σ γ(x,σ;x,σ). Let
E_V(N) = inf{E_V(γ) : Tr γ = N}. For two nuclei of charges Z₁, Z₂ a distance R apart write E_R(N)
for E_V(N), and write E_Z(N) for one nucleus of charge Z (with E_Z(0) = 0). Conjecture. For all
positive integers Z₁, Z₂, with N = Z₁ + Z₂, there is R > 0 with
E_R(N) + Z₁Z₂/R < min_{N₁+N₂=N, N₁,N₂≥0} (E_{Z₁}(N₁) + E_{Z₂}(N₂)), where N₁, N₂ are real numbers."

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
* The two nuclei sit at `0` and at `R e₀`; the single nucleus sits at `0` (the energies do not
  depend on these positions). The minimum over real splittings `N₁ + N₂ = N` is the infimum
  `splitEnergy`; `E_Z(0) = 0` holds for `groundEnergy` since the only state of trace `0` is `K = 0`.

`main` states the conjecture. Its negation (a pair `Z₁, Z₂` with no binding distance) disproves
it.
-/

namespace OMA.S_mueller_functional_diatomic_binding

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

/-- Two nuclei of charges `Z₁, Z₂` at `0` and `R e₀`. -/
noncomputable def moleculePotential (Z₁ Z₂ R : ℝ) : E3 → ℝ :=
  coulomb ![Z₁, Z₂] ![0, R • EuclideanSpace.single 0 1]

/-- `min_{N₁+N₂=N, N₁,N₂≥0} (E_{Z₁}(N₁) + E_{Z₂}(N₂))`. -/
noncomputable def splitEnergy (Z₁ Z₂ N : ℝ) : ℝ :=
  sInf {e | ∃ N₁ ∈ Set.Icc (0 : ℝ) N,
    e = groundEnergy (atomPotential Z₁) N₁ + groundEnergy (atomPotential Z₂) (N - N₁)}

/-- Two neutral atoms of positive integer charges bind in Müller theory. -/
theorem main : ∀ Z₁ Z₂ : ℕ, 1 ≤ Z₁ → 1 ≤ Z₂ → ∃ R : ℝ, 0 < R ∧
    groundEnergy (moleculePotential Z₁ Z₂ R) (Z₁ + Z₂) + (Z₁ : ℝ) * Z₂ / R <
      splitEnergy Z₁ Z₂ (Z₁ + Z₂) := by
  sorry

end OMA.S_mueller_functional_diatomic_binding
