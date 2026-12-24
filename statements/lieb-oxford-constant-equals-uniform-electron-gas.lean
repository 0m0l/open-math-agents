import Mathlib

/-!
# Is the uniform electron gas the worst case of the Lieb-Oxford bound?

Source: https://openquantumproblems.com/p/M19
Problem: https://lefttosolve.com/p/lieb-oxford-constant-equals-uniform-electron-gas
Credit: @nlhoahiep

Question, as the source states it: "For a symmetric probability measure P on (ℝ³)^N let ρ_P be its density (N times the
one-particle marginal). For ρ≥0 with ∫ρ=N, N≥1 an integer, and ρ∈L^{4/3}(ℝ³), put
I[ρ]=inf_{P:ρ_P=ρ} ∫∑_{i<j} dP(x_1,…,x_N)/|x_i−x_j| − ½∬ρ(x)ρ(y)/|x−y| dx dy. Let C_LO be the
smallest constant with I[ρ]≥−C_LO∫ρ^{4/3} for all N and all such ρ. Let Q_L=[0,L]³ and define the
constant of the classical uniform electron gas by C_UEG=−lim_{L→∞, L³∈ℕ} L^{−3} I[1_{Q_L}].
Conjecture. C_LO=C_UEG."

Conventions:
* Configurations are `x : Fin N → ℝ³` (`ℝ³ = EuclideanSpace ℝ (Fin 3)`). `P` is a probability
  measure invariant under every permutation of the particles, whose first marginal (the image of
  `P` under `x ↦ x 0`) is `(ρ / N) dx`; by symmetry all marginals agree, so `ρ_P = ρ`. Only `P`
  with integrable Coulomb interaction enter the infimum (`sInf`); the others have infinite energy
  and do not change it.
* `Q_L = [0, L]³` and `1_{Q_L}` has integral `L³ = N`. The limit along `L → ∞` with `L³ ∈ ℕ` is
  the limit along the filter `atTop ⊓ 𝓟 {L | 0 < L ∧ L³ ∈ ℕ}`.
* As `C_UEG ≤ C_LO` is immediate (from `∫ 1_{Q_L}^{4/3} = L³`), the conjecture is the statement
  that the limit `C_UEG` exists and `I[ρ] ≥ −C_UEG ∫ ρ^{4/3}` for every `N ≥ 1` and every `ρ`.

`main` states the conjecture. Its negation (no limit, or a density with
`−I[ρ] / ∫ ρ^{4/3} > C_UEG`) disproves it.
-/

namespace OMA.S_lieb_oxford_constant_equals_uniform_electron_gas

open BigOperators MeasureTheory Filter Topology

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Coulomb interaction `∑_{i<j} 1 / |x_i - x_j|`. -/
noncomputable def interaction {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

/-- The Hartree energy `½ ∬ ρ(x) ρ(y) / |x - y|`. -/
noncomputable def hartree (ρ : E3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / dist x y

/-- `P` is a symmetric probability measure on `N`-particle configurations with density `ρ`. -/
def IsRepresentation {N : ℕ} (ρ : E3 → ℝ) (P : Measure (Fin N → E3)) (h : 0 < N) : Prop :=
  IsProbabilityMeasure P ∧ (∀ σ : Equiv.Perm (Fin N), P.map (fun x => x ∘ σ) = P) ∧
    P.map (fun x => x ⟨0, h⟩) = volume.withDensity (fun y => ENNReal.ofReal (ρ y / N))

/-- The indirect energy `I[ρ]` of an `N`-particle density. -/
noncomputable def indirect (N : ℕ) (ρ : E3 → ℝ) : ℝ :=
  sInf {e | ∃ (h : 0 < N) (P : Measure (Fin N → E3)), IsRepresentation ρ P h ∧
    Integrable interaction P ∧ e = ∫ x, interaction x ∂P} - hartree ρ

/-- The cube `Q_L = [0, L]³`. -/
def cube (L : ℝ) : Set E3 := {x | ∀ a, 0 ≤ x a ∧ x a ≤ L}

/-- The Lieb–Oxford constant equals the uniform electron gas constant. -/
theorem main :
    ∃ cUEG : ℝ,
      Tendsto (fun L : ℝ => -(L ^ 3)⁻¹ * indirect ⌊L ^ 3⌋₊ ((cube L).indicator 1))
        (atTop ⊓ 𝓟 {L | 0 < L ∧ ∃ n : ℕ, L ^ 3 = n}) (𝓝 cUEG) ∧
      ∀ (N : ℕ) (ρ : E3 → ℝ), 1 ≤ N → (∀ x, 0 ≤ ρ x) → Integrable ρ → ∫ x, ρ x = N →
        MemLp ρ (4 / 3) → -cUEG * ∫ x, ρ x ^ (4 / 3 : ℝ) ≤ indirect N ρ := by
  sorry

end OMA.S_lieb_oxford_constant_equals_uniform_electron_gas
