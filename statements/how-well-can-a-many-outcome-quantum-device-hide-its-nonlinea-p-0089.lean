import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# How well can a many-outcome quantum device hide its nonlinearity from no-signalling tests?

Let `P_d` be the unit sphere of `ℂ^d` and `Δ_m` the probability simplex on `m` outcomes.
For any device `f : P_d → Δ_m`:
- The **signal** `ε(f)` is the supremum of `‖∑ λ_i f(ψ_i) - ∑ μ_j f(χ_j)‖_TV` over all pairs of
  finite ensembles with equal density matrices `∑ λ_i |ψ_i⟩⟨ψ_i| = ∑ μ_j |χ_j⟩⟨χ_j|`.
- The **nonlinearity** `D(f)` is `inf_L sup_{ψ ∈ P_d} (1/2) ∑_x |f_x(ψ) - ⟨ψ | L_x | ψ⟩|`
  over all `m`-tuples `L` of `d × d` complex Hermitian matrices.
- The **hiding constant** `C(n)` is `sup { D(f) / ε(f) }` over all devices with `1 ≤ d ≤ n + 1`,
  `1 ≤ m ≤ 2 n`, and `ε(f) > 0`.

Known: `C(n) ≥ (1 / 32) ln n` for `n = 4^r` and `C(n) ≤ √(n / 2)`.
Question: Does `C(n) = O(log n)` hold (equivalently, is there `K` with `C(n) ≤ K log n` for
all `n ≥ 2`), or does `C(n)` grow faster (e.g. `C(n) ≥ n^c` for some `c > 0` and infinitely many `n`)?
-/

open scoped BigOperators Matrix ComplexConjugate

namespace OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

/-- Unit sphere `P_d` of `ℂ^d`. -/
abbrev UnitVec (d : ℕ) :=
  {ψ : Fin d → ℂ // ∑ i : Fin d, Complex.normSq (ψ i) = 1}

/-- Probability simplex `Δ_m` with `m` outcomes. -/
abbrev ProbSimplex (m : ℕ) :=
  {p : Fin m → ℝ // (∀ x : Fin m, 0 ≤ p x) ∧ ∑ x : Fin m, p x = 1}

/-- Rank-one projector `|ψ⟩⟨ψ|` of a vector `ψ ∈ ℂ^d`. -/
def pureProj {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * conj (ψ j)

/-- Total variation distance `‖p - q‖_TV = (1 / 2) ∑_x |p_x - q_x|`. -/
noncomputable def tvDist {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin m, |p x - q x|

/-- A finite pure-state ensemble `((λ_i, ψ_i))_{i=1}^r` on `ℂ^d`. -/
structure Ensemble (d : ℕ) where
  size : ℕ
  size_pos : 0 < size
  weights : Fin size → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i : Fin size, weights i = 1
  states : Fin size → UnitVec d

/-- Density matrix `∑_i λ_i |ψ_i⟩⟨ψ_i|` of a finite pure-state ensemble. -/
def Ensemble.densityMatrix {d : ℕ} (E : Ensemble d) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin E.size, (E.weights i : ℂ) • pureProj (E.states i).val

/-- Average outcome distribution `∑_i λ_i f(ψ_i)` of a device `f` on an ensemble `E`. -/
def Ensemble.avgOutcome {d m : ℕ} (f : UnitVec d → ProbSimplex m) (E : Ensemble d) : Fin m → ℝ :=
  fun x => ∑ i : Fin E.size, E.weights i * (f (E.states i)).val x

/-- Largest superluminal steering signal `ε(f)` obtainable from pairs of finite ensembles
with the same density matrix. -/
noncomputable def signal {d m : ℕ} (f : UnitVec d → ProbSimplex m) : ℝ :=
  sSup {t : ℝ | ∃ E₁ E₂ : Ensemble d,
    E₁.densityMatrix = E₂.densityMatrix ∧
    t = tvDist (E₁.avgOutcome f) (E₂.avgOutcome f)}

/-- Expectation value `Re ⟨ψ | A | ψ⟩` of a Hermitian matrix `A` on a unit vector `ψ`. -/
def hermExpect {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (ψ : UnitVec d) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, conj (ψ.val i) * A i j * ψ.val j).re

/-- Nonlinearity `D(f) = inf_L sup_{ψ ∈ P_d} (1/2) ∑_x |f_x(ψ) - ⟨ψ | L_x | ψ⟩|` over all
`m`-tuples `L` of `d × d` Hermitian matrices. -/
noncomputable def nonlinearity {d m : ℕ} (f : UnitVec d → ProbSimplex m) : ℝ :=
  sInf {δ : ℝ | ∃ L : Fin m → Matrix (Fin d) (Fin d) ℂ,
    (∀ x : Fin m, Matrix.IsHermitian (L x)) ∧
    δ = sSup {t : ℝ | ∃ ψ : UnitVec d,
      t = tvDist (f ψ).val (fun x => hermExpect (L x) ψ)}}

/-- Hiding constant `C(n) = sup { D(f) / ε(f) }` over all devices `f : P_d → Δ_m`
with `1 ≤ d ≤ n + 1`, `1 ≤ m ≤ 2 n`, and `ε(f) > 0`. -/
noncomputable def hidingConstant (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (d m : ℕ) (_ : 1 ≤ d) (_ : d ≤ n + 1) (_ : 1 ≤ m) (_ : m ≤ 2 * n)
    (f : UnitVec d → ProbSimplex m),
    0 < signal f ∧ r = nonlinearity f / signal f}

/-- Question: Does the hiding constant grow logarithmically, `C(n) = O(log n)`
(matching the known `Ω(log n)` Kalton–Peck lower bound up to a constant factor)?
A proof of `C(n) ≤ K log n` settles this affirmatively; a super-logarithmic lower bound
such as `C(n) ≥ n^c` for some `c > 0` and infinitely many `n` disproves it. -/
theorem main :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → hidingConstant n ≤ K * Real.log (n : ℝ) := by
  sorry

end OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089
