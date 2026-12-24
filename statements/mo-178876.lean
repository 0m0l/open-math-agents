import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic

/-!
# Positivity of the Top Lyapunov Exponent for Markov Chains in SL(d, ℝ) (MO 178876)

MathOverflow question 178876 asks for general sufficient conditions guaranteeing strict
positivity `λ₁ > 0` of the top Lyapunov exponent for random matrix products
`S_n = A_{n-1} ⋯ A_0` driven by a finite-state aperiodic irreducible Markov chain taking
values in a finite subset `S ⊂ SL(d, ℤ)` (with uniform stationary distribution).

We formalize from first principles:
1. The finite-state Markov chain path distribution `markovProb`, matrix product `matProd`,
   induced `ℓ¹` operator norm `matL1Norm`, and expected log-growth `lyapExpected`.
2. Universal non-negativity (`1 ≤ matL1Norm M` for `|det M| = 1`) and Fekete subadditive
   existence of the top Lyapunov exponent `λ₁ = lim_{n → ∞} lyapExpected n / n ≥ 0` for
   every stationary finite-state Markov chain in `SL(d, ℝ)`.
3. General 1-step and 2-step invariant-cone expansion sufficient conditions guaranteeing
   `λ₁ > 0` (and thus exponential growth of `‖S_n‖`), together with an explicit
   `SL(2, ℤ)` application to the uniform aperiodic irreducible Markov chain on Sanov's
   parabolic generators `[[1, 2], [0, 1]]` and `[[1, 0], [2, 1]]`, yielding
   `λ₁ ≥ (1 / 4) * log 3 > 0`.
4. Sharp necessity of both Furstenberg hypotheses (non-compactness and strong
   irreducibility):
   (a) a uniform aperiodic irreducible Markov chain on the finite rotation subgroup
       `{I, R, R², R³} ⊂ SL(2, ℤ)` has `λ₁ = 0`;
   (b) a uniform aperiodic irreducible Markov chain on
       `{diag(2, 1/2), diag(1/2, 2), R} ⊂ SL(2, ℝ)` generates an unbounded, irreducible
       subgroup (with no common 1-dimensional real invariant subspace), yet still has
       `λ₁ = 0` because it preserves the union of the two coordinate axes.
-/

namespace OMA.S_mo_178876

/-- Induced `ℓ¹` operator norm `max_j ∑_i |M i j|` on `d × d` real matrices (`d > 0`). -/
noncomputable def matL1Norm {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (fun j : Fin d => ∑ i : Fin d, |M i j|)

/-- Product `A (ω (n-1)) * ⋯ * A (ω 0)` along a finite trajectory `ω : Fin n → ι`. -/
def matProd {ι : Type*} {d : ℕ} (A : ι → Matrix (Fin d) (Fin d) ℝ) :
    ∀ {n : ℕ}, (Fin n → ι) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, ω => A (ω (Fin.last n)) * matProd A (fun j => ω j.castSucc)

/-- Probability of a length-`n` trajectory `ω : Fin n → ι` under transition matrix `P`
and initial/stationary distribution `π`. -/
def markovProb {ι : Type*} (P : ι → ι → ℝ) (π : ι → ℝ) :
    ∀ {n : ℕ}, (Fin n → ι) → ℝ
  | 0, _ => 1
  | k + 1, ω => π (ω 0) * ∏ j : Fin k, P (ω j.castSucc) (ω j.succ)

/-- Expected log-norm `𝔼_π[log ‖A (ω (n-1)) ⋯ A (ω 0)‖_{1→1}]` at horizon `n`. -/
noncomputable def lyapExpected {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (P : ι → ι → ℝ) (π : ι → ℝ) (A : ι → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : ℝ :=
  ∑ ω : Fin n → ι, markovProb P π ω * Real.log (matL1Norm hd (matProd A ω))

/-- A finite-state stationary Markov chain `(P, π)` on `ι`. -/
def IsStationaryMarkov {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) (π : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧
  (∀ j, ∑ i, π i * P i j = π j)

/-- Concrete Sanov generators in `SL(2, ℤ)`: `[[1, 2], [0, 1]]` and `[[1, 0], [2, 1]]`. -/
def sanovMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 2; 0, 1]
  | 1 => !![1, 0; 2, 1]

/-- Finite rotation subgroup `{I, R, R², R³} ⊂ SL(2, ℤ)` with `R = [[0, -1], [1, 0]]`. -/
def rotMatrices : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -1; 1, 0]
  | 2 => !![-1, 0; 0, -1]
  | 3 => !![0, 1; -1, 0]

/-- Unbounded irreducible (non-strongly-irreducible) generators in `SL(2, ℝ)`:
`diag(2, 1/2)`, `diag(1/2, 2)`, and `[[0, -1], [1, 0]]`. -/
noncomputable def diagRotMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![2, 0; 0, (2 : ℝ)⁻¹]
  | 1 => !![(2 : ℝ)⁻¹, 0; 0, 2]
  | 2 => !![0, -1; 1, 0]

theorem main :
    -- (1) Universal non-negativity and Fekete existence of the top Lyapunov exponent
    --     for every stationary finite-state Markov chain in SL(d, ℝ)
    (∀ (ι : Type) [Fintype ι] (d : ℕ) (hd : 0 < d)
      (P : ι → ι → ℝ) (π : ι → ℝ) (A : ι → Matrix (Fin d) (Fin d) ℝ),
      IsStationaryMarkov P π →
      (∀ i, (A i).det = 1) →
      ∃ L : ℝ, 0 ≤ L ∧
        Filter.Tendsto (fun n : ℕ => lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds L) ∧
        ∀ n : ℕ, L ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧
    -- (2a) General 1-step invariant-cone expansion sufficient condition for λ₁ > 0
    (∀ (ι : Type) [Fintype ι] (d : ℕ) (hd : 0 < d)
      (P : ι → ι → ℝ) (π : ι → ℝ) (A : ι → Matrix (Fin d) (Fin d) ℝ)
      (C : Set (Fin d → ℝ)) (c : ι → ℝ),
      IsStationaryMarkov P π →
      (∀ i, (A i).det = 1) →
      (∃ v ∈ C, v ≠ 0) →
      (∀ i v, v ∈ C → Matrix.mulVec (A i) v ∈ C) →
      (∀ i, 0 < c i) →
      (∀ i v, v ∈ C → c i * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A i) v) k|) →
      ∀ n : ℕ,
        (∑ i, π i * Real.log (c i)) ≤
          lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧
    -- (2b) General 2-step invariant-cone expansion sufficient condition for λ₁ > 0
    (∀ (ι : Type) [Fintype ι] (d : ℕ) (hd : 0 < d)
      (P : ι → ι → ℝ) (π : ι → ℝ) (A : ι → Matrix (Fin d) (Fin d) ℝ)
      (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ),
      IsStationaryMarkov P π →
      (∀ i, (A i).det = 1) →
      (∃ v ∈ C, v ≠ 0) →
      (∀ i j v, v ∈ C → Matrix.mulVec (A j * A i) v ∈ C) →
      (∀ i j, 0 < c₂ i j) →
      (∀ i j v, v ∈ C → c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A j * A i) v) k|) →
      ∀ m : ℕ,
        (1 / 2 : ℝ) * (∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)) ≤
          lyapExpected hd P π A (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ)) ∧
    -- (2c) Explicit SL(2, ℤ) application: uniform aperiodic irreducible Markov chain on
    --      Sanov's generators has strictly positive top Lyapunov exponent λ₁ ≥ (1/4) log 3 > 0
    (∃ L : ℝ, (1 / 4 : ℝ) * Real.log 3 ≤ L ∧ 0 < L ∧
      (∀ i, (sanovMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
          sanovMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds L)) ∧
    -- (3a) Necessity of non-compactness: uniform Markov chain on {I, R, R², R³} ⊂ SL(2, ℤ) has λ₁ = 0
    ((∀ i, (rotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ))
          rotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0)) ∧
    -- (3b) Necessity of strong irreducibility: uniform Markov chain on {diag(2,1/2), diag(1/2,2), R}
    --      generates an unbounded, irreducible subgroup of SL(2, ℝ), yet has λ₁ = 0
    ((∀ i, (diagRotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ∧
      (∀ B : ℝ, ∃ (n : ℕ) (ω : Fin n → Fin 3),
        B < matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) ∧
      (¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ i : Fin 3, ∃ c : ℝ, Matrix.mulVec (diagRotMatrices i) v = c • v) ∧
      Filter.Tendsto
        (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
          diagRotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_178876
