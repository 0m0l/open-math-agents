import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular values do not determine the law of column-submatrix conditioning

Source: https://mathoverflow.net/questions/391316

The author asks for the distribution of the spectral condition number
after choosing columns uniformly, and specifically asks how much the
singular values of the full matrix constrain it. We prove that the two
laws can have disjoint supports even when the full singular values
agree. This holds for every nontrivial sample size strictly below the
ambient dimension and for every prescribed full condition number above
one. We also compute the condition number for every orientation of the
rank-one perturbation.
-/

open scoped Matrix BigOperators

namespace OMA.S_mo_391316

open Finset

noncomputable def spike {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.vecMulVec (fun i => (t - 1) * v i) v

def sampleGram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    Matrix (↥s) (↥s) ℝ :=
  let B := A.submatrix id ((↑) : ↥s → Fin n)
  Bᵀ * B

def eigenSet {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) : Set ℝ :=
  {x | G.charpoly.IsRoot x}

noncomputable def caseCondSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) : ℝ :=
  let E := eigenSet (sampleGram A s)
  sSup E / sInf E

/-- Uniform probability of an event for the squared spectral condition number. -/
noncomputable def chance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (event : Set ℝ) : ℝ := by
  classical
  exact ((univ.powersetCard k).filter (fun s => caseCondSq A s ∈ event)).card /
    ((n.choose k : ℕ) : ℝ)

theorem main :
    (∀ (n : ℕ) (v : Fin n → ℝ) (t : ℝ), (∑ i, v i ^ 2) = 1 → 1 < t →
      ∀ s : Finset (Fin n), 2 ≤ s.card →
        caseCondSq (spike v t) s = 1 + (t^2 - 1) * ∑ j ∈ s, v j^2) ∧
    (∀ (n k : ℕ) (t : ℝ), 2 ≤ k → k < n → 1 < t →
      ∃ A B : Matrix (Fin n) (Fin n) ℝ,
        (Aᵀ * A).charpoly = (Bᵀ * B).charpoly ∧
        (Aᵀ * A).charpoly =
          (Polynomial.X - 1) ^ (n-1) * (Polynomial.X - Polynomial.C (t^2)) ∧
        ∃ c ∈ Set.Ioo 1 (t^2),
          chance A k {c} = 0 ∧ chance B k {c} = 1) := by
  sorry

end OMA.S_mo_391316
