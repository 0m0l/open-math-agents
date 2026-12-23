import Mathlib

/-!
# Minimizing the spectral radius under a diagonal weight budget

Source: https://mathoverflow.net/questions/143567
-/

open scoped BigOperators Matrix.Norms.Operator

namespace OMA.S_mo_143567

/-- Real diagonal weights multiply the rows of a nonnegative matrix. The complex
spectrum is used so that all eigenvalues contribute to the objective. -/
def weighted {ι : Type*} (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => (d i * A i j : ℝ)

noncomputable def objective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) : ℝ :=
  (spectralRadius ℂ (weighted A d)).toReal

def feasible {ι : Type*} [Fintype ι] (b : ℝ) : Set (ι → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b}

/-- Each grid point comes from a nonzero vector of integer weights bounded by
the mesh parameter. Division by their sum puts the point on the simplex. -/
abbrev GridIndex (ι : Type*) (m : ℕ) := {k : ι → Fin (m + 1) // ∃ i, 0 < (k i).val}

noncomputable def gridPoint {ι : Type*} [Fintype ι] {m : ℕ}
    (b : ℝ) (k : GridIndex ι m) : ι → ℝ :=
  fun i => b * ((k.val i).val : ℝ) / ∑ j, ((k.val j).val : ℝ)

/-- A two-dimensional feasible line through equal diagonal weights for the
identity matrix, with total weight two. -/
def equalWeightLine (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 + t else 1 - t

/-- The gradient need not exist, even along a feasible line for the identity
matrix (its inverse has the nonsingular M-matrix presentation `1 • 1 - 0`).
A derivative-free alternative
is to minimize over each finite normalized grid. The grid minimizer has
a certified multiplicative error tending to one as the mesh is refined, and
the original minimum is attained. The optimization claims hold for every
nonnegative matrix and therefore include the inverse M-matrix setting. -/
theorem main :
    ((∀ t ∈ Set.Icc (-1 : ℝ) 1, equalWeightLine t ∈ feasible 2) ∧
      ¬ DifferentiableAt ℝ
        (fun t => objective (1 : Matrix (Fin 2) (Fin 2) ℝ) (equalWeightLine t)) 0) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (A : Matrix ι ι ℝ), (∀ i j, 0 ≤ A i j) →
      ∀ (b : ℝ), 0 < b →
      (∃ d ∈ feasible b, IsMinOn (objective A) (feasible b) d) ∧
      (∀ m : ℕ, Fintype.card ι < m →
        ∃ k : GridIndex ι m,
          gridPoint b k ∈ feasible b ∧
          (∀ l : GridIndex ι m, objective A (gridPoint b k) ≤ objective A (gridPoint b l)) ∧
          ∀ d ∈ feasible b,
            objective A (gridPoint b k) ≤
              ((m : ℝ) / ((m : ℝ) - Fintype.card ι)) * objective A d)) := by sorry

end OMA.S_mo_143567
