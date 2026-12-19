import Mathlib

/-!
# Critical points of a Morse function are not continuous for the W^{2,2}-topology
Source: https://mathoverflow.net/questions/471592

The asker suspects that `Y_k(f_n) -> Y_k(f)` can fail when `f_n -> f` only in `W^{2,2}` (the Sobolev topology
does not control the index of the Hessian).  We prove this for every dimension `d >= 1`: there is a `C^2` Morse
function `f` on the cube `[0,1]^d` (no critical point on the boundary) and `C^2` functions `f_n` with
`f_n -> f` in `W^{2,2}([0,1]^d)` such that `Y_1(f) = emptyset` while `Y_1(f_n)` is nonempty for every `n`
(so neither the set of index-1 critical points nor their number is continuous).

Conventions: `pd h i x` is the i-th partial derivative, `hess h x` the matrix of second partials,
`index h x` the number of negative eigenvalues of the (symmetric) Hessian, counted with multiplicity
(negative roots of its characteristic polynomial), `Y h k` the set of critical points in the cube of index `k`,
and `sobSq h` the squared `W^{2,2}` norm on the cube.
-/

namespace OMA.S_mo_471592

open MeasureTheory Filter

/-- The closed unit cube. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

/-- Partial derivative in the direction of the `i`-th coordinate. -/
noncomputable def pd {d : ℕ} (h : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ h x (Pi.single i 1)

/-- The matrix of second partial derivatives. -/
noncomputable def hess {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => pd (pd h j) i x

/-- Morse index: number of negative eigenvalues of the Hessian with multiplicity. -/
noncomputable def index {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℕ :=
  (((hess h x).charpoly.roots).filter (fun t => t < 0)).card

/-- Critical points of `h` in the cube whose Hessian has index `k`. -/
def Y {d : ℕ} (h : (Fin d → ℝ) → ℝ) (k : ℕ) : Set (Fin d → ℝ) :=
  {x | x ∈ cube d ∧ (∀ i, pd h i x = 0) ∧ index h x = k}

/-- Squared `W^{2,2}` norm on the cube. -/
noncomputable def sobSq {d : ℕ} (h : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in cube d, ((h x) ^ 2 + ∑ i, (pd h i x) ^ 2 + ∑ i, ∑ j, (hess h x i j) ^ 2)

theorem main : ∀ d : ℕ, 1 ≤ d → ∃ (f : (Fin d → ℝ) → ℝ) (g : ℕ → (Fin d → ℝ) → ℝ),
    ContDiff ℝ 2 f ∧ (∀ n, ContDiff ℝ 2 (g n)) ∧
    (∀ x ∈ cube d, (∀ i, pd f i x = 0) → (hess f x).det ≠ 0 ∧ ∀ i, 0 < x i ∧ x i < 1) ∧
    Tendsto (fun n => sobSq (fun x => g n x - f x)) atTop (nhds 0) ∧
    Y f 1 = ∅ ∧ ∀ n, (Y (g n) 1).Nonempty := by
  sorry

end OMA.S_mo_471592
