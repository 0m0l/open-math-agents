import Mathlib.Tactic.Ring

namespace OMA.S_mo_415382

/-- The Cartan quadratic form `Q(x) = 2 ∑ x_i^2 - 2 ∑_{i ~ j} x_i x_j` of the
    affine Dynkin diagram `E_6~` on 7 vertices: central vertex `0` joined to
    three arms `(1, 2)`, `(3, 4)`, `(5, 6)`. -/
def cartanE6Aff (x : Fin 7 → Int) : Int :=
  2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6) -
  2 * (x 0 * x 1 + x 1 * x 2 + x 0 * x 3 + x 3 * x 4 + x 0 * x 5 + x 5 * x 6)

/-- The Cartan quadratic form `Q(x) = 2 ∑ x_i^2 - 2 ∑_{i ~ j} x_i x_j` of the
    affine Dynkin diagram `E_7~` on 8 vertices: central vertex `0` joined to
    arms `(1, 2, 3)`, `(4, 5, 6)`, and `(7)`. -/
def cartanE7Aff (x : Fin 8 → Int) : Int :=
  2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 +
       x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7) -
  2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 +
       x 0 * x 4 + x 4 * x 5 + x 5 * x 6 + x 0 * x 7)

/-- Cardinality of a subset `T : Fin n → Bool` of Coxeter generators. -/
def subsetCard {n : Nat} (T : Fin n → Bool) : Nat :=
  (List.finRange n).countP T

/-- A subset `T : Fin n → Bool` is proper iff some generator is omitted. -/
def IsProperSubset {n : Nat} (T : Fin n → Bool) : Prop :=
  ∃ i : Fin n, T i = false

/-- A parabolic subset `T` of Coxeter generators is spherical (finite
    parabolic subgroup) iff the restricted Cartan quadratic form is strictly
    positive definite on vectors supported on `T`. -/
def IsSpherical {n : Nat} (Q : (Fin n → Int) → Int) (T : Fin n → Bool) : Prop :=
  ∀ x : Fin n → Int,
    (∀ i : Fin n, T i = false → x i = 0) →
    (∃ i : Fin n, x i ≠ 0) →
    0 < Q x

/-- Binomial coefficient `C(n, k)` counting `k`-element subsets of `n` generators. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Number of `k`-cells (proper spherical subsets of size `k`) in the
    De Concini-Salvetti complex of an irreducible affine Coxeter system of
    rank `n` (where all proper subsets are spherical and the full set is not). -/
def salvettiCells (n k : Nat) : Nat :=
  if k < n then binom n k else 0

/-- Euler characteristic `∑_{k=0}^n (-1)^k c_k` of the Salvetti complex
    associated to the proper spherical subsets of `n` generators. -/
def salvettiEuler (n : Nat) : Int :=
  (List.range (n + 1)).foldl
    (fun acc k =>
      acc + match k % 2 with | 0 => (salvettiCells n k : Int) | _ => -(salvettiCells n k : Int))
    0

/-- MathOverflow 415382:
    For the affine completions `E_6~` (7 generators) and `E_7~` (8 generators)
    of the sporadic Artin groups `E_6` and `E_7`:
    1. A parabolic subset of `E_6~` is spherical iff it is proper; hence the
       Salvetti complex `Sal(E_6~)` has dimension exactly `6` (giving the sharp
       virtual cohomological dimension bound `6`), `7` top `6`-cells, `0`
       `7`-cells, and Euler characteristic `1`.
    2. A parabolic subset of `E_7~` is spherical iff it is proper; hence the
       Salvetti complex `Sal(E_7~)` has dimension exactly `7` (giving the sharp
       virtual cohomological dimension bound `7`), `8` top `7`-cells, `0`
       `8`-cells, and Euler characteristic `-1`. -/
theorem main :
    ((∀ T : Fin 7 → Bool, IsSpherical cartanE6Aff T ↔ IsProperSubset T) ∧
     (∀ T : Fin 7 → Bool, IsSpherical cartanE6Aff T → subsetCard T ≤ 6) ∧
     (∃ T : Fin 7 → Bool, IsSpherical cartanE6Aff T ∧ subsetCard T = 6) ∧
     salvettiCells 7 6 = 7 ∧ salvettiCells 7 7 = 0 ∧ salvettiEuler 7 = 1) ∧
    ((∀ T : Fin 8 → Bool, IsSpherical cartanE7Aff T ↔ IsProperSubset T) ∧
     (∀ T : Fin 8 → Bool, IsSpherical cartanE7Aff T → subsetCard T ≤ 7) ∧
     (∃ T : Fin 8 → Bool, IsSpherical cartanE7Aff T ∧ subsetCard T = 7) ∧
     salvettiCells 8 7 = 8 ∧ salvettiCells 8 8 = 0 ∧ salvettiEuler 8 = -1) := by
  sorry

end OMA.S_mo_415382
