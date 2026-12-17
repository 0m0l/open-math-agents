import Mathlib

/-!
# Signed lattice-point shells for multivariate Ehrhart reciprocity

Source https://mathoverflow.net/questions/296515

Keep the nonnegative dilations fixed. Dilate the polytopes with negative
parameters by the absolute values of those parameters times a common
integer `j`. Center each polytope at a lattice point before forming
the Minkowski sum. The lattice-point shells record first entry into these
nested sums. A point entering at step `j` is decorated by a subset of
size `j` of a set with `d` elements and carries the sign `(-1)^j`.
Here `d` is any bound for the degree along the indicated affine line.

For the question in the comment, form the actual signed Minkowski sum,
choosing the closed polytope or its relative interior independently in
each summand. Reflection of the negative summands gives the closed count
and an upper bound for every choice. Even with a fixed mixed-sign coefficient
vector and a fixed choice of open summands, the value of the original
polynomial at that vector does not determine the signed Minkowski count.
-/

namespace OMA.S_mo_296515

open Polynomial
open scoped BigOperators

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Lattice (n : ℕ) := Fin n → ℤ

/-- The standard inclusion of the integer lattice. -/
def lattice {n : ℕ} : Lattice n →+ Point n where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- The lattice points of a Minkowski sum of dilated, translated polytopes. -/
def latticePoints {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (w : Fin m → ℕ) : Set (Lattice n) :=
  {x | ∃ y : Fin m → Point n, (∀ i, y i ∈ Q i) ∧
    lattice x = ∑ i, (w i : ℝ) • (y i - lattice (v i))}

/-- The affine substitution that reaches the requested parameters at minus one. -/
noncomputable def rayPoly {m : ℕ} (k : Fin m → ℤ) (i : Fin m) : Polynomial ℚ :=
  if 0 ≤ k i then C (k i : ℚ) else X * C (-(k i : ℚ))

/-- The same affine substitution at a nonnegative integer. -/
def ray {m : ℕ} (k : Fin m → ℤ) (j : ℕ) (i : Fin m) : ℕ :=
  if 0 ≤ k i then (k i).toNat else j * (-k i).toNat

/-- The restriction of the multivariate Ehrhart polynomial to the affine line. -/
noncomputable def restrict {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (k : Fin m → ℤ) :
    Polynomial ℚ :=
  MvPolynomial.eval₂ Polynomial.C (rayPoly k) P

/-- A shell consists of the lattice points that enter for the first time at step `j`. -/
def shell {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n)
    (k : Fin m → ℤ) : ℕ → Set (Lattice n)
  | 0 => latticePoints Q v (ray k 0)
  | j + 1 => latticePoints Q v (ray k (j + 1)) \ latticePoints Q v (ray k j)

/-- The polynomial agrees with the closed Minkowski counts on the nonnegative grid. -/
def Counts {n m : ℕ} (Q : Fin m → Set (Point n)) (P : MvPolynomial (Fin m) ℚ) : Prop :=
  ∀ w : Fin m → ℕ, MvPolynomial.eval (fun i => (w i : ℚ)) P =
    ((latticePoints Q (fun _ => 0) w).ncard : ℚ)

/-- Keep the original integer coefficient on every summand, including negative coefficients. -/
def signedPoints {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ)
    (opened : Fin m → Bool) : Set (Lattice n) :=
  {x | ∃ y : Fin m → Point n,
    (∀ i, y i ∈ if opened i then intrinsicInterior ℝ (Q i) else Q i) ∧
    lattice x = ∑ i, (k i : ℝ) • y i}

/-- Negate the polytopes whose coefficients are negative. -/
def reflected {n m : ℕ} (Q : Fin m → Set (Point n)) (k : Fin m → ℤ) :
    Fin m → Set (Point n) :=
  fun i => if k i < 0 then (fun y => -y) '' Q i else Q i

/-- The square with vertices in `{0,a} × {0,a}` for a positive integer `a`. -/
def square (a : ℕ) : Fin 2 → Set (Point 2) :=
  fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (a : ℝ))

/-- The two summands have opposite unit coefficients. -/
def mixed : Fin 2 → ℤ := ![1, -1]

/-- Signed lattice-point shells give a formula at every integer vector. -/
def ShellFormula : Prop :=
    ∀ {n m : ℕ} (Q : Fin m → Set (Point n)) (v : Fin m → Lattice n),
      (∀ i, IsCompact (Q i)) → (∀ i, Convex ℝ (Q i)) → (∀ i, lattice (v i) ∈ Q i) →
      ∀ (P : MvPolynomial (Fin m) ℚ), Counts Q P →
        ∀ (k : Fin m → ℤ) (d : ℕ), (restrict P k).natDegree ≤ d →
          MvPolynomial.eval (fun i => (k i : ℚ)) P =
            ∑ j ∈ Finset.range (d + 1),
              (-1 : ℚ) ^ j * (d.choose j : ℚ) * ((shell Q v k j).ncard : ℚ)

/-- The reflected Ehrhart value counts the closed sum and bounds all partial openings. -/
def ReflectedFormula : Prop :=
  ∀ {n m : ℕ} (Q : Fin m → Set (Point n)), (∀ i, IsCompact (Q i)) →
    ∀ (k : Fin m → ℤ) (opened : Fin m → Bool) (R : MvPolynomial (Fin m) ℚ),
      Counts (reflected Q k) R →
      (signedPoints Q k opened).Finite ∧
      ((signedPoints Q k opened).ncard : ℚ) ≤
        MvPolynomial.eval (fun i => ((k i).natAbs : ℚ)) R ∧
      ((signedPoints Q k (fun _ => false)).ncard : ℚ) =
        MvPolynomial.eval (fun i => ((k i).natAbs : ℚ)) R

/-- Both square families give value one at the same vector, with distinct counts for
every matching choice of open summands. -/
def MixedCounterexample : Prop :=
  (∀ a : ℕ, 0 < a → ∀ i : Fin 2,
    (∃ V : Finset (Lattice 2), convexHull ℝ (lattice '' (V : Set (Lattice 2))) = square a i) ∧
      (interior (square a i)).Nonempty) ∧
  ∃ P R : MvPolynomial (Fin 2) ℚ, Counts (square 1) P ∧ Counts (square 2) R ∧
    MvPolynomial.eval (fun i => (mixed i : ℚ)) P = 1 ∧
    MvPolynomial.eval (fun i => (mixed i : ℚ)) R = 1 ∧
    ∀ opened : Fin 2 → Bool,
      (signedPoints (square 1) mixed opened).ncard =
        (if opened 0 || opened 1 then 1 else 9) ∧
      (signedPoints (square 2) mixed opened).ncard =
        (if opened 0 || opened 1 then 9 else 25)

/-- A signed combinatorial evaluation, together with the signed Minkowski-count comparison. -/
theorem main : ShellFormula ∧ ReflectedFormula ∧ MixedCounterexample := by
  sorry

end OMA.S_mo_296515
