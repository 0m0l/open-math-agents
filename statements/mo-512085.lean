import Mathlib

/-!
# Exact maximin placement on a convex polygon boundary

Source: https://mathoverflow.net/questions/512085
Credit: @romechenko

This version uses bit complexity on rational polygon vertices. The
number of points is written in unary, so the time bound may be
polynomial in that number. A returned coordinate denotes the unique
real root of an integer polynomial in a specified rational interval.
Squared Euclidean distances give the same optimizing placements.
-/

namespace OMA.S_mo_512085

abbrev Point := ℝ × ℝ

structure Input where
  vertices : List (ℚ × ℚ)
  pointCount : ℕ

structure RootDescription where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ

abbrev PlacementCode := List (RootDescription × RootDescription)

def encodeNat (n : ℕ) : List Bool :=
  let bits := (Nat.digits 2 n).map fun b => b == 1
  List.replicate bits.length true ++ [false] ++ bits

def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ encodeNat x.den

def encodeInput (I : Input) : List Bool :=
  List.replicate I.pointCount true ++ [false] ++ encodeNat I.vertices.length ++
    (I.vertices.map fun p => encodeRat p.1 ++ encodeRat p.2).flatten

def encodeRoot (r : RootDescription) : List Bool :=
  encodeNat r.coefficients.length ++ (r.coefficients.map encodeInt).flatten ++
    encodeRat r.lower ++ encodeRat r.upper

def encodePlacement (s : PlacementCode) : List Bool :=
  encodeNat s.length ++ (s.map fun p => encodeRoot p.1 ++ encodeRoot p.2).flatten

def Represents (r : RootDescription) (x : ℝ) : Prop :=
  let p : Polynomial ℝ := ∑ j ∈ Finset.range r.coefficients.length,
    Polynomial.monomial j ((r.coefficients[j]?).getD 0 : ℝ)
  x ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ) ∧ p.eval x = 0 ∧
    ∀ y ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ), p.eval y = 0 → y = x

def region (I : Input) : Set Point :=
  convexHull ℝ {p | ∃ q ∈ I.vertices, p = ((q.1 : ℝ), (q.2 : ℝ))}

def squaredDistance (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def Feasible (I : Input) (P : Fin I.pointCount → Point) (r : ℝ) : Prop :=
  (∀ i, P i ∈ frontier (region I)) ∧
  ∀ i j, i ≠ j → r ≤ squaredDistance (P i) (P j)

theorem main :
    ∃ solve : Input → PlacementCode,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePlacement solve) ∧
      ∀ I : Input, 2 ≤ I.pointCount → (interior (region I)).Nonempty →
        ∃ (P : Fin I.pointCount → Point) (r : ℝ),
          (solve I).length = I.pointCount ∧
          (∀ i : Fin I.pointCount, ∃ c : RootDescription × RootDescription,
            (solve I)[i.val]? = some c ∧ Represents c.1 (P i).1 ∧ Represents c.2 (P i).2) ∧
          Feasible I P r ∧
          ∀ (Q : Fin I.pointCount → Point) (s : ℝ), Feasible I Q s → s ≤ r := by
  sorry

end OMA.S_mo_512085
