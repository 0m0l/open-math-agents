import Mathlib

/-!
# A PTAS for maximum independent set of axis-parallel rectangles

Source: W. Gálvez, A. Khan, M. Mari, T. Mömke, M. Reddy and A. Wiese, A (2+ε)-approximation
algorithm for maximum independent set of rectangles, https://arxiv.org/abs/2106.00623;
A. Adamaszek and A. Wiese, Approximation schemes for maximum weight independent set of rectangles,
FOCS 2013.
Problem: https://lefttosolve.com/p/e-misr-ptas
Credit: @nlhoahiep

Question, as the source states it: "Given n axis-parallel rectangles in the plane (rational
coordinates), find a largest set of pairwise interior-disjoint rectangles. Is there a
polynomial-time (1−ε)-approximation for every fixed ε > 0 (unweighted case)?"

Conventions:
* A rectangle is `[x₁, x₂] × [y₁, y₂]` with rational `x₁ < x₂`, `y₁ < y₂`. Two rectangles are
  interior-disjoint if their open interiors do not meet, i.e. their `x`-intervals or their
  `y`-intervals overlap in at most a point.
* The input is a list of `n` rectangles; a solution is a set of indices `I ⊆ {0, …, n-1}` with
  pairwise interior-disjoint rectangles. The optimum is never named: "(1-ε)-approximation" is
  stated as `|output| ≥ (1-ε)|J|` for every solution `J`.
* Fixed `ε > 0`: it suffices to take `ε = 1/q`, `q ≥ 1` an integer; for every `q` there is a
  polynomial-time algorithm (its polynomial may depend on `q`, as in a PTAS).
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`.
* Encoding: two-bit symbols `[true, d]` (digit `d`) and `[false, true]` (end of a number). A rational
  is its sign digit (`true` for negative), the binary digits (`Nat.bits`) of the absolute value of
  its numerator, end, those of its denominator, end (`Rat.num`, `Rat.den`: lowest terms). A
  rectangle is `x₁, x₂, y₁, y₂`; the input is the rectangles in order. The output is the chosen
  indices, each in binary and end, in increasing order.

`main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_e_misr_ptas

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- An axis-parallel rectangle `[x₁, x₂] × [y₁, y₂]`. -/
structure Rect where
  x₁ : ℚ
  x₂ : ℚ
  y₁ : ℚ
  y₂ : ℚ

/-- The rectangle is non-degenerate. -/
def Rect.Valid (r : Rect) : Prop := r.x₁ < r.x₂ ∧ r.y₁ < r.y₂

/-- The open interiors of two rectangles are disjoint. -/
def InteriorDisjoint (r s : Rect) : Prop :=
  r.x₂ ≤ s.x₁ ∨ s.x₂ ≤ r.x₁ ∨ r.y₂ ≤ s.y₁ ∨ s.y₂ ≤ r.y₁

/-- `I` is a set of indices of pairwise interior-disjoint rectangles of `R`. -/
def IsIndependent (R : List Rect) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, i < R.length) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → InteriorDisjoint (R.getD i ⟨0, 0, 0, 0⟩) (R.getD j ⟨0, 0, 0, 0⟩)

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- A natural number in binary, then end of a number. -/
def encodeNat (m : ℕ) : List Bool := (Nat.bits m).flatMap digit ++ [false, true]

/-- A rational: sign digit, numerator, denominator. -/
def encodeRat (x : ℚ) : List Bool :=
  digit (decide (x < 0)) ++ encodeNat x.num.natAbs ++ encodeNat x.den

/-- The list of rectangles. -/
def encodeRects (R : List Rect) : List Bool :=
  R.flatMap fun r => encodeRat r.x₁ ++ encodeRat r.x₂ ++ encodeRat r.y₁ ++ encodeRat r.y₂

/-- The chosen indices, in increasing order. -/
def encodeIndices (I : Finset ℕ) : List Bool :=
  (I.sort (· ≤ ·)).flatMap encodeNat

/-- Maximum independent set of rectangles has a PTAS. -/
theorem main :
    ∀ q : ℕ, 1 ≤ q → ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ R : List Rect, (∀ r ∈ R, r.Valid) →
        ∃ I : Finset ℕ, g (encodeRects R) = encodeIndices I ∧ IsIndependent R I ∧
          ∀ J : Finset ℕ, IsIndependent R J → (q - 1) * J.card ≤ q * I.card := by
  sorry

end OMA.S_e_misr_ptas
