import Mathlib

/-!
Source: https://mathoverflow.net/questions/456984
Credit: @mjkang-estrella

Can a real conjugate of the displayed copy of SL₄ in SL₈ be defined over the rationals
and be anisotropic over the rationals?

The eight coordinates are indexed by `Fin 4 × Fin 2`, using the two real components
of each complex coordinate. A real matrix acting on four complex coordinates therefore
acts on eight real coordinates as two copies of itself. Its conjugating matrix is
a unit in the matrix ring with determinant one.

The real algebraic subgroup is represented by its ideal of polynomial equations in the
matrix entries. It is defined over the rationals when that ideal is the extension of
a rational ideal. This uses the usual reduced algebraic-group structure, whose real
points are Zariski dense for the displayed real form and its real conjugates.

Anisotropic means there is no nontrivial rational cocharacter. Over an infinite
field a cocharacter into a matrix group is represented by a finite Laurent polynomial
in the parameter, with matrix coefficients, satisfying the unit and multiplication
laws and the equations of the group. Such a cocharacter has a positive-dimensional
split torus as its image.

The question was answered negatively on MathOverflow.
-/

namespace OMA.S_mo_456984

abbrev Index := Fin 4 × Fin 2
abbrev BigMatrix (K : Type) := Matrix Index Index K
abbrev SmallMatrix (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev Coordinates := Index × Index

/-- Realification of a real matrix acting on complex coordinates. -/
def duplicate (m : SmallMatrix ℝ) : BigMatrix ℝ :=
  Matrix.blockDiagonal (fun _ : Fin 2 => m)

/-- Real points of the conjugate, given as a set of eight-by-eight matrices. -/
def conjugatePoints (g : (BigMatrix ℝ)ˣ) : Set (BigMatrix ℝ) :=
  {m | ∃ a : SmallMatrix ℝ, a.det = 1 ∧ m = g.val * duplicate a * g.inv}

/-- Forget the two separate arguments of the matrix entries when evaluating polynomials. -/
def entries {K : Type} (m : BigMatrix K) : Coordinates → K := fun ij => m ij.1 ij.2

/-- The subgroup is defined over the rationals if its real equations descend. -/
def DefinedOverQ (G : Set (BigMatrix ℝ)) : Prop :=
  ∃ I : Ideal (MvPolynomial Coordinates ℚ),
    MvPolynomial.vanishingIdeal ℝ (entries '' G) =
      I.map (MvPolynomial.map (algebraMap ℚ ℝ))

/-- Evaluation of a rational matrix Laurent polynomial at a nonzero rational. -/
def evalLaurent (f : ℤ →₀ BigMatrix ℚ) (t : ℚˣ) : BigMatrix ℚ :=
  f.sum (fun n a => (t.val ^ n) • a)

/-- A nonconstant rational homomorphism from the split one-dimensional torus. -/
def HasSplitCocharacter (G : Set (BigMatrix ℝ)) : Prop :=
  ∃ f : ℤ →₀ BigMatrix ℚ,
    evalLaurent f 1 = 1 ∧
    (∀ s t : ℚˣ, evalLaurent f (s * t) = evalLaurent f s * evalLaurent f t) ∧
    (∃ t : ℚˣ, evalLaurent f t ≠ 1) ∧
    (∀ t : ℚˣ, (evalLaurent f t).map (algebraMap ℚ ℝ) ∈ G)

theorem main : ∃ g : (BigMatrix ℝ)ˣ,
    g.val.det = 1 ∧ DefinedOverQ (conjugatePoints g) ∧
      ¬ HasSplitCocharacter (conjugatePoints g) := by
  sorry

end OMA.S_mo_456984
