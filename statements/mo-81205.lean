import Mathlib

/-!
# Shadows of projective varieties

Source: https://mathoverflow.net/questions/81205 (Daryl Cooper, 2011-11-17; CC BY-SA).
Credit: @Toolbloxindex

If V is a variety in $P({\mathbb K}^{n+1})$, is the shadow of V a variety in $P({\mathbb C}^{n+1})$ ?
The claim is that the shadow of every projective zero locus of finitely many homogeneous
polynomials over the nonstandard complex field is a projective zero locus of finitely many
homogeneous polynomials over the standard complex field, in the same ambient dimension.

Conventions: The dimension `n` is a natural number, and vectors have coordinates indexed by
`Fin (n + 1)`. Mathlib's `Projectivization` identifies nonzero vectors up to nonzero scalar
multiplication. A finite list of equations is indexed by `Fin m`; each `MvPolynomial` has
its own homogeneous degree. Vanishing can be tested on Mathlib's chosen representative
because the equations are homogeneous. The standard fields are `ℝ` and `ℂ`. The hyperreal
field is an arbitrary proper ordered real closed extension of `ℝ`, equivalently a proper
elementary extension as an ordered field. Its algebraic closure realizes its
complexification, with real and imaginary coordinates taken relative to a chosen square root
of `-1`. Two coordinates are infinitesimally close when each of the real and imaginary
differences has absolute value smaller than every positive standard real. Membership in the
shadow uses an existential choice of both projective representatives.

Not stated here: The single-equation standard-part description, the assertion for projective
subspaces, and the suggested connection with Bishop's theorem.
-/

namespace OMA.S_mo_81205

/-- Projective space with `n + 1` homogeneous coordinates over `F`. -/
abbrev ProjectiveSpace (F : Type*) [Field F] (n : ℕ) :=
  Projectivization F (Fin (n + 1) → F)

/-- A projective zero locus of a finite family of homogeneous polynomials. -/
def IsProjectiveZeroLocus {F : Type*} [Field F] {n : ℕ}
    (V : Set (ProjectiveSpace F n)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → MvPolynomial (Fin (n + 1)) F),
    (∀ j, ∃ d : ℕ, (f j).IsHomogeneous d) ∧
      ∀ p, (p ∈ V ↔ ∀ j, (f j).eval p.rep = 0)

/-- A square root of `-1` in the algebraic closure, used as the imaginary unit. -/
noncomputable def imaginaryUnit (H : Type*) [Field H] : AlgebraicClosure H :=
  Classical.choose
    (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure H) (Nat.zero_lt_succ 1))

/-- The real and imaginary parts of the nonstandard coordinate are infinitesimally
close to the corresponding parts of the standard complex coordinate. -/
def InfinitesimallyClose {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) (z : ℂ) (w : AlgebraicClosure H) : Prop :=
  ∃ a b : H,
    w = algebraMap H (AlgebraicClosure H) a +
      algebraMap H (AlgebraicClosure H) b * imaginaryUnit H ∧
    ∀ ε : ℝ, (0 < ε → (|a - e z.re| < e ε ∧ |b - e z.im| < e ε))

/-- Standard projective points with a representative infinitesimally close,
coordinate by coordinate, to a representative of a point in `V`. -/
def shadow {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    Set (ProjectiveSpace ℂ n) :=
  {p | ∃ (z : Fin (n + 1) → ℂ) (hz : z ≠ 0),
    Projectivization.mk ℂ z hz = p ∧
      ∃ (w : Fin (n + 1) → AlgebraicClosure H) (hw : w ≠ 0),
        Projectivization.mk (AlgebraicClosure H) w hw ∈ V ∧
          ∀ i, InfinitesimallyClose e (z i) (w i)}

theorem main :
    ∀ {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]
      (e : ℝ →+*o H) (_ : ¬ Function.Surjective e)
      (n : ℕ) (V : Set (ProjectiveSpace (AlgebraicClosure H) n)),
      (IsProjectiveZeroLocus V → IsProjectiveZeroLocus (shadow e V)) := by
  sorry

end OMA.S_mo_81205
