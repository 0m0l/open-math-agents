import Mathlib

/-!
# Separating the principal series characters of GL₂(ℂ)

Source: https://mathoverflow.net/questions/158130

For a nonzero integer angular exponent `q` and a complex parameter `s` with
`s.re = 0`, the question asks for a smooth test function, compactly supported
modulo the scalar center, that separates the traces of the normalized principal
series `I_q(s)` and `I_q(-s)`. The inducing character on an upper triangular
matrix with diagonal `(a,b)` is `(|a|² / |b|²)^s * (a / |a|)^q`.
The post singles out `q = 1` and states no nonvanishing condition on `s`.

We use the regular character density for normalized induction, with denominator
`|a-b|² / |ab|` and a sum over the two orders of the eigenvalues. See
https://www-users.cse.umn.edu/~garrett/m/v/characters_ps.pdf for the principal
series character computation. We extend the density by zero on the singular set.

Test functions transform by the inverse central character, as in the post.
The product of the test function and the density is then invariant under the
center. The Haar integral over the determinant shell `1 ≤ |det| ≤ 2` represents
its quotient integral up to a common positive constant. Indeed, the positive
scalar factor of the center has Haar measure `dr/r`, and the remaining scalar
factor is the compact circle. For the quotient test space, a function on the
determinant-norm-one slice can be averaged against the circle character and
extended by positive scalar invariance.
-/

namespace OMA.S_mo_158130

open MeasureTheory
open scoped Matrix.Norms.Elementwise

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- The angular character on a nonzero scalar. -/
noncomputable def phase (z : ℂ) : ℂ :=
  z / (‖z‖ : ℂ)

/-- The complex-place absolute value is the square of the complex norm. -/
noncomputable def inducingChar (q : ℤ) (s a b : ℂ) : ℂ :=
  Complex.cpow (↑((‖a‖ / ‖b‖) ^ (2 : ℕ)) : ℂ) s * phase a ^ q

/-- The discriminant of the characteristic polynomial of a two-by-two matrix. -/
noncomputable def discr (g : Mat₂) : ℂ :=
  g.trace ^ (2 : ℕ) - 4 * g.det

/-- The regular character of the normalized principal series `I_q(s)`. -/
noncomputable def charDensity (q : ℤ) (s : ℂ) (g : Mat₂) : ℂ :=
  if g.det = 0 ∨ discr g = 0 then 0
  else
    let d := Complex.cpow (discr g) (1 / 2)
    let a := (g.trace + d) / 2
    let b := (g.trace - d) / 2
    (inducingChar q s a b + inducingChar q s b a) *
      ((‖g.det‖ / ‖discr g‖ : ℝ) : ℂ)

/-- Integrate the character against the test function, with Haar density
`|det g|⁻⁴` relative to the additive volume on complex matrices. -/
noncomputable def principalTrace (q : ℤ) (s : ℂ) (φ : Mat₂ → ℂ) : ℂ :=
  let μ : Measure (Fin 2 → Fin 2 → ℂ) := volume
  ∫ g in {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2},
    φ g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ) ∂μ

/-- A smooth test function of inverse central character on GL₂(ℂ) whose nonzero
locus lies in the scalar saturation of a compact set of invertible matrices. -/
def IsTestFunction (q : ℤ) (φ : Mat₂ → ℂ) : Prop :=
  ContDiffOn ℝ ⊤ φ {g : Mat₂ | g.det ≠ 0} ∧
  (∀ (z : ℂ) (g : Mat₂), z ≠ 0 → g.det ≠ 0 → φ (z • g) = phase z ^ (-q) * φ g) ∧
  ∃ K : Set Mat₂, IsCompact K ∧ K ⊆ {g : Mat₂ | g.det ≠ 0} ∧
    ∀ g : Mat₂, g.det ≠ 0 → φ g ≠ 0 →
      ∃ z : ℂ, z ≠ 0 ∧ ∃ k ∈ K, g = z • k

theorem main :
    ∀ (q : ℤ) (s : ℂ), q ≠ 0 → s.re = 0 →
      ∃ φ : Mat₂ → ℂ, IsTestFunction q φ ∧ principalTrace q s φ ≠ principalTrace q (-s) φ := by
  sorry

end OMA.S_mo_158130
