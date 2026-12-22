import Mathlib

/-!
# Counting integral points on a surface

Source: https://mathoverflow.net/questions/253951
Credit: @aysms

Let `f` be a homogeneous polynomial with integer coefficients in four variables `a, b, c, d`,
invariant under the diagonal `SO(2)` action that rotates `(a, b)` and `(c, d)` by the same angle,
and let `V = f⁻¹(0)`. The post asks for the smallest exponent `n` with
`#(V ∩ B_R ∩ ℤ⁴) ≤ C_{f,ε} R^(n+ε)`, and in particular: can one take `n = 2`? That yes/no question
is stated here, in the affirmative. (The open-ended "smallest exponent" part is not formalized.)

Conventions.
* The variables `a, b, c, d` are `X 0, X 1, X 2, X 3` of `MvPolynomial (Fin 4) ℤ`.
* `f` is nonzero (for `f = 0`, `V` is all of `ℝ⁴` and the count grows like `R⁴`) and homogeneous
  of some degree.
* Invariance: `f (R_θ (a, b), R_θ (c, d)) = f (a, b, c, d)` for every angle `θ` and every real point,
  where `R_θ` is the rotation by `θ`.
* `B_R` is the closed Euclidean ball of radius `R` about the origin. The bound is asked for
  `R ≥ 1`: for `0 < R < 1` the set still contains the origin, so no bound `C R^(2+ε)` can hold as
  `R → 0`, and the question is about large `R`.
-/

namespace OMA.S_mo_253951

open MvPolynomial

/-- The diagonal rotation by angle `θ` of `(a, b, c, d) ∈ ℝ⁴`: both `(a, b)` and `(c, d)` are
rotated by `θ`. -/
noncomputable def rot (θ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1,
    Real.cos θ * x 2 - Real.sin θ * x 3, Real.sin θ * x 2 + Real.cos θ * x 3]

/-- `f` is invariant under the diagonal `SO(2)` action on `ℝ² × ℝ²`. -/
def IsRotationInvariant (f : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∀ (θ : ℝ) (x : Fin 4 → ℝ),
    eval (rot θ x) (f.map (Int.castRingHom ℝ)) = eval x (f.map (Int.castRingHom ℝ))

/-- The number of integer points `x ∈ ℤ⁴` with `f x = 0` and `‖x‖ ≤ R` (Euclidean norm). -/
noncomputable def count (f : MvPolynomial (Fin 4) ℤ) (R : ℝ) : ℕ :=
  Set.ncard {x : Fin 4 → ℤ | eval x f = 0 ∧ ∑ i, ((x i : ℝ)) ^ 2 ≤ R ^ 2}

/-- One can take `n = 2`: for every nonzero homogeneous rotation-invariant integer polynomial `f`
and every `ε > 0` there is a constant `C` with `#(V ∩ B_R ∩ ℤ⁴) ≤ C R^(2+ε)` for all `R ≥ 1`. -/
theorem main :
    ∀ f : MvPolynomial (Fin 4) ℤ, f ≠ 0 → (∃ k : ℕ, f.IsHomogeneous k) →
      IsRotationInvariant f →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → (count f R : ℝ) ≤ C * R ^ (2 + ε) := by
  sorry

end OMA.S_mo_253951
