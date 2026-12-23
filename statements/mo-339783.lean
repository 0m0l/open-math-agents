import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The 34 singular points of the asker's sextic Fano threefold (MathOverflow 339783)

Source: https://mathoverflow.net/questions/339783, question body. For the lower bound, the
asker takes the complete intersection `X ⊂ P^5` of
`x₀² + x₁² + x₂² - x₃² - x₄² - x₅² = s²` and `x₀³ + x₁³ + x₂³ - x₃³ - x₄³ - x₅³ = s³`,
`s = x₀ + x₁ + x₂ - x₃ - x₄ - x₅`, says it has `34` ordinary double points, and says they are
located at the points all of whose coordinates are `0` or `1` and whose number of `1`'s among
`x₀, x₁, x₂` equals, or is one more than, the number of `1`'s among `x₃, x₄, x₅`.
Credit: @yhay81

Conventions. `x₀, …, x₅` are `X 0, …, X 5` in `MvPolynomial (Fin 6) ℂ`; `F` and `G` are the
two equations moved to one side. A `0/1` vector is given by `b : Fin 6 → Bool`, and `pt b` is
its point of `ℂ^6` (`1` where `b` is true). The zero vector is not a point of `P^5` and is
excluded. A point of the complete intersection `X = V(F, G)` is singular when the Jacobian
matrix of `(F, G)` there has rank at most `1`, i.e. all its `2 × 2` minors vanish.

Stated here: (1) every listed point lies on `X` and is a singular point of `X`;
(2) there are exactly `34` listed `0/1` vectors; (3) distinct listed vectors are not
proportional, so they give `34` distinct points of `P^5`.

Not stated: that these singular points are ordinary double points, that `X` has no other
singular points, and the question's actual asks (the maximal number of nodes of such a
threefold, and its rationality).
-/

namespace OMA.S_mo_339783

open MvPolynomial

/-- `s = x₀ + x₁ + x₂ - x₃ - x₄ - x₅`. -/
noncomputable def s : MvPolynomial (Fin 6) ℂ := X 0 + X 1 + X 2 - X 3 - X 4 - X 5

/-- The quadric: `x₀² + x₁² + x₂² - x₃² - x₄² - x₅² - s²`. -/
noncomputable def F : MvPolynomial (Fin 6) ℂ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2 - X 4 ^ 2 - X 5 ^ 2 - s ^ 2

/-- The cubic: `x₀³ + x₁³ + x₂³ - x₃³ - x₄³ - x₅³ - s³`. -/
noncomputable def G : MvPolynomial (Fin 6) ℂ :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 - X 3 ^ 3 - X 4 ^ 3 - X 5 ^ 3 - s ^ 3

/-- The point of `ℂ^6` with coordinate `1` where `b` is true and `0` elsewhere. -/
def pt (b : Fin 6 → Bool) : Fin 6 → ℂ := fun i => if b i then 1 else 0

/-- The asker's list: a nonzero `0/1` vector whose number of `1`'s among the first three
coordinates equals, or is one more than, the number among the last three. -/
def Listed (b : Fin 6 → Bool) : Prop :=
  (∃ i, b i = true) ∧
    ((b 0).toNat + (b 1).toNat + (b 2).toNat = (b 3).toNat + (b 4).toNat + (b 5).toNat ∨
      (b 0).toNat + (b 1).toNat + (b 2).toNat = (b 3).toNat + (b 4).toNat + (b 5).toNat + 1)

/-- The listed points are singular points of `X = V(F, G)`, there are `34` of them, and they
are pairwise non-proportional. -/
theorem main :
    (∀ b, Listed b →
      eval (pt b) F = 0 ∧ eval (pt b) G = 0 ∧
        ∀ i j, eval (pt b) (pderiv i F) * eval (pt b) (pderiv j G) -
          eval (pt b) (pderiv j F) * eval (pt b) (pderiv i G) = 0) ∧
    Nat.card {b // Listed b} = 34 ∧
    ∀ b b', Listed b → Listed b' → ∀ c : ℂ, pt b' = c • pt b → b' = b := by
  sorry

end OMA.S_mo_339783
