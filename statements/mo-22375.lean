import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Basic

/-!
Source: https://mathoverflow.net/questions/22375
Credit: @Kay0k1

Affine sl2, integral real-root linkage. Write L = k + 2 for the shifted
level, x = lambda(h1) + 1 for the shifted finite coordinate and d for
the degree. The other shifted simple coroot coordinate is L - x.
The two constructors act by the simple dot reflections. Steps in either
direction are allowed since each reflection is involutive.

We classify the entire orbit including the degree, not just its projection
to finite weights. Every noncritical orbit contains an injective integer
family; at critical level this persists except on the fixed line x = 0.
Thus the usual real-root linkage already precludes singleton blocks at
noncritical integral level if linked weights label simples in the same block.
The representation-theoretic linkage theorem and extra imaginary-root
linkage at critical level are outside the statement.
-/

namespace OMA.S_mo_22375

inductive Orbit (L x d : ℤ) : ℤ → ℤ → Prop
  | start : Orbit L x d x d
  | finite {y e} : Orbit L x d y e → Orbit L x d (-y) e
  | affine {y e} : Orbit L x d y e → Orbit L x d (2*L-y) (e+y-L)

theorem main :
    ∀ L x d : ℤ,
      (∀ y e, Orbit L x d y e ↔ ∃ n : ℤ,
        (y = x + 2*n*L ∨ y = -(x + 2*n*L)) ∧ e = d - n*x - n^2*L) ∧
      ((L = 0 ∧ x = 0 ∧ ∀ y e, Orbit L x d y e → y = x ∧ e = d) ∨
        ∃ f : ℤ → ℤ × ℤ, Function.Injective f ∧ ∀ n, Orbit L x d (f n).1 (f n).2) := by
  sorry

end OMA.S_mo_22375
