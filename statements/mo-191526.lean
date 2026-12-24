import Mathlib

/-!
# MO 191526: Families of sets with two intersection numbers

Source: https://mathoverflow.net/questions/191526
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `k, n` be natural numbers and `I` a set of natural numbers. A family `ℱ` of `k`-element subsets
of `{1, …, n}` is `I`-intersecting if `|A ∩ B| ∈ I` for all distinct `A, B ∈ ℱ`. The post considers
two cases with `|I| = 2`:
* `n = 49`, `k = 13`, `I = {1, 4}`, where Delsarte's linear programming bound gives `|ℱ| ≤ 196`;
* `n = 21`, `k = 13`, `I = {7, 9}`, where it gives `|ℱ| ≤ 105`;
and asks to show that the linear programming bound is not tight in both cases. We state this:
in both cases every such family has strictly fewer members than the bound.

Conventions:
* `{1, …, n}` is `Fin n`; families are `Finset (Finset (Fin n))`.
* Not tight means: no `I`-intersecting family attains the bound, i.e. `|ℱ| < 196`, resp. `< 105`.
-/

namespace OMA.S_mo_191526

/-- `ℱ` is a family of `k`-subsets of `Fin n` whose pairwise intersections have size `i` or `j`. -/
def TwoIntersecting (n k i j : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = i ∨ (A ∩ B).card = j

/-- The Delsarte linear programming bound is not attained in either case. -/
theorem main :
    (∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card < 196) ∧
    (∀ F : Finset (Finset (Fin 21)), TwoIntersecting 21 13 7 9 F → F.card < 105) := by
  sorry

end OMA.S_mo_191526
