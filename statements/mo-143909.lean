import Mathlib

/-!
# Groups in which any two elements are powers of a common element

Source: https://mathoverflow.net/questions/143909

The question asks: Is there a name for groups $G$ which satisfy the property that for any $a$
and $b$ in $G$, there is a $c\in G$ and integers $n$ and $m$ such that $a=c^n$ and $b=c^m$?
Such a group has to be abelian, and it is not hard to prove that this is equivalent to the
property that every finitely generated subgroup is cyclic.

`main` states the two precise mathematical claims made in the question, for every group `G`
satisfying (or not) the property: (1) a group with the property is abelian, and (2) the
property holds if and only if every finitely generated subgroup of `G` is cyclic. A disproof
would exhibit a group violating one of these claims.

Formalization notes:
* The property is `∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m`, with integer
  exponents as in the source (`zpow`).
* Abelian is stated as `∀ a b : G, a * b = b * a`.
* Finitely generated subgroup is `H.FG` for `H : Subgroup G`, and cyclic is `IsCyclic H`
  (the subgroup viewed as a group).
* The naming question itself is not a mathematical statement and is not formalized.
* `G` ranges over groups in an arbitrary universe.
-/

namespace OMA.S_mo_143909

theorem main : ∀ (G : Type*) [Group G],
    ((∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) → ∀ a b : G, a * b = b * a) ∧
    ((∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m) ↔
      ∀ H : Subgroup G, H.FG → IsCyclic H) := by
  sorry

end OMA.S_mo_143909
