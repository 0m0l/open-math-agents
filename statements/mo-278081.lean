import Mathlib

/-!
# ℤ^n is not isomorphic to a subgroup of infinite index in itself

Source: https://mathoverflow.net/questions/278081 ("A version of co-Hopf property for groups"),
question body: "A group G is called ? if G is not isomorphic to a subgroup of infinite index in
G. For example, finitely generated nilpotent groups and virtually polycyclic groups have this
property."

Stated here is the free abelian case of the body's first example (ℤ^n is finitely generated
nilpotent): for every n and every subgroup H of `Fin n → ℤ` that is isomorphic to `Fin n → ℤ`
as an additive group, H has finite index (`H.index ≠ 0`; Mathlib's index is 0 for infinite
index).

Credit: @yhay81

Not stated: the question itself (a name for the property), the general finitely generated
nilpotent and virtually polycyclic cases, and the examples of the comments.
-/

namespace OMA.S_mo_278081

theorem main :
    ∀ (n : ℕ) (H : AddSubgroup (Fin n → ℤ)), Nonempty (H ≃+ (Fin n → ℤ)) → H.index ≠ 0 := by
  sorry

end OMA.S_mo_278081
