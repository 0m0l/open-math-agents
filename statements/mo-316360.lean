import Mathlib
/-! # Different notions of a stabilizer of a group action in characteristic p?
Source: https://mathoverflow.net/questions/316360

For the action of G_m on A¹ given by g • x = g²x, the stabilizer
of 1 and the trivial subgroup have identical points over every field of
characteristic two, but distinct points over the F₂-algebra of dual numbers.
Thus field-valued points do not determine the scheme-theoretic stabilizer.
The two functors are expressed by their defining equations on units.
-/
namespace OMA.S_mo_316360

theorem main :
    (∀ (K : Type) [Field K] [CharP K 2],
      ∀ g : Kˣ, ((g : K)^2 * 1 = 1 ↔ g = 1)) ∧
    (∃ g : (TrivSqZeroExt (ZMod 2) (ZMod 2))ˣ,
      (g : TrivSqZeroExt (ZMod 2) (ZMod 2))^2 * 1 = 1 ∧ g ≠ 1) := by
  sorry
end OMA.S_mo_316360
