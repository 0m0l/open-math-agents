import Mathlib

/-!
# Bijection on closed points and isomorphism of tangent spaces does not force an isomorphism
Source: https://mathoverflow.net/questions/160132

The asker wonders whether a morphism of schemes `f : X ⟶ Y` over a field `k` which is bijective
on closed points and induces isomorphisms of Zariski tangent spaces must be an isomorphism.
The answer is no, already for finite-dimensional affine schemes over `k = ℂ`.
We state this for `Spec B ⟶ Spec A` with `f : A →ₐ[ℂ] B` a morphism of finite-dimensional
`ℂ`-algebras: `comap f` is a bijection between the closed points (the maximal ideals) of `B` and of
`A`; for every maximal ideal `m` of `B` the induced map on cotangent spaces `n/n² → m/m²`
(`n = f⁻¹ m`; this is the dual of the map of Zariski tangent spaces, and `n/n²` is the cotangent
space of the local ring at `n`) is bijective; but `f` is not a bijection, so `Spec f` is not an
isomorphism.
-/

namespace OMA.S_mo_160132

theorem main : ∃ (A : Type) (B : Type) (_ : CommRing A) (_ : CommRing B)
    (_ : Algebra ℂ A) (_ : Algebra ℂ B) (f : A →ₐ[ℂ] B),
    Module.Finite ℂ A ∧ Module.Finite ℂ B ∧
    Set.BijOn (Ideal.comap f) {m : Ideal B | m.IsMaximal} {n : Ideal A | n.IsMaximal} ∧
    (∀ m : Ideal B, m.IsMaximal →
      Function.Bijective (Ideal.mapCotangent (Ideal.comap f m) m f le_rfl)) ∧
    ¬ Function.Bijective f := by
  sorry

end OMA.S_mo_160132
