import Mathlib

/-!
# Exactness in derived category (Steenbrink, Limits of Hodge structures): (4.6) is not a distinguished triangle

Source: https://mathoverflow.net/questions/229304
Question (quoted): "I think he just means that the above sequence is an exact triangle [...] So my question is
how to make sense of "a complex is exact in a derived category". There is only one way, i.e it form an exact
triangle ?"
Proved here: let `A` be an abelian category with a derived category `D(A)` and let `K` be an object of `D(A)`
whose cohomology `H^{-1}(K)` is zero and whose cohomology `H^0(K)` is nonzero. Then there is no distinguished
triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` in `D(A)` with `X ≅ K⟦-1⟧`, `Y ≅ K` and `Z ≅ K⟦1⟧`, whatever the morphisms are.
Relation to the question: a partial, negative remark on the reading "the sequence is an exact triangle" for
Steenbrink's Lemma (4.6), in the standard sense of a distinguished triangle (shift [1]). There
`K = i^{-1} Rj_* ℚ_{X^*}` in `D^+(Y, ℚ)` (take `A` = sheaves of `ℚ`-modules on `Y`); `K` lives in degrees `≥ 0`
and `H^0(K) = i^{-1} j_* ℚ_{X^*} ≠ 0`, and the Tate twists `(±1)` are isomorphic to the identity on
`ℚ`-sheaves. So, granting these facts, there is no distinguished triangle whose three vertices are
`K(-1)[-1]`, `K`, `K(1)[1]` in this order, whatever the maps; "exact" in (4.6) has to be read some other way,
e.g. as exactness of the induced long sequences of cohomology sheaves (the asker's Koszul argument), or as the
asker's nonstandard triangle with connecting shift (3)[3], which this theorem does not address.
Not settled here: the hypotheses on `K` are stated abstractly (the identification of `H^{-1}`, `H^0` of
`i^{-1} Rj_* ℚ_{X^*}` is not formalized); the meaning of "exact" in (4.8) and "injective" in (4.9) (per the
comment: realised by honest exact sequences of complexes) is not treated.
Modelling choices: Mathlib's `DerivedCategory A` (unbounded) with its triangulated structure and the
cohomology functors `DerivedCategory.homologyFunctor A n`; `D^+` is a full triangulated subcategory, so the
statement in `D(A)` covers it. No home-made definitions.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_229304

open CategoryTheory Limits Pretriangulated

theorem main :
    ∀ {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (K : DerivedCategory A),
      IsZero ((DerivedCategory.homologyFunctor A (-1)).obj K) →
      ¬ IsZero ((DerivedCategory.homologyFunctor A 0).obj K) →
      ¬ ∃ T ∈ distTriang (DerivedCategory A),
        Nonempty (T.obj₁ ≅ K⟦(-1 : ℤ)⟧) ∧ Nonempty (T.obj₂ ≅ K) ∧
          Nonempty (T.obj₃ ≅ K⟦(1 : ℤ)⟧) := by
  sorry

end OMA.S_mo_229304
