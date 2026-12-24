import Mathlib

/-!
# Do K-well generated categories exist for any regular K?

Source: https://mathoverflow.net/questions/509666
Credit: @bufoproover

For every infinite regular cardinal K, does there exist a K-well generated
triangulated category that is not K'-well generated for any smaller infinite
regular cardinal K'? At K = ℵ₀, well generation means compact generation,
and there is no smaller infinite regular cardinal to exclude. The source
would also accept the weaker result that for each infinite regular K' there
is a well-generated triangulated category that is not K'-well generated.
The statement below is the exact-rank assertion. ([mathoverflow.net](https://mathoverflow.net/questions/509666/do-k-well-generated-categories-exist-for-any-regular-k))

For an arbitrary universe u, the cardinals, hom types, generator index type,
and coproduct index types are in universe u. The object type is in universe
u + 1, and the category must admit coproducts indexed by every type in
universe u, including the empty type.

Well generation is expressed in the factorization form of the Krause
criterion. A small family of generators is closed up to isomorphism under
all integer shifts and detects zero objects by vanishing of all maps from
the generators. Each map from a generator to a coproduct factors through a
subcoproduct on strictly fewer than K indices. In addition, each such map
factors through a coproduct of generators indexed by the original index
type, with the map to the target coproduct induced by maps to the
corresponding summands. ([ems.press](https://ems.press/content/serial-article-files/25875))
-/

namespace OMA.S_mo_509666

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

def WellGenerated.{u} (C : Type (u + 1)) [Category.{u} C]
    [Preadditive C] [HasShift C ℤ] [HasCoproducts.{u} C]
    (K : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (G : A → C),
    (∀ (a : A) (n : ℤ), ∃ b : A,
      Nonempty ((shiftFunctor C n).obj (G a) ≅ G b)) ∧
    (∀ X : C, (∀ (a : A) (f : G a ⟶ X), f = 0) → IsZero X) ∧
    (∀ (a : A) (I : Type u) (X : I → C) (f : G a ⟶ ∐ X),
      ∃ (J : Set I) (g : G a ⟶ ∐ (fun j : ↥J => X j.1)),
        Cardinal.mk (↥J) < K ∧
          f = g ≫ Limits.Sigma.desc (fun j : ↥J => Limits.Sigma.ι X j.1)) ∧
    (∀ (a : A) (I : Type u) (X : I → C) (f : G a ⟶ ∐ X),
      ∃ (s : I → A) (p : ∀ i : I, G (s i) ⟶ X i)
        (g : G a ⟶ ∐ (fun i : I => G (s i))),
        f = g ≫ Limits.Sigma.map p)

def HasExactGenerationRank.{u} (K : Cardinal.{u}) : Prop :=
  ∃ (C : Type (u + 1)) (cat : Category.{u} C),
    letI := cat
    ∃ add : Preadditive C,
      letI := add
      ∃ zero : HasZeroObject C,
        letI := zero
        ∃ shift : HasShift C ℤ,
          letI := shift
          ∃ addShift : ∀ n : ℤ, (shiftFunctor C n).Additive,
            letI := addShift
            ∃ pretriangulated : Pretriangulated C,
              letI := pretriangulated
              ∃ coproducts : HasCoproducts.{u} C,
                letI := coproducts
                IsTriangulated C ∧ WellGenerated C K ∧
                  ∀ K' : Cardinal.{u}, K'.IsRegular → K' < K → ¬ WellGenerated C K'

theorem main : ∀ K : Cardinal, K.IsRegular → HasExactGenerationRank K := by
  sorry

end OMA.S_mo_509666
