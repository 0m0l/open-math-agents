import Mathlib

/-!
# Colimits of n-fold categories

Source: https://mathoverflow.net/questions/220177 (Maxime Lucas, 6 October 2015)
Credit: @sobrien032

"Is something known about colimits of $n$-fold categories?

Intuitively, finite coproducts exist. What about coequalizers?"

`main` states that for every natural number `n`, the category of `n`-fold categories
has all small colimits, in particular finite coproducts and coequalizers.

Conventions:
* Colimits are ordinary categorical colimits and morphisms are strict `n`-fold functors.
  This is the strict reading confirmed in Zhen Lin's comments on the question. The sets in
  the nerve and the objects and arrows of the indexing categories are small in universe `u`.
* `Grid n` is the product of `n` copies of Mathlib's simplex category. `FoldCat n`
  uses the multisimplicial nerve model: a presheaf of sets on `Grid n` whose restriction to
  every coordinate line satisfies the strict Segal condition, with natural transformations
  as morphisms. `coordinateLine` varies one coordinate and fixes all the others.
* `stringCocone m` includes the `m + 1` consecutive edges into `[m + 1]`.
  Each shared vertex maps to the target of one edge and the source of the next.
  Applying the presheaf reverses these arrows. The resulting cone is limiting precisely
  when an `(m + 1)`-simplex is uniquely specified by its string of composable edges.
  This includes all positive lengths. Length one is automatic and degree zero supplies
  the objects in that direction.
* To see the equivalence with the recursive internal-category definition, curry off one
  simplicial direction. The remaining directions give the previous-stage nerves at each
  level, and limits of those nerves are computed degreewise since limits commute with the
  Segal limits. The outer Segal limit then specifies strings of composable arrows in the
  previous-stage category. Levels zero and one recover objects and arrows. The two faces
  give source and target, the degeneracy gives identities, and the middle face at level
  two gives composition using the Segal isomorphism. The simplicial identities at levels
  two and three give the unit and associativity laws. Conversely the internal nerve has
  these strings as its levels, and natural transformations correspond to internal functors.
  At `n = 0` the index category has one object and one arrow and there are no coordinate
  tests, so evaluation gives the category of sets.
* Cartesian closedness is background in the question. The request for existing results
  is expressed by the colimit existence assertion and carries no separate bibliographic claim.
-/

namespace OMA.S_mo_220177

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

abbrev Grid (n : ℕ) := Fin n → SimplexCategory

open Classical in
def coordinateLine {n : ℕ} (i : Fin n) (x : Grid n) :
    SimplexCategory ⥤ Grid n :=
  Functor.pi' fun j => if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x j)

abbrev stringShape (m : ℕ) : MultispanShape where
  L := Fin m
  R := Fin (m + 1)
  fst := Fin.castSucc
  snd := Fin.succ

def stringIndex (m : ℕ) : MultispanIndex (stringShape m) SimplexCategory where
  left _ := ⦋0⦌
  right _ := ⦋1⦌
  fst _ := SimplexCategory.δ 0
  snd _ := SimplexCategory.δ 1

def stringCocone (m : ℕ) : Multicofork (stringIndex m) :=
  Multicofork.ofπ (stringIndex m) ⦋m + 1⦌ SimplexCategory.mkOfSucc (by
    intro a
    change SimplexCategory.δ 0 ≫ SimplexCategory.mkOfSucc a.castSucc =
      SimplexCategory.δ 1 ≫ SimplexCategory.mkOfSucc a.succ
    rw [SimplexCategory.δ_zero_mkOfSucc, SimplexCategory.δ_one_mkOfSucc,
      Fin.succ_castSucc])

abbrev GridPresheaf (n : ℕ) := (Grid n)ᵒᵖ ⥤ Type u

abbrev TestIndex (n : ℕ) := Fin n × Grid n × ℕ

abbrev gridDiagram {n : ℕ} (t : TestIndex n) :=
  (stringIndex t.2.2).multispan ⋙ coordinateLine t.1 t.2.1

def gridCocone {n : ℕ} (t : TestIndex n) : Cocone (gridDiagram t) :=
  (coordinateLine t.1 t.2.1).mapCocone (stringCocone t.2.2)

def segalObjects (n : ℕ) : ObjectProperty (GridPresheaf.{u} n) :=
  fun X => ∀ t : TestIndex n, Nonempty (IsLimit (X.mapCone (gridCocone t).op))

abbrev FoldCat (n : ℕ) := (segalObjects.{u} n).FullSubcategory

/-- The category of small strict n-fold categories has all small colimits. -/
theorem main : ∀ n : ℕ, HasColimitsOfSize.{u, u} (FoldCat.{u} n) ∧
    HasFiniteCoproducts (FoldCat.{u} n) ∧ HasCoequalizers (FoldCat.{u} n) := by
  sorry

end OMA.S_mo_220177
