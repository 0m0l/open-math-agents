import Mathlib

/-!
# Finite analytic étale covers and topological covers

Source: https://mathoverflow.net/questions/224771

For a complex analytic space X, the underlying-space functor from finite surjective
analytic étale covers of X to surjective finite-sheeted covering spaces of |X| is an
equivalence. In particular this applies to analytifications of locally finite-type
complex schemes, including singular and nonreduced schemes.

We use the conventions in the source discussion: an analytic étale map is a local
analytic isomorphism, and a finite analytic map is proper and separated with finite
fibers (SGA 1, Exposé XII, §3, Proposition 2). We express local isomorphism by a
local homeomorphism whose maps on structure sheaf stalks are isomorphisms. This
criterion is equivalent to being locally an open immersion of locally ringed spaces.
The source of such a map over X is locally isomorphic to open subspaces of X, so
its complex analytic structure is encoded by its locally ringed space and its map
to X. Its complex scalars are obtained by pulling back those of X. Thus every
morphism of locally ringed spaces over X preserves those scalars.

The three clauses say that forgetting the sheaves sends objects to objects, every
topological cover lifts, and every continuous map over the base lifts uniquely.
We allow the degree to vary across the base and impose no Hausdorff, connectedness,
smoothness or reducedness condition on X.
-/

namespace OMA.S_mo_224771

open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace

noncomputable abbrev complexAffine (n : ℕ) : TopCat := TopCat.of (Fin n → ℂ)

def holomorphicSections {n : ℕ} (U : Opens (complexAffine n)) : Subring (U → ℂ) where
  carrier := { f | ∃ g : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ g (U : Set (Fin n → ℂ)) ∧
    ∀ x : U, g x = f x }
  zero_mem' := ⟨fun _ ↦ 0, analyticOnNhd_const, fun _ ↦ rfl⟩
  one_mem' := ⟨fun _ ↦ 1, analyticOnNhd_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨F, hF, hF_eq⟩ ⟨G, hG, hG_eq⟩
    exact ⟨F + G, hF.add hG, fun x ↦ congrArg₂ (· + ·) (hF_eq x) (hG_eq x)⟩
  mul_mem' := by
    rintro f g ⟨F, hF, hF_eq⟩ ⟨G, hG, hG_eq⟩
    exact ⟨F * G, hF.mul hG, fun x ↦ congrArg₂ (· * ·) (hF_eq x) (hG_eq x)⟩
  neg_mem' := by
    rintro f ⟨F, hF, hF_eq⟩
    exact ⟨-F, hF.neg, fun x ↦ congrArg Neg.neg (hF_eq x)⟩

def holomorphicRestrict {n : ℕ} {U V : Opens (complexAffine n)} (h : U ≤ V) :
    holomorphicSections V →+* holomorphicSections U where
  toFun f := ⟨fun x ↦ f.val ⟨x, h x.property⟩, by
    obtain ⟨F, hF, hF_eq⟩ := f.property
    exact ⟨F, hF.mono h, fun x ↦ hF_eq ⟨x, h x.property⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def holomorphicSpace (n : ℕ) : PresheafedSpace CommRingCat.{0} where
  carrier := complexAffine n
  presheaf :=
    { obj := fun U ↦ CommRingCat.of (holomorphicSections U.unop)
      map := fun f ↦ CommRingCat.ofHom (holomorphicRestrict (leOfHom f.unop))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }

noncomputable def holomorphicConstants (n : ℕ) :
    CommRingCat.of ℂ ⟶ PresheafedSpace.Γ.obj (op (holomorphicSpace n)) :=
  CommRingCat.ofHom
    { toFun := fun c ↦ ⟨fun _ ↦ c, ⟨fun _ ↦ c, analyticOnNhd_const, fun _ ↦ rfl⟩⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

abbrev Scalars (X : LocallyRingedSpace.{0}) :=
  CommRingCat.of ℂ ⟶ LocallyRingedSpace.Γ.obj (op X)

def IsComplexAnalytic (X : LocallyRingedSpace.{0}) (a : Scalars X) : Prop :=
  ∀ x : X, ∃ (V : Opens X.toTopCat) (_hx : x ∈ V) (n r : ℕ)
      (U : Opens (complexAffine n)) (g : Fin r → holomorphicSections U)
      (j : (X.restrict (Opens.isOpenEmbedding V)).toPresheafedSpace ⟶ holomorphicSpace n),
    IsEmbedding j.base ∧
    (∀ z : complexAffine n, z ∈ Set.range j.base ↔ ∃ hz : z ∈ U, ∀ k, (g k).val ⟨z, hz⟩ = 0) ∧
    (∀ y : (X.restrict (Opens.isOpenEmbedding V)).toPresheafedSpace,
      ∃ hy : j.base y ∈ U, Function.Surjective (j.stalkMap y) ∧
        RingHom.ker (j.stalkMap y).hom =
          Ideal.span (Set.range fun k ↦
            (holomorphicSpace n).presheaf.germ U (j.base y) hy (g k))) ∧
    holomorphicConstants n ≫ PresheafedSpace.Γ.map j.op =
      a ≫ LocallyRingedSpace.Γ.map (X.ofRestrict (Opens.isOpenEmbedding V)).op

/-- A finite analytic étale cover, with the convention that covers are surjective. -/
def FiniteAnalyticCover {Y X : LocallyRingedSpace.{0}} (p : Y ⟶ X) : Prop :=
  Function.Surjective p.base ∧
  IsProperMap p.base ∧ IsSeparatedMap p.base ∧
  (∀ x : X, (p.base ⁻¹' {x}).Finite) ∧
  IsLocalHomeomorph p.base ∧ ∀ y : Y, IsIso (p.stalkMap y)

/-- A topological covering map with finite, nonempty fibers. -/
def FiniteTopologicalCover {Y X : TopCat.{0}} (p : Y ⟶ X) : Prop :=
  Function.Surjective p ∧ IsCoveringMap p ∧ ∀ x : X, (p ⁻¹' {x}).Finite

theorem main :
    ∀ (X : LocallyRingedSpace.{0}) (a : Scalars X), IsComplexAnalytic X a →
    (∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ X), FiniteAnalyticCover p →
      FiniteTopologicalCover p.base) ∧
    (∀ (T : TopCat.{0}) (f : T ⟶ X.toTopCat), FiniteTopologicalCover f →
      ∃ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ X) (e : Y.toTopCat ≅ T),
        FiniteAnalyticCover p ∧ e.hom ≫ f = p.base) ∧
    (∀ (Y Z : LocallyRingedSpace.{0}) (p : Y ⟶ X) (q : Z ⟶ X),
      FiniteAnalyticCover p → FiniteAnalyticCover q →
      ∀ h : Y.toTopCat ⟶ Z.toTopCat, h ≫ q.base = p.base →
        ∃! g : Y ⟶ Z, g.base = h ∧ g ≫ q = p) := by
  sorry

end OMA.S_mo_224771
