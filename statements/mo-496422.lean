import Mathlib

/-!
# Extending line bundles for simplicial schemes

Source: https://mathoverflow.net/questions/496422 (Doug Liu, 19 June 2025)
Credit: @sobrien032

Now let \(X_{\bullet}\to\mathrm{Spec} R\) be a simplicial scheme, with all \(X_n\) smooth
proper over \(R\). Is \(\mathrm{Pic}(X_{\bullet})\to \mathrm{Pic}(X_{\bullet}\times_A\eta)\) still surjective?

`main` states the affirmative answer for all simplicial schemes smooth and
proper in each degree.

Conventions:
* The base indicated by \(A\) in the question is \(\operatorname{Spec} R\).
  The generic point is \(\operatorname{Spec}(\operatorname{Frac}(R))\) with its canonical map.
  The generic fiber is the pullback degree by degree.
* We use the question's equivalent description of Pic by isomorphism classes of simplicial
  line bundles. A line bundle is expressed by its sheaf of frames, a Zariski-locally trivial
  torsor under the units of the structure sheaf. The frames can be recovered from the bundle
  as its bases and the bundle from the frames by gluing copies of the structure sheaf using
  the changes of frame.
* A test is a scheme \(T\) with a map to a specified \(X_n\). The test morphisms include
  change of \(T\) and the arrows of the whole simplex category. On each degree the
  presheaf of frames is a Zariski sheaf on schemes over \(X_n\). Equivariant equivalences
  along the maps between degrees with \(T\) fixed assert that the bundle on one degree
  is the pullback of the bundle on the other. The functor laws impose the identity and
  composition coherences. This big Zariski version of the sheaf of frames evaluates
  on \(T\) as the frames of the pullback to \(T\).
* Surjectivity on isomorphism classes says that every bundle on the generic fiber
  is isomorphic to the restriction of an integral bundle. The isomorphism is natural
  on the tests and equivariant for the unit action. The group operation and the
  single-scheme extension theorem recalled as motivation are unnecessary for this claim.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace OMA.S_mo_496422

universe u

/-- A test is a scheme over one degree, with commuting squares as morphisms. -/
abbrev Test (X : SimplicialObject Scheme.{u}) := Comma (𝟭 Scheme.{u}) X

namespace Test

variable {X : SimplicialObject Scheme.{u}}

/-- Regard tests over a specified degree as tests over the simplicial scheme. -/
def atDegree (X : SimplicialObject Scheme.{u}) (n : SimplexCategoryᵒᵖ) :
    Over (X.obj n) ⥤ Test X where
  obj a := ⟨a.left, n, a.hom⟩
  map f := ⟨f.left, 𝟙 _, by simp⟩
  map_comp := by
    intros
    apply Comma.hom_ext
    · rfl
    · simp

/-- A simplicial arrow changes the target of a test while keeping its source fixed. -/
def changeDegree (a : Test X) {n : SimplexCategoryᵒᵖ} (α : a.right ⟶ n) :
    a ⟶ (⟨a.left, n, a.hom ≫ X.map α⟩ : Test X) :=
  ⟨𝟙 _, α, Category.id_comp _⟩

end Test

/-- Pullback on the units of the global section ring. -/
abbrev pullUnits {T U : Scheme.{u}} (f : T ⟶ U) :
    Γ(U, ⊤)ˣ →* Γ(T, ⊤)ˣ :=
  Units.map f.appTop.hom

/-- The Zariski sheaf of frames of a simplicial line bundle. -/
structure Frames (X : SimplicialObject Scheme.{u}) where
  presheaf : (Test X)ᵒᵖ ⥤ Type u
  act (a : Test X) : Γ(a.left, ⊤)ˣ → presheaf.obj (op a) → presheaf.obj (op a)
  act_one (a) (x) : act a 1 x = x
  act_mul (a) (s t) (x) : act a (s * t) x = act a s (act a t x)
  simply_transitive (a) (x y : presheaf.obj (op a)) : ∃! s, act a s x = y
  equivariant {a b : Test X} (f : a ⟶ b) (s) (x) :
    presheaf.map f.op (act b s x) = act a (pullUnits f.left s) (presheaf.map f.op x)
  sheaf (n : SimplexCategoryᵒᵖ) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (X.obj n))
      ((Test.atDegree X n).op ⋙ presheaf)
  locally_nonempty (a : Test X) (x : a.left) :
    ∃ U : a.left.Opens, x ∈ U ∧
      Nonempty (presheaf.obj (op (⟨U.toScheme, a.right, U.ι ≫ a.hom⟩ : Test X)))
  cartesian (a : Test X) {n : SimplexCategoryᵒᵖ} (α : a.right ⟶ n) :
    Function.Bijective (presheaf.map (Test.changeDegree a α).op)

/-- An isomorphism from the restriction of a bundle to a bundle on the new base. -/
def RestrictsTo {X Y : SimplicialObject Scheme.{u}} (p : Y ⟶ X) (L : Frames X)
    (M : Frames Y) : Prop :=
  ∃ e : (Comma.mapRight (𝟭 Scheme.{u}) p).op ⋙ L.presheaf ≅ M.presheaf,
    ∀ (a : Test Y) (s : Γ(a.left, ⊤)ˣ) (x),
      e.hom.app (op a) (L.act ((Comma.mapRight (𝟭 Scheme.{u}) p).obj a) s x) =
        M.act a s (e.hom.app (op a) x)

/-- The canonical map from the spectrum of the fraction field. -/
noncomputable def genericPoint (R : Type u) [CommRing R] [IsDomain R] :
    Spec (.of (FractionRing R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

/-- Degreewise base change of a simplicial scheme over a fixed base. -/
noncomputable def genericFiber {R : Type u} [CommRing R] [IsDomain R]
    (X : SimplicialObject (Over (Spec (.of R)))) : SimplicialObject Scheme.{u} :=
  X ⋙ Over.pullback (genericPoint R) ⋙ Over.forget _

/-- The projection of the degreewise base change to the original simplicial scheme. -/
noncomputable def genericProjection {R : Type u} [CommRing R] [IsDomain R]
    (X : SimplicialObject (Over (Spec (.of R)))) :
    genericFiber X ⟶ X ⋙ Over.forget _ where
  app n := pullback.fst _ (genericPoint R)
  naturality := by
    intro n m f
    exact pullback.lift_fst _ _ _

/-- Every simplicial line bundle on the generic fiber extends up to isomorphism. -/
theorem main : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (X : SimplicialObject (Over (Spec (.of R)))),
    (∀ n, Smooth (X.obj n).hom) → (∀ n, IsProper (X.obj n).hom) →
    ∀ M : Frames (genericFiber X), ∃ L : Frames (X ⋙ Over.forget _),
      RestrictsTo (genericProjection X) L M := by
  sorry

end OMA.S_mo_496422
