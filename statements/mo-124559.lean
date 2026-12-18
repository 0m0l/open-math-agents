import Mathlib

namespace OMA.S_mo_124559

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

noncomputable section

def unitsFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor

instance : PreservesLimits unitsFunctor.{u} := by
  unfold unitsFunctor
  infer_instance

def unitsSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) :=
  (sheafCompose (Opens.grothendieckTopology (X : TopCat)) unitsFunctor).obj X.sheaf

def constantIntegers (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat) :=
  (constantSheaf (Opens.grothendieckTopology (X : TopCat)) AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift ℤ))

instance (X : TopCat.{u}) : HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  hasExt_of_enoughInjectives _

def picard (X : Scheme.{u}) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Abelian.Ext.{u} (constantIntegers X) (unitsSheaf X) 1)

def unitsPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat f.base).obj (unitsSheaf Y) ⟶ unitsSheaf X :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat f.base).homEquiv _ _).symm
    ⟨Functor.whiskerRight f.c unitsFunctor⟩

instance (X Y : TopCat.{u}) (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  unfold TopCat.Sheaf.pullback
  let : ReflectsLimits (forget AddCommGrpCat.{u}) := reflectsLimits_of_reflectsIsomorphisms
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

def constantPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    constantIntegers X ⟶ (TopCat.Sheaf.pullback AddCommGrpCat f.base).obj (constantIntegers Y) := by
  let adjX := constantSheafAdj (Opens.grothendieckTopology (X : TopCat))
    AddCommGrpCat.{u} (isTerminalTop (α := Opens (X : TopCat)))
  let adjY := constantSheafAdj (Opens.grothendieckTopology (Y : TopCat))
    AddCommGrpCat.{u} (isTerminalTop (α := Opens (Y : TopCat)))
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base
  refine (adjX.homEquiv _ _).symm ?_
  refine adjY.unit.app _ ≫ (adj.unit.app (constantIntegers Y)).hom.app (op ⊤) ≫ ?_
  exact ((TopCat.Sheaf.pullback AddCommGrpCat f.base).obj
    (constantIntegers Y)).obj.map (eqToHom (by simp))

def picardPullback {X Y : Scheme.{u}} (f : X ⟶ Y) : picard Y ⟶ picard X := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  exact AddCommGrpCat.ofHom
    (((Abelian.Ext.mk₀ (unitsPullback f)).postcomp (constantIntegers X) (add_zero 1)).comp
      (((Abelian.Ext.mk₀ (constantPullback f)).precomp _ (zero_add 1)).comp
        (Functor.mapExtAddHom.{u, u} F (constantIntegers Y) (unitsSheaf Y) 1)))

def baseChangeMap {S X : Scheme.{u}} (f : X ⟶ S) {T U : Over S} (g : U ⟶ T) :
    pullback f U.hom ⟶ pullback f T.hom :=
  pullback.map f U.hom f T.hom (𝟙 X) g.left (𝟙 S)
    (by simp) (by simp)

/--
Justin Campbell, Definition of relative Picard functor
https://mathoverflow.net/questions/124559

The first question asks whether the relative Picard functor can be formed by
taking the cokernel of pullback. For every morphism of schemes X → S, the
pointwise cokernels give a contravariant functor on S-schemes. Two classes on
X ×ₛ T have the same image exactly when they differ by a class pulled back
from T. Pullback along maps of S-schemes induces the functorial maps.

The opening sentence allows any morphism of schemes, and its displayed
formula specifies the projection to T. Its distinction between the functor
and its fppf sheafification specifies the presheaf convention used here.
The Picard group is written additively and modeled by Zariski H¹ of the
units of the structure sheaf, the cohomological description of
isomorphism classes of line bundles under tensor product.
Kleiman describes the quotient as the action by pullback.
https://arxiv.org/html/1402.0409

Not stated here: the second question asks for injectivity hypotheses,
including whether geometric connectedness suffices over a field.

Controls used finite cyclic groups to compare coset equality with the
existence of a preimage for the difference. The zero map from ℤ/2 to the
trivial group models the groups in the question. For ℤ/4 → ℤ/6 taking 1 to 3,
the quotient is ℤ/3 and multiplication by 2 descends to it. For these
maps and the test maps ℤ/3 → ℤ/6 taking 1 to 2, the zero map ℤ/4 → ℤ/6,
and the identity on ℤ/6, factorization was checked against cyclic
targets of orders 1 through 12.
-/
theorem main :
    ∀ {S X : Scheme.{u}} (f : X ⟶ S),
    ∃ (Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
      (π : ∀ T : Over S, picard (pullback f T.hom) ⟶ Q.obj (op T)),
      (∀ (T U : Over S) (g : U ⟶ T),
        π T ≫ Q.map g.op = picardPullback (baseChangeMap f g) ≫ π U) ∧
      (∀ T : Over S,
        ∃ w : picardPullback (pullback.snd f T.hom) ≫ π T = 0,
          Nonempty (IsColimit (CokernelCofork.ofπ (π T) w)) ∧
          ∀ L M : picard (pullback f T.hom),
            π T L = π T M ↔ ∃ N : picard T.left,
              L = M + picardPullback (pullback.snd f T.hom) N) := by
  sorry

end

end OMA.S_mo_124559
