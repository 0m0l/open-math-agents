import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Does internal Hom send higher pushouts to pullbacks?

Source: https://mathoverflow.net/questions/372253 (curious math guy)
Credit: @samuelkahessay

We state the author's reformulation, applied one cover at a time.
As noted by Qiaochu Yuan and Tim Campion in the comments, this concerns
colimits and limits, including those of the full Čech diagram.

We work in a simplicial presentation with Kan mapping spaces, as for
∞-groupoids. The compatibility of internal Hom with the enrichment is
the natural currying isomorphism Map(X,[T,A]) ≅ Map(T,[X,A]).
Here X ranges over the diagram and A is the fixed target.

In the site J, c is a cover diagram augmented by the object covered.
There is no need to choose a topology since the implication applies to
each such c separately. F is the covariant functor on J. The conclusion
tests descent of the contravariant functor X ↦ [F(X),A] on that same c.
-/

namespace OMA.S_mo_372253

open CategoryTheory SimplicialCategory Opposite MonoidalCategory CartesianMonoidalCategory
  Limits Simplicial

noncomputable section

universe u v w w₁

variable {I : Type v} [SmallCategory I]

/-- The Bousfield–Kan weight i ↦ N(I/i), tensored with a test space K. -/
abbrev weight (I : Type v) [SmallCategory I] (K : SSet.{v}) : I ⥤ SSet.{v} :=
  Over.mapFunctor I ⋙ nerveFunctor ⋙ tensorRight K

def Homotopic {P F : I ⥤ SSet.{v}} (f g : P ⟶ F) : Prop :=
  ∃ H : (P ⋙ tensorRight Δ[1]) ⟶ F, ∀ i,
    SSet.ι₀ ≫ H.app i = f.app i ∧ SSet.ι₁ ≫ H.app i = g.app i

def comparison {F : I ⥤ SSet.{v}} (c : Cone F) {K : SSet.{v}} (u : K ⟶ c.pt) :
    weight I K ⟶ F where
  app i := snd _ K ≫ u ≫ c.π.app i
  naturality i j f := by
    change (nerveFunctor.map ((Over.mapFunctor I).map f) ▷ K) ≫ _ = _
    rw [whiskerRight_snd_assoc, Category.assoc, Category.assoc, c.w]

/-- The canonical map to the homotopy limit induces a bijection on
homotopy classes of maps out of every K. The diagrams used below are
objectwise Kan, so a single simplicial homotopy suffices. -/
def SpaceLimit {F : I ⥤ SSet.{v}} (c : Cone F) : Prop :=
  ∀ K : SSet.{v}, (∀ t : weight I K ⟶ F, ∃ u : K ⟶ c.pt, Homotopic (comparison c u) t) ∧
    ∀ u v : K ⟶ c.pt, Homotopic (comparison c u) (comparison c v) →
      ∃ h : K ⊗ Δ[1] ⟶ c.pt, SSet.ι₀ ≫ h = u ∧ SSet.ι₁ ≫ h = v

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

def IsHomotopyColimit {F : I ⥤ C} (c : Cocone F) : Prop :=
  ∀ Y : C, SpaceLimit (((sHomFunctor C).flip.obj Y).mapCone c.op)

def IsHomotopyLimit {G : I ⥤ C} (c : Cone G) : Prop :=
  ∀ T : C, SpaceLimit (((sHomFunctor C).obj (op T)).mapCone c)

def dual [CartesianMonoidalCategory C] [MonoidalClosed C] (A : C) : Cᵒᵖ ⥤ C := MonoidalClosed.internalHom.flip.obj A

theorem main :
    ∀ {I : Type v} [SmallCategory I] {C : Type u} [Category.{v} C] [SimplicialCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    (kan : ∀ X Y : C, SSet.KanComplex (sHom X Y))
    (A : C) (curry : ∀ T : C,
      Nonempty ((sHomFunctor C).flip.obj ((dual A).obj (op T)) ≅
        dual A ⋙ (sHomFunctor C).obj (op T)))
    {J : Type w} [Category.{w₁} J] (F : J ⥤ C) (U : I ⥤ J) (c : Cocone U)
    (hc : IsHomotopyColimit (F.mapCocone c)),
    IsHomotopyLimit ((F.op ⋙ dual A).mapCone c.op) := by
  sorry

end

end OMA.S_mo_372253
