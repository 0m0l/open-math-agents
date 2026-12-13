import OMAStatements.S_mo_388698
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_388698.Pf

open OMA.S_mo_388698

theorem isPB {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) (g : G) :
    IsPullback (component π g) π (pullback.snd π (structureMap S G))
      (Sigma.ι (fun _ : G => S) g) := by
  have e1 : component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X := by
    rw [component, pullback.lift_fst]
  have e2 : Sigma.ι (fun _ : G => S) g ≫ structureMap S G = 𝟙 S := by
    simp [structureMap]
  have s : IsPullback (component π g ≫ pullback.fst π (structureMap S G)) π π
      (Sigma.ι (fun _ : G => S) g ≫ structureMap S G) := by
    rw [e1, e2]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  refine IsPullback.of_right s ?_ (IsPullback.of_hasPullback π (structureMap S G))
  rw [component, pullback.lift_snd]

noncomputable def colim {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G] :
    IsColimit (Cofan.mk (pullback π (structureMap S G)) (fun g : G => component π g)) := by
  have hvk := FinitaryExtensive.isVanKampen_finiteCoproducts
    (colimit.isColimit (Discrete.functor fun _ : G => S))
  have := hvk.isUniversal (Cofan.mk (pullback π (structureMap S G)) (fun g : G => component π g))
    (Discrete.natTrans fun _ => π) (pullback.snd π (structureMap S G)) ?_
    (NatTrans.Equifibered.of_discrete _) ?_
  · exact this.some
  · ext ⟨g⟩
    dsimp
    rw [component, pullback.lift_snd]
  · rintro ⟨g⟩
    exact isPB π G g

theorem comp_fst {S X : Scheme.{u}} (π : X ⟶ S) {G : Type u} (g : G) :
    component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X := by
  rw [component, pullback.lift_fst]

theorem fac' {S X Y : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G] (f : G → (X ⟶ Y))
    (g : G) : component π g ≫ Cofan.IsColimit.desc (colim π G) f = f g :=
  Cofan.IsColimit.fac (colim π G) f g

theorem ext' {S X Y : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Finite G]
    (a b : pullback π (structureMap S G) ⟶ Y) (h : ∀ g, component π g ≫ a = component π g ≫ b) :
    a = b :=
  Cofan.IsColimit.hom_ext (colim π G) _ _ h

/-- the action morphism from a homomorphism -/
noncomputable def toAct {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G] [Finite G]
    (ρ : G →* Aut (Over.mk π)) : SchemeAction π G :=
  ⟨Cofan.IsColimit.desc (colim π G) (fun g => (ρ g).hom.left), by
    refine ⟨?_, ?_, ?_⟩
    · refine ext' π G _ _ (fun g => ?_)
      rw [← Category.assoc, fac', ← Category.assoc, comp_fst, Category.id_comp]
      exact Over.w (ρ g).hom
    · rw [fac', map_one]; rfl
    · intro g h
      rw [fac', fac', fac', map_mul, Aut.Aut_mul_def]
      rfl⟩

theorem toAct_comp {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u) [Group G] [Finite G]
    (ρ : G →* Aut (Over.mk π)) (g : G) :
    component π g ≫ (toAct π G ρ).val = (ρ g).hom.left :=
  fac' π G _ g

theorem act_mul {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G] (a : SchemeAction π G)
    (g h : G) : component π (g * h) ≫ a.val = (component π h ≫ a.val) ≫ (component π g ≫ a.val) :=
  a.2.2.2 g h

theorem act_one {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G] (a : SchemeAction π G) :
    component π (1 : G) ≫ a.val = 𝟙 X :=
  a.2.2.1

noncomputable def isoOf {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G]
    (a : SchemeAction π G) (g : G) : X ≅ X where
  hom := component π g ≫ a.val
  inv := component π g⁻¹ ≫ a.val
  hom_inv_id := by rw [← act_mul, inv_mul_cancel, act_one]
  inv_hom_id := by rw [← act_mul, mul_inv_cancel, act_one]

noncomputable def autOf {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G]
    (a : SchemeAction π G) (g : G) : Aut (Over.mk π) :=
  Over.isoMk (isoOf a g) (by
    show (component π g ≫ a.val) ≫ π = π
    rw [Category.assoc, a.2.1, ← Category.assoc, comp_fst, Category.id_comp])

theorem autOf_left {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G]
    (a : SchemeAction π G) (g : G) : (autOf a g).hom.left = component π g ≫ a.val := rfl

noncomputable def ofAct {S X : Scheme.{u}} {π : X ⟶ S} {G : Type u} [Group G]
    (a : SchemeAction π G) : G →* Aut (Over.mk π) where
  toFun g := autOf a g
  map_one' := by
    apply Iso.ext
    apply Over.OverMorphism.ext
    rw [autOf_left, act_one]; rfl
  map_mul' g h := by
    apply Iso.ext
    apply Over.OverMorphism.ext
    rw [autOf_left, act_mul, Aut.Aut_mul_def]
    rfl

end OMA.S_mo_388698.Pf

open OMA.S_mo_388698 OMA.S_mo_388698.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  refine ⟨{ toFun := toAct π G, invFun := ofAct, left_inv := ?_, right_inv := ?_ },
    fun ρ g => toAct_comp π G ρ g⟩
  · intro ρ
    apply MonoidHom.ext
    intro g
    apply Iso.ext
    apply Over.OverMorphism.ext
    show component π g ≫ (toAct π G ρ).val = (ρ g).hom.left
    exact toAct_comp π G ρ g
  · intro a
    apply Subtype.ext
    refine ext' π G _ _ (fun g => ?_)
    rw [toAct_comp]
    rfl
