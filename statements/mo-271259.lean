import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.S_mo_271259

universe u

/-- A flat affine group scheme over a base scheme `S`. -/
structure FlatAffineGroupScheme (S : Scheme.{u}) where
  carrier : Scheme.{u}
  struct : carrier ⟶ S
  isAffine : IsAffineHom struct
  isFlat : Flat struct
  mul : pullback struct struct ⟶ carrier
  mul_struct : mul ≫ struct = pullback.fst struct struct ≫ struct
  one : S ⟶ carrier
  one_struct : one ≫ struct = 𝟙 S
  inv : carrier ⟶ carrier
  inv_struct : inv ≫ struct = struct
  one_mul :
    pullback.lift (struct ≫ one) (𝟙 carrier)
      (by rw [Category.assoc, one_struct, Category.comp_id, Category.id_comp]) ≫ mul = 𝟙 carrier
  mul_one :
    pullback.lift (𝟙 carrier) (struct ≫ one)
      (by rw [Category.assoc, one_struct, Category.comp_id, Category.id_comp]) ≫ mul = 𝟙 carrier
  inv_mul :
    pullback.lift inv (𝟙 carrier) (by rw [inv_struct, Category.id_comp]) ≫ mul = struct ≫ one
  mul_inv :
    pullback.lift (𝟙 carrier) inv (by rw [inv_struct, Category.id_comp]) ≫ mul = struct ≫ one
  mul_assoc :
    pullback.map (pullback.fst struct struct ≫ struct) struct struct struct mul (𝟙 carrier) (𝟙 S)
      (by rw [Category.comp_id, mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫ mul =
    pullback.lift
      (pullback.fst (pullback.fst struct struct ≫ struct) struct ≫ pullback.fst struct struct)
      (pullback.lift
        (pullback.fst (pullback.fst struct struct ≫ struct) struct ≫ pullback.snd struct struct)
        (pullback.snd (pullback.fst struct struct ≫ struct) struct)
        (by
          exact (Category.assoc _ _ _).trans
            ((congrArg (pullback.fst (pullback.fst struct struct ≫ struct) struct ≫ ·)
              (pullback.condition (f := struct) (g := struct)).symm).trans pullback.condition)) ≫
        mul)
      (by
        symm
        rw [Category.assoc, mul_struct, pullback.lift_fst_assoc]
        exact (Category.assoc _ _ _).trans
          ((congrArg (pullback.fst (pullback.fst struct struct ≫ struct) struct ≫ ·)
            (pullback.condition (f := struct) (g := struct)).symm).trans
            (Category.assoc _ _ _).symm)) ≫ mul

/-- A left action of a flat affine group scheme `G` over `S` on an `S`-scheme `X`. -/
structure SchemeAction {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X : Scheme.{u}} (sX : X ⟶ S) where
  act : pullback G.struct sX ⟶ X
  act_struct : act ≫ sX = pullback.snd G.struct sX ≫ sX
  one_act :
    pullback.lift (sX ≫ G.one) (𝟙 X)
      (by rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) ≫ act = 𝟙 X
  mul_act :
    pullback.map (pullback.fst G.struct G.struct ≫ G.struct) sX G.struct sX G.mul (𝟙 X) (𝟙 S)
      (by rw [Category.comp_id, G.mul_struct]) (by rw [Category.comp_id, Category.id_comp]) ≫ act =
    pullback.lift
      (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫ pullback.fst G.struct G.struct)
      (pullback.lift
        (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫
          pullback.snd G.struct G.struct)
        (pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) sX)
        (by
          exact (Category.assoc _ _ _).trans
            ((congrArg (pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) sX ≫ ·)
              (pullback.condition (f := G.struct) (g := G.struct)).symm).trans
              pullback.condition)) ≫ act)
      (by
        symm
        rw [Category.assoc, act_struct, pullback.lift_snd_assoc]
        exact (pullback.condition (f := pullback.fst G.struct G.struct ≫ G.struct)
          (g := sX)).symm.trans (Category.assoc _ _ _).symm) ≫ act

/-- A `G`-equivariant morphism of `S`-schemes. -/
structure EquivariantHom {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    (actX : SchemeAction G sX) (actY : SchemeAction G sY) where
  hom : X ⟶ Y
  hom_struct : hom ≫ sY = sX
  equivariant :
    pullback.map G.struct sX G.struct sY (𝟙 G.carrier) hom (𝟙 S)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hom_struct]) ≫
      actY.act = actX.act ≫ hom

/-- An fpqc `G`-torsor over an `S`-scheme `T`. -/
structure GTorsor {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {T : Scheme.{u}} (sT : T ⟶ S) where
  carrier : Scheme.{u}
  pi : carrier ⟶ T
  act : SchemeAction G (pi ≫ sT)
  pi_invariant : act.act ≫ pi = pullback.snd G.struct (pi ≫ sT) ≫ pi
  isSurjective : Surjective pi
  isFlat : Flat pi
  isAffine : IsAffineHom pi
  actionShear_isIso :
    IsIso (pullback.lift act.act (pullback.snd G.struct (pi ≫ sT)) pi_invariant)

/-- An object of the quotient stack `[Y/G]` over an `S`-scheme `T`. -/
structure QuotientStackObj {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {Y : Scheme.{u}} {sY : Y ⟶ S} (actY : SchemeAction G sY)
    {T : Scheme.{u}} (sT : T ⟶ S) where
  torsor : GTorsor G sT
  map : EquivariantHom G torsor.act actY

/-- A lift of a morphism `w : W ⟶ T` to the 2-fiber product `[X/G] ×_{[Y/G], ξ} T`. -/
structure QuotientFiberLift {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    {actX : SchemeAction G sX} {actY : SchemeAction G sY}
    (f : EquivariantHom G actX actY)
    {T : Scheme.{u}} {sT : T ⟶ S} (ξ : QuotientStackObj G actY sT)
    {W : Scheme.{u}} (w : W ⟶ T) where
  lift : pullback w ξ.torsor.pi ⟶ X
  lift_struct : lift ≫ sX = pullback.snd w ξ.torsor.pi ≫ ξ.torsor.pi ≫ sT
  lift_equivariant :
    pullback.map G.struct (pullback.snd w ξ.torsor.pi ≫ ξ.torsor.pi ≫ sT) G.struct sX
      (𝟙 G.carrier) lift (𝟙 S)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, lift_struct]) ≫
      actX.act =
    pullback.lift
      (pullback.snd G.struct (pullback.snd w ξ.torsor.pi ≫ ξ.torsor.pi ≫ sT) ≫
        pullback.fst w ξ.torsor.pi)
      (pullback.map G.struct (pullback.snd w ξ.torsor.pi ≫ ξ.torsor.pi ≫ sT)
        G.struct (ξ.torsor.pi ≫ sT) (𝟙 G.carrier) (pullback.snd w ξ.torsor.pi) (𝟙 S)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]) ≫
        ξ.torsor.act.act)
      (by
        symm
        rw [Category.assoc, ξ.torsor.pi_invariant, pullback.map, pullback.lift_snd_assoc]
        exact (Category.assoc _ _ _).trans
          ((congrArg (pullback.snd G.struct (pullback.snd w ξ.torsor.pi ≫ ξ.torsor.pi ≫ sT) ≫ ·)
            (pullback.condition (f := w) (g := ξ.torsor.pi)).symm).trans
            (Category.assoc _ _ _).symm)) ≫ lift
  lift_comp : lift ≫ f.hom = pullback.snd w ξ.torsor.pi ≫ ξ.map.hom

/-- The induced morphism of quotient stacks `[X/G] ⟶ [Y/G]` is representable by schemes
and has property `P` (such as being an open immersion or a closed immersion). -/
def QuotientMapHasProperty {S : Scheme.{u}} (G : FlatAffineGroupScheme S)
    {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
    {actX : SchemeAction G sX} {actY : SchemeAction G sY}
    (f : EquivariantHom G actX actY) (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ (T : Scheme.{u}) (sT : T ⟶ S) (ξ : QuotientStackObj G actY sT),
    ∃ (T' : Scheme.{u}) (ι : T' ⟶ T) (liftUniv : QuotientFiberLift G f ξ ι),
      P ι ∧
      ∀ (W : Scheme.{u}) (w : W ⟶ T) (lift : QuotientFiberLift G f ξ w),
        ∃! (u : W ⟶ T'), ∃ (hu : u ≫ ι = w),
          pullback.lift (pullback.fst w ξ.torsor.pi ≫ u) (pullback.snd w ξ.torsor.pi)
            (by rw [Category.assoc, hu, pullback.condition]) ≫ liftUniv.lift = lift.lift

theorem main :
    ∀ (S : Scheme.{u}) (G : FlatAffineGroupScheme S)
      {X Y : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S}
      (actX : SchemeAction G sX) (actY : SchemeAction G sY)
      (f : EquivariantHom G actX actY),
      (QuotientMapHasProperty G f @IsOpenImmersion ↔ IsOpenImmersion f.hom) ∧
      (QuotientMapHasProperty G f @IsClosedImmersion ↔ IsClosedImmersion f.hom) := by
  sorry

end OMA.S_mo_271259
