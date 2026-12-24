import OMAStatements.S_mo_230080
import Mathlib

-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.S_mo_230080.Aux
open OMA.S_mo_230080

universe u

variable {Z Y X : Scheme.{u}} {i : Z ⟶ Y} {p : X ⟶ Y}

noncomputable def canon (U : Neighborhood (inverseImage i p)) :
    U ⟶ (baseChange (i := i) p).obj (Neighborhood.trivial i) where
  hom := (pullback.lift (U.map ≫ p) U.map (by simp) : U.obj ⟶ pullback (𝟙 Y) p)
  commBase := pullback.lift_snd _ _ _
  commCenter := by
    have hw : U.sectionMap ≫ U.map = pullback.snd i p := by
      rw [U.square.w, Category.id_comp]
    dsimp only [Neighborhood.trivial, baseChangedNeighborhood]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hw,
        ← pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hw]

noncomputable def st (U : Neighborhood (inverseImage i p)) : Stages i p :=
  Comma.mk (L := 𝟭 _) (R := baseChange (i := i) p) U (Neighborhood.trivial i) (canon U)

noncomputable def stMap {U U' : Neighborhood (inverseImage i p)} (g : U ⟶ U') :
    st (i := i) U ⟶ st U' where
  left := g
  right := 𝟙 _
  w := by
    apply Neighborhood.Hom.ext
    dsimp only [st, canon, Functor.id_map, Neighborhood.comp_hom, Neighborhood.trivial,
      baseChange, baseChangedNeighborhood, Neighborhood.id_hom]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, ← Category.assoc, g.commBase]
      exact (Category.comp_id _).symm
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd, g.commBase]

noncomputable def toSt (j : Stages i p) : j ⟶ st j.left where
  left := 𝟙 _
  right := j.right.toTrivial
  w := by
    apply Neighborhood.Hom.ext
    dsimp only [st, canon, Functor.id_map, Neighborhood.comp_hom, Neighborhood.trivial,
      baseChange, baseChangedNeighborhood, Neighborhood.id_hom, Neighborhood.toTrivial]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      erw [Category.id_comp]
      rw [pullback.condition, ← Category.assoc, j.hom.commBase]
      rfl
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      erw [Category.id_comp]
      rw [j.hom.commBase]
      rfl

section
variable {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}} (t : T ⟶ yH.pt)

theorem fs_map_fst {j k : Stages i p} (f : j ⟶ k) :
    (fiberStages (p := p) yH t).map f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left.hom :=
  pullback.lift_fst _ _ _

theorem fs_map_snd {j k : Stages i p} (f : j ⟶ k) :
    (fiberStages (p := p) yH t).map f ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable {t}

theorem snd_eq (s : Cone (fiberStages (p := p) yH t)) {j k : Stages i p} (f : j ⟶ k) :
    s.π.app j ≫ pullback.snd _ _ = s.π.app k ≫ pullback.snd _ _ := by
  rw [← s.w f, Category.assoc, fs_map_snd]

theorem fst_eq (s : Cone (fiberStages (p := p) yH t)) {j k : Stages i p} (f : j ⟶ k) :
    s.π.app k ≫ pullback.fst _ _ = s.π.app j ≫ pullback.fst _ _ ≫ f.left.hom := by
  rw [← s.w f, Category.assoc, fs_map_fst]

noncomputable def j0 : Stages i p := st (Neighborhood.trivial (inverseImage i p))

theorem snd_eq_j0 (s : Cone (fiberStages (p := p) yH t)) (j : Stages i p) :
    s.π.app j ≫ pullback.snd _ _ = s.π.app j0 ≫ pullback.snd _ _ :=
  (snd_eq s (toSt j)).trans (snd_eq s (stMap j.left.toTrivial))

noncomputable def coneOf (s : Cone (fiberStages (p := p) yH t)) :
    Cone (Neighborhood.forget (inverseImage i p)) where
  pt := s.pt
  π := { app := fun U => s.π.app (st U) ≫ pullback.fst _ _
         naturality := fun U U' g => by
           exact (Category.id_comp _).trans
             ((fst_eq s (stMap g)).trans (Category.assoc _ _ _).symm) }

theorem lift_cond (xH : Cone (Neighborhood.forget (inverseImage i p))) (hx : IsLimit xH)
    (hy : IsLimit yH) (s : Cone (fiberStages (p := p) yH t)) :
    hx.lift (coneOf s) ≫ henselMap xH hy = (s.π.app j0 ≫ pullback.snd _ _) ≫ t := by
  apply hy.hom_ext
  intro V
  rw [Category.assoc, hy.fac (henselImageCone xH) V]
  show hx.lift (coneOf s) ≫ (xH.π.app ((baseChange p).obj V) ≫ pullback.fst V.map p) = _
  rw [← Category.assoc, hx.fac]
  let k : Stages i p :=
    Comma.mk (L := 𝟭 _) (R := baseChange (i := i) p) ((baseChange p).obj V) V (𝟙 _)
  have h1 : s.π.app (st ((baseChange p).obj V)) ≫ pullback.fst _ _ =
      s.π.app k ≫ pullback.fst _ _ ≫ (toSt k).left.hom := fst_eq s (toSt k)
  have h2 : pullback.fst ((stageMap i p).app k) (t ≫ yH.π.app k.right) ≫
      (stageMap i p).app k = pullback.snd _ _ ≫ t ≫ yH.π.app k.right := pullback.condition
  have h3 := snd_eq_j0 s k
  show (s.π.app (st ((baseChange p).obj V)) ≫ pullback.fst _ _) ≫ pullback.fst V.map p = _
  have e : s.π.app k ≫ (pullback.fst ((stageMap i p).app k) (t ≫ yH.π.app k.right) ≫
      (stageMap i p).app k) = (s.π.app j0 ≫ pullback.snd _ _) ≫ t ≫ yH.π.app V := by
    rw [h2, ← Category.assoc, h3]
  erw [h1]
  refine Eq.trans ?_ e
  exact (Category.assoc _ _ _).trans (congrArg (s.π.app k ≫ ·) (Category.assoc _ _ _))

theorem isLimit_fiber (xH : Cone (Neighborhood.forget (inverseImage i p))) (hx : IsLimit xH)
    (hy : IsLimit yH) : Nonempty (IsLimit (fiberCone xH hy t)) := by
  refine ⟨{ lift := fun s => pullback.lift (hx.lift (coneOf s))
              (s.π.app j0 ≫ pullback.snd _ _) (lift_cond xH hx hy s)
            fac := ?_
            uniq := ?_ }⟩
  · intro s j
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hx.fac]
      show s.π.app (st j.left) ≫ pullback.fst _ _ = _
      rw [fst_eq s (toSt j)]
      erw [Category.comp_id]
      rfl
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact (snd_eq_j0 s j).symm
  · intro s m hm
    apply pullback.hom_ext
    · apply hx.hom_ext
      intro U
      erw [pullback.lift_fst, hx.fac]
      show m ≫ pullback.fst _ _ ≫ xH.π.app U = s.π.app (st U) ≫ pullback.fst _ _
      erw [← hm (st U), Category.assoc, pullback.lift_fst]
      rfl
    · erw [pullback.lift_snd, ← hm j0, Category.assoc, pullback.lift_snd]
      rfl

end

end OMA.S_mo_230080.Aux

theorem OMA.solution : type_of% @OMA.S_mo_230080.main := by
  intro Z Y i _ xH yH hx hy y
  exact OMA.S_mo_230080.Aux.isLimit_fiber xH hx hy
