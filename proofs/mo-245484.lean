import OMAStatements.S_mo_245484
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245484
open OMA.S_mo_245484

theorem pshvHom_ext {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} {x y : Pshv2Hom F G}
    (h : ∀ U, x.app U = y.app U) : x = y := by
  cases x; cases y; cases funext h; rfl


def invHom {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} (φ : Pshv2Hom F G)
    (ψ : ∀ U, A.Hom (G.obj U) (F.obj U))
    (h1 : ∀ U, A.comp1 (ψ U) (φ.app U) = A.id1 (F.obj U))
    (h2 : ∀ U, A.comp1 (φ.app U) (ψ U) = A.id1 (G.obj U)) : Pshv2Hom G F where
  app := ψ
  nat := fun {U V} f => by
    have e1 : A.comp1 (F.map f) (ψ U) =
        A.comp1 (A.comp1 (ψ V) (φ.app V)) (A.comp1 (F.map f) (ψ U)) := by
      rw [h1, A.id1_comp1]
    rw [e1, A.assoc1, ← A.assoc1 (φ.app V), ← φ.nat f, A.assoc1, h2, A.comp1_id1]

theorem pcell_ext {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} {η θ : Pshv2Hom F G}
    {a b : Pshv2Cell η θ} (h : ∀ U, a.app U = b.app U) : a = b := by
  cases a; cases b; cases funext h; rfl

theorem pcell_hext {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} {η1 θ1 η2 θ2 : Pshv2Hom F G}
    (e1 : η1 = η2) (e2 : θ1 = θ2) {a : Pshv2Cell η1 θ1} {b : Pshv2Cell η2 θ2}
    (h : ∀ U, HEq (a.app U) (b.app U)) : HEq a b := by
  subst e1; subst e2; exact heq_of_eq (pcell_ext fun U => eq_of_heq (h U))

section tk
variable {K : TwoCat}

def castC {A B : K.Obj} {f f' g g' : K.Hom A B} (h1 : f = f') (h2 : g = g')
    (x : K.TwoCell f g) : K.TwoCell f' g' := h1 ▸ h2 ▸ x

theorem castC_heq {A B : K.Obj} {f f' g g' : K.Hom A B} (h1 : f = f') (h2 : g = g')
    (x : K.TwoCell f g) : HEq (castC h1 h2 x) x := by
  subst h1; subst h2; rfl

theorem hwL {A B C : K.Obj} {g g' : K.Hom B C} (hg : g = g') {f1 f2 f1' f2' : K.Hom A B}
    (h1 : f1 = f1') (h2 : f2 = f2') {x : K.TwoCell f1 f2} {y : K.TwoCell f1' f2'}
    (hxy : HEq x y) : HEq (K.whiskerL g x) (K.whiskerL g' y) := by
  subst hg; subst h1; subst h2; obtain rfl := eq_of_heq hxy; rfl

theorem hwR {A B C : K.Obj} {g1 g2 g1' g2' : K.Hom B C} (h1 : g1 = g1') (h2 : g2 = g2')
    {x : K.TwoCell g1 g2} {y : K.TwoCell g1' g2'} (hxy : HEq x y) {f f' : K.Hom A B}
    (hf : f = f') : HEq (K.whiskerR x f) (K.whiskerR y f') := by
  subst hf; subst h1; subst h2; obtain rfl := eq_of_heq hxy; rfl

theorem hvc {A B : K.Obj} {f g h f' g' h' : K.Hom A B} (hf : f = f') (hg : g = g') (hh : h = h')
    {β : K.TwoCell g h} {β' : K.TwoCell g' h'} {α : K.TwoCell f g} {α' : K.TwoCell f' g'}
    (hb : HEq β β') (ha : HEq α α') : HEq (K.vcomp β α) (K.vcomp β' α') := by
  subst hf; subst hg; subst hh; obtain rfl := eq_of_heq hb; obtain rfl := eq_of_heq ha; rfl

theorem hid2 {A B : K.Obj} {f f' : K.Hom A B} (h : f = f') : HEq (K.id2 f) (K.id2 f') := by
  subst h; rfl

theorem wL_inj {A B C : K.Obj} {g : K.Hom B C} {gi : K.Hom C B} (h : K.comp1 gi g = K.id1 B)
    {f1 f2 : K.Hom A B} {x y : K.TwoCell f1 f2} (hxy : K.whiskerL g x = K.whiskerL g y) :
    x = y := by
  have e1 : HEq x (K.whiskerL gi (K.whiskerL g x)) :=
    (K.whiskerL_id1 x).symm.trans ((hwL h.symm rfl rfl HEq.rfl).trans
      (K.whiskerL_comp1 gi g x))
  have e2 : HEq y (K.whiskerL gi (K.whiskerL g y)) :=
    (K.whiskerL_id1 y).symm.trans ((hwL h.symm rfl rfl HEq.rfl).trans
      (K.whiskerL_comp1 gi g y))
  rw [hxy] at e1
  exact eq_of_heq (e1.trans e2.symm)


section prod
variable (P : HasBinaryProducts2 K)

theorem fst_pair1_assoc {X Y A B : K.Obj} (f : K.Hom X A) (g : K.Hom X B) (h : K.Hom Y X) :
    K.comp1 (P.fst A B) (K.comp1 (P.pair1 f g) h) = K.comp1 f h := by
  rw [← K.assoc1, P.fst_pair1]

theorem snd_pair1_assoc {X Y A B : K.Obj} (f : K.Hom X A) (g : K.Hom X B) (h : K.Hom Y X) :
    K.comp1 (P.snd A B) (K.comp1 (P.pair1 f g) h) = K.comp1 g h := by
  rw [← K.assoc1, P.snd_pair1]

theorem pair1_comp {X Y A B : K.Obj} (f : K.Hom X A) (g : K.Hom X B) (h : K.Hom Y X) :
    K.comp1 (P.pair1 f g) h = P.pair1 (K.comp1 f h) (K.comp1 g h) :=
  P.pair1_uniq _ _ (by rw [fst_pair1_assoc, P.fst_pair1]) (by rw [snd_pair1_assoc, P.snd_pair1])

theorem pair1_fst_snd {A B : K.Obj} : P.pair1 (P.fst A B) (P.snd A B) = K.id1 _ :=
  P.pair1_uniq _ _ (by rw [P.fst_pair1, K.comp1_id1]) (by rw [P.snd_pair1, K.comp1_id1])

theorem prod_eq {X A B : K.Obj} {h1 h2 : K.Hom X (P.prod A B)}
    (e1 : K.comp1 (P.fst A B) h1 = K.comp1 (P.fst A B) h2)
    (e2 : K.comp1 (P.snd A B) h1 = K.comp1 (P.snd A B) h2) : h1 = h2 :=
  P.pair1_uniq _ _ e1 e2

def pr2 {X A B : K.Obj} {f1 f2 : K.Hom X A} {g1 g2 : K.Hom X B} (α : K.TwoCell f1 f2)
    (β : K.TwoCell g1 g2) : K.TwoCell (P.pair1 f1 g1) (P.pair1 f2 g2) :=
  P.pair2 (castC (P.fst_pair1 f1 g1).symm (P.fst_pair1 f2 g2).symm α)
    (castC (P.snd_pair1 f1 g1).symm (P.snd_pair1 f2 g2).symm β)

theorem pr2_fst {X A B : K.Obj} {f1 f2 : K.Hom X A} {g1 g2 : K.Hom X B} (α : K.TwoCell f1 f2)
    (β : K.TwoCell g1 g2) : HEq (K.whiskerL (P.fst A B) (pr2 P α β)) α := by
  unfold pr2; rw [P.fst_pair2]; exact castC_heq _ _ _

theorem pr2_snd {X A B : K.Obj} {f1 f2 : K.Hom X A} {g1 g2 : K.Hom X B} (α : K.TwoCell f1 f2)
    (β : K.TwoCell g1 g2) : HEq (K.whiskerL (P.snd A B) (pr2 P α β)) β := by
  unfold pr2; rw [P.snd_pair2]; exact castC_heq _ _ _

theorem pair_hext {X A B : K.Obj} {h1 h2 h1' h2' : K.Hom X (P.prod A B)} (e1 : h1 = h1')
    (e2 : h2 = h2') {γ : K.TwoCell h1 h2} {γ' : K.TwoCell h1' h2'}
    (hf : HEq (K.whiskerL (P.fst A B) γ) (K.whiskerL (P.fst A B) γ'))
    (hs : HEq (K.whiskerL (P.snd A B) γ) (K.whiskerL (P.snd A B) γ')) : HEq γ γ' := by
  subst e1; subst e2; exact heq_of_eq (P.pair2_uniq _ _ (eq_of_heq hf) (eq_of_heq hs))

end prod
end tk

section tp
variable {A : TwoCat} (P : HasBinaryProducts2 A)

def tpObj (F : Pshv2Obj TwoPointCat A) : TwoPointObj → A.Obj
  | .left => F.obj .left
  | .right => F.obj .right
  | .mid => P.prod (F.obj .left) (F.obj .right)

def tpMap (F : Pshv2Obj TwoPointCat A) :
    ∀ {U V : TwoPointObj}, TwoPointHom V U → A.Hom (tpObj P F U) (tpObj P F V) :=
  fun {U V} f =>
  match U, V, f with
  | .left, .left, _ => A.id1 _
  | .right, .right, _ => A.id1 _
  | .mid, .mid, _ => A.id1 _
  | .mid, .left, _ => P.fst _ _
  | .mid, .right, _ => P.snd _ _
  | .left, .right, f => Empty.elim f
  | .right, .left, f => Empty.elim f
  | .left, .mid, f => Empty.elim f
  | .right, .mid, f => Empty.elim f

def tpL (F : Pshv2Obj TwoPointCat A) : Pshv2Obj TwoPointCat A where
  obj := tpObj P F
  map := tpMap P F
  map_id := fun U => by cases U <;> rfl
  map_comp := fun {U V W} g f => by
    cases U <;> cases V <;> cases W <;> cases f <;> cases g <;>
      first | exact (A.comp1_id1 _).symm | exact (A.id1_comp1 _).symm

def tpEtaApp (F : Pshv2Obj TwoPointCat A) : ∀ U, A.Hom (F.obj U) (tpObj P F U)
  | .left => A.id1 _
  | .right => A.id1 _
  | .mid => P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())

def tpEta (F : Pshv2Obj TwoPointCat A) : Pshv2Hom F (tpL P F) where
  app := tpEtaApp P F
  nat := fun {U V} f => by
    cases U <;> cases V <;> cases f
    · exact (congrArg (A.comp1 _) (F.map_id .left)).symm
    · exact (congrArg (A.comp1 _) (F.map_id .right)).symm
    · exact (P.fst_pair1 _ _).trans (A.id1_comp1 _).symm
    · exact (P.snd_pair1 _ _).trans (A.id1_comp1 _).symm
    · exact (A.id1_comp1 _).trans ((A.comp1_id1 _).symm.trans
        (congrArg (A.comp1 _) (F.map_id .mid).symm))

def tpHomApp {F G : Pshv2Obj TwoPointCat A} (φ : Pshv2Hom F G) :
    ∀ U, A.Hom (tpObj P F U) (tpObj P G U)
  | .left => φ.app .left
  | .right => φ.app .right
  | .mid => P.pair1 (A.comp1 (φ.app .left) (P.fst _ _)) (A.comp1 (φ.app .right) (P.snd _ _))

def tpHom {F G : Pshv2Obj TwoPointCat A} (φ : Pshv2Hom F G) : Pshv2Hom (tpL P F) (tpL P G) where
  app := tpHomApp P φ
  nat := fun {U V} f => by
    cases U <;> cases V <;> cases f <;>
      first | exact (A.id1_comp1 _).trans (A.comp1_id1 _).symm | exact P.fst_pair1 _ _ | exact P.snd_pair1 _ _

def tpCellApp {F G : Pshv2Obj TwoPointCat A} {φ ψ : Pshv2Hom F G} (σ : Pshv2Cell φ ψ) :
    ∀ U, A.TwoCell (tpHomApp P φ U) (tpHomApp P ψ U)
  | .left => σ.app .left
  | .right => σ.app .right
  | .mid => pr2 P (A.whiskerR (σ.app .left) (P.fst _ _)) (A.whiskerR (σ.app .right) (P.snd _ _))

def tpCell {F G : Pshv2Obj TwoPointCat A} {φ ψ : Pshv2Hom F G} (σ : Pshv2Cell φ ψ) :
    Pshv2Cell (tpHom P φ) (tpHom P ψ) where
  app := tpCellApp P σ
  nat := fun {U V} f => by
    cases U <;> cases V <;> cases f <;>
      first | exact (A.whiskerL_id1 _).trans (A.whiskerR_id1 _).symm | exact pr2_fst P _ _ | exact pr2_snd P _ _

theorem tpHom_id (F : Pshv2Obj TwoPointCat A) :
    tpHom P ((PshvTwoCat TwoPointCat A).id1 F) = (PshvTwoCat TwoPointCat A).id1 (tpL P F) := by
  apply pshvHom_ext; intro U; cases U
  · rfl
  · rfl
  · show P.pair1 (A.comp1 (A.id1 _) (P.fst _ _)) (A.comp1 (A.id1 _) (P.snd _ _)) = A.id1 _
    rw [A.id1_comp1, A.id1_comp1, pair1_fst_snd]

theorem tpHom_comp {F G H : Pshv2Obj TwoPointCat A} (ψ : Pshv2Hom G H) (φ : Pshv2Hom F G) :
    tpHom P ((PshvTwoCat TwoPointCat A).comp1 ψ φ) =
      (PshvTwoCat TwoPointCat A).comp1 (tpHom P ψ) (tpHom P φ) := by
  apply pshvHom_ext; intro U; cases U
  · rfl
  · rfl
  · show P.pair1 (A.comp1 (A.comp1 (ψ.app .left) (φ.app .left)) (P.fst _ _))
        (A.comp1 (A.comp1 (ψ.app .right) (φ.app .right)) (P.snd _ _)) =
      A.comp1 (P.pair1 (A.comp1 (ψ.app .left) (P.fst _ _)) (A.comp1 (ψ.app .right) (P.snd _ _)))
        (P.pair1 (A.comp1 (φ.app .left) (P.fst _ _)) (A.comp1 (φ.app .right) (P.snd _ _)))
    apply prod_eq P
    · rw [P.fst_pair1, fst_pair1_assoc, A.assoc1, A.assoc1, P.fst_pair1]
    · rw [P.snd_pair1, snd_pair1_assoc, A.assoc1, A.assoc1, P.snd_pair1]


theorem tpCell_id {F G : Pshv2Obj TwoPointCat A} (φ : Pshv2Hom F G) :
    tpCell P ((PshvTwoCat TwoPointCat A).id2 φ) = (PshvTwoCat TwoPointCat A).id2 (tpHom P φ) := by
  apply pcell_ext; intro U; cases U
  · rfl
  · rfl
  · show pr2 P (A.whiskerR (A.id2 (φ.app .left)) (P.fst _ _))
        (A.whiskerR (A.id2 (φ.app .right)) (P.snd _ _)) = A.id2 _
    apply eq_of_heq
    apply pair_hext P rfl rfl
    · exact (pr2_fst P _ _).trans ((heq_of_eq (A.whiskerR_id2 _ _)).trans
        ((hid2 (P.fst_pair1 _ _).symm).trans (heq_of_eq (A.whiskerL_id2 _ _).symm)))
    · exact (pr2_snd P _ _).trans ((heq_of_eq (A.whiskerR_id2 _ _)).trans
        ((hid2 (P.snd_pair1 _ _).symm).trans (heq_of_eq (A.whiskerL_id2 _ _).symm)))

theorem tpCell_vcomp {F G : Pshv2Obj TwoPointCat A} {φ ψ χ : Pshv2Hom F G}
    (β : Pshv2Cell ψ χ) (α : Pshv2Cell φ ψ) :
    tpCell P ((PshvTwoCat TwoPointCat A).vcomp β α) =
      (PshvTwoCat TwoPointCat A).vcomp (tpCell P β) (tpCell P α) := by
  apply pcell_ext; intro U; cases U
  · rfl
  · rfl
  · show pr2 P (A.whiskerR (A.vcomp (β.app .left) (α.app .left)) (P.fst _ _))
        (A.whiskerR (A.vcomp (β.app .right) (α.app .right)) (P.snd _ _)) =
      A.vcomp (pr2 P (A.whiskerR (β.app .left) (P.fst _ _)) (A.whiskerR (β.app .right) (P.snd _ _)))
        (pr2 P (A.whiskerR (α.app .left) (P.fst _ _)) (A.whiskerR (α.app .right) (P.snd _ _)))
    apply eq_of_heq
    apply pair_hext P rfl rfl
    · exact (pr2_fst P _ _).trans ((heq_of_eq (A.whiskerR_vcomp _ _ _)).trans
        ((hvc (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm
          (pr2_fst P _ _).symm (pr2_fst P _ _).symm).trans
          (heq_of_eq (A.whiskerL_vcomp _ _ _).symm)))
    · exact (pr2_snd P _ _).trans ((heq_of_eq (A.whiskerR_vcomp _ _ _)).trans
        ((hvc (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm
          (pr2_snd P _ _).symm (pr2_snd P _ _).symm).trans
          (heq_of_eq (A.whiskerL_vcomp _ _ _).symm)))

theorem tpCell_whiskerL {F G H : Pshv2Obj TwoPointCat A} (g : Pshv2Hom G H)
    {f₁ f₂ : Pshv2Hom F G} (α : Pshv2Cell f₁ f₂) :
    HEq (tpCell P ((PshvTwoCat TwoPointCat A).whiskerL g α))
      ((PshvTwoCat TwoPointCat A).whiskerL (tpHom P g) (tpCell P α)) := by
  apply pcell_hext (tpHom_comp P g f₁) (tpHom_comp P g f₂)
  intro U; cases U
  · exact HEq.rfl
  · exact HEq.rfl
  · apply pair_hext P (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpHom_comp P g f₁))
      (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpHom_comp P g f₂))
    · exact (pr2_fst P _ _).trans ((A.whisker_assoc _ _ _).trans
        ((hwL rfl (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (pr2_fst P _ _).symm).trans
          ((A.whiskerL_comp1 _ _ _).symm.trans
            ((hwL (P.fst_pair1 _ _).symm rfl rfl HEq.rfl).trans (A.whiskerL_comp1 _ _ _)))))
    · exact (pr2_snd P _ _).trans ((A.whisker_assoc _ _ _).trans
        ((hwL rfl (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (pr2_snd P _ _).symm).trans
          ((A.whiskerL_comp1 _ _ _).symm.trans
            ((hwL (P.snd_pair1 _ _).symm rfl rfl HEq.rfl).trans (A.whiskerL_comp1 _ _ _)))))

theorem tpCell_whiskerR {F G H : Pshv2Obj TwoPointCat A} {g₁ g₂ : Pshv2Hom G H}
    (β : Pshv2Cell g₁ g₂) (f : Pshv2Hom F G) :
    HEq (tpCell P ((PshvTwoCat TwoPointCat A).whiskerR β f))
      ((PshvTwoCat TwoPointCat A).whiskerR (tpCell P β) (tpHom P f)) := by
  apply pcell_hext (tpHom_comp P g₁ f) (tpHom_comp P g₂ f)
  intro U; cases U
  · exact HEq.rfl
  · exact HEq.rfl
  · apply pair_hext P (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpHom_comp P g₁ f))
      (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpHom_comp P g₂ f))
    · exact (pr2_fst P _ _).trans ((A.whiskerR_comp1 _ _ _).symm.trans
        ((hwR rfl rfl HEq.rfl (P.fst_pair1 _ _).symm).trans ((A.whiskerR_comp1 _ _ _).trans
          ((hwR (P.fst_pair1 _ _).symm (P.fst_pair1 _ _).symm (pr2_fst P _ _).symm rfl).trans
            (A.whisker_assoc _ _ _)))))
    · exact (pr2_snd P _ _).trans ((A.whiskerR_comp1 _ _ _).symm.trans
        ((hwR rfl rfl HEq.rfl (P.snd_pair1 _ _).symm).trans ((A.whiskerR_comp1 _ _ _).trans
          ((hwR (P.snd_pair1 _ _).symm (P.snd_pair1 _ _).symm (pr2_snd P _ _).symm rfl).trans
            (A.whisker_assoc _ _ _)))))

def tpFun : TwoFunctor (PshvTwoCat TwoPointCat A) (PshvTwoCat TwoPointCat A) where
  obj := tpL P
  map1 := tpHom P
  map2 := tpCell P
  map1_id := tpHom_id P
  map1_comp := tpHom_comp P
  map2_id := tpCell_id P
  map2_vcomp := tpCell_vcomp P
  map2_whiskerL := tpCell_whiskerL P
  map2_whiskerR := tpCell_whiskerR P

theorem tpEta_nat1 {F G : Pshv2Obj TwoPointCat A} (φ : Pshv2Hom F G) :
    (PshvTwoCat TwoPointCat A).comp1 (tpHom P φ) (tpEta P F) =
      (PshvTwoCat TwoPointCat A).comp1 (tpEta P G) φ := by
  apply pshvHom_ext; intro U; cases U
  · exact (A.comp1_id1 _).trans (A.id1_comp1 _).symm
  · exact (A.comp1_id1 _).trans (A.id1_comp1 _).symm
  · show A.comp1 (P.pair1 (A.comp1 (φ.app .left) (P.fst _ _)) (A.comp1 (φ.app .right) (P.snd _ _)))
        (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())) =
      A.comp1 (P.pair1 (G.map (U := .mid) (V := .left) ()) (G.map (U := .mid) (V := .right) ()))
        (φ.app .mid)
    apply prod_eq P
    · rw [fst_pair1_assoc, fst_pair1_assoc, A.assoc1, P.fst_pair1]
      exact (φ.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).symm
    · rw [snd_pair1_assoc, snd_pair1_assoc, A.assoc1, P.snd_pair1]
      exact (φ.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).symm

def tpEtaT : TwoNatTrans (idTwoFunctor (PshvTwoCat TwoPointCat A)) (tpFun P) where
  app := tpEta P
  nat1 := fun φ => tpEta_nat1 P φ
  nat2 := fun {F G φ ψ} σ => by
    apply pcell_hext (tpEta_nat1 P φ) (tpEta_nat1 P ψ)
    intro U; cases U
    · exact (A.whiskerR_id1 _).trans (A.whiskerL_id1 _).symm
    · exact (A.whiskerR_id1 _).trans (A.whiskerL_id1 _).symm
    · apply pair_hext P (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpEta_nat1 P φ))
        (congrArg (fun k => Pshv2Hom.app k TwoPointObj.mid) (tpEta_nat1 P ψ))
      · exact (A.whisker_assoc _ _ _).symm.trans
          ((hwR (P.fst_pair1 _ _) (P.fst_pair1 _ _) (pr2_fst P _ _) rfl).trans
          ((A.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (P.fst_pair1 _ _)).trans
          ((σ.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).symm.trans
          ((hwL (P.fst_pair1 _ _).symm rfl rfl HEq.rfl).trans (A.whiskerL_comp1 _ _ _))))))
      · exact (A.whisker_assoc _ _ _).symm.trans
          ((hwR (P.snd_pair1 _ _) (P.snd_pair1 _ _) (pr2_snd P _ _) rfl).trans
          ((A.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (P.snd_pair1 _ _)).trans
          ((σ.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).symm.trans
          ((hwL (P.snd_pair1 _ _).symm rfl rfl HEq.rfl).trans (A.whiskerL_comp1 _ _ _))))))

end tp


section tps
variable {A : TwoCat} (P : HasBinaryProducts2 A)

abbrev pY (Y : Pshv2Obj TwoPointCat A) : A.Hom (Y.obj TwoPointObj.mid)
    (P.prod (Y.obj TwoPointObj.left) (Y.obj TwoPointObj.right)) :=
  P.pair1 (Y.map (U := .mid) (V := .left) ()) (Y.map (U := .mid) (V := .right) ())

noncomputable def tpInv (Y : Pshv2Obj TwoPointCat A) (hY : IsTwoPointSheaf A P Y) :
    A.Hom (P.prod (Y.obj TwoPointObj.left) (Y.obj TwoPointObj.right)) (Y.obj TwoPointObj.mid) :=
  Classical.choose hY

theorem tpInv_l (Y : Pshv2Obj TwoPointCat A) (hY : IsTwoPointSheaf A P Y) :
    A.comp1 (tpInv P Y hY) (pY P Y) = A.id1 _ := (Classical.choose_spec hY).1

theorem tpInv_r (Y : Pshv2Obj TwoPointCat A) (hY : IsTwoPointSheaf A P Y) :
    A.comp1 (pY P Y) (tpInv P Y hY) = A.id1 _ := (Classical.choose_spec hY).2

theorem Yl_inv (Y : Pshv2Obj TwoPointCat A) (hY : IsTwoPointSheaf A P Y) :
    A.comp1 (Y.map (U := .mid) (V := .left) ()) (tpInv P Y hY) = P.fst _ _ := by
  erw [← P.fst_pair1 (Y.map (U := .mid) (V := .left) ()) (Y.map (U := .mid) (V := .right) ()),
    A.assoc1, tpInv_r, A.comp1_id1]

theorem Yr_inv (Y : Pshv2Obj TwoPointCat A) (hY : IsTwoPointSheaf A P Y) :
    A.comp1 (Y.map (U := .mid) (V := .right) ()) (tpInv P Y hY) = P.snd _ _ := by
  erw [← P.snd_pair1 (Y.map (U := .mid) (V := .left) ()) (Y.map (U := .mid) (V := .right) ()),
    A.assoc1, tpInv_r, A.comp1_id1]

theorem pY_comp {X Y : Pshv2Obj TwoPointCat A} (g : Pshv2Hom (tpL P X) Y) :
    A.comp1 (pY P Y) (g.app .mid) =
      P.pair1 (A.comp1 (g.app .left) (P.fst _ _)) (A.comp1 (g.app .right) (P.snd _ _)) := by
  dsimp only [pY]
  apply prod_eq P
  · erw [P.fst_pair1, ← A.assoc1, P.fst_pair1]
    exact g.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()
  · erw [P.snd_pair1, ← A.assoc1, P.snd_pair1]
    exact g.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()

theorem mid_eq {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    (g : Pshv2Hom (tpL P X) Y) :
    A.comp1 (tpInv P Y hY) (P.pair1 (A.comp1 (g.app .left) (P.fst _ _))
      (A.comp1 (g.app .right) (P.snd _ _))) = g.app .mid := by
  erw [← pY_comp, ← A.assoc1, tpInv_l, A.id1_comp1]

theorem map_self {Y : Pshv2Obj TwoPointCat A} (U : TwoPointObj) :
    Y.map (U := U) (V := U) (TwoPointCat.id U) = A.id1 _ := Y.map_id U

noncomputable def tpExtApp {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    (f : Pshv2Hom X Y) : ∀ U, A.Hom (tpObj P X U) (Y.obj U)
  | .left => f.app .left
  | .right => f.app .right
  | .mid => A.comp1 (tpInv P Y hY)
      (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))

noncomputable def tpExt {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    (f : Pshv2Hom X Y) : Pshv2Hom (tpL P X) Y where
  app := tpExtApp P hY f
  nat := fun {U V} g => by
    cases U <;> cases V <;> cases g
    · exact (congrArg (fun k => A.comp1 k _) (Y.map_id TwoPointObj.left)).trans
        ((A.id1_comp1 _).trans (A.comp1_id1 _).symm)
    · exact (congrArg (fun k => A.comp1 k _) (Y.map_id TwoPointObj.right)).trans
        ((A.id1_comp1 _).trans (A.comp1_id1 _).symm)
    · show A.comp1 (Y.map (U := .mid) (V := .left) ()) (A.comp1 (tpInv P Y hY) _) = _
      erw [← A.assoc1, Yl_inv, P.fst_pair1]; rfl
    · show A.comp1 (Y.map (U := .mid) (V := .right) ()) (A.comp1 (tpInv P Y hY) _) = _
      erw [← A.assoc1, Yr_inv, P.snd_pair1]; rfl
    · exact (congrArg (fun k => A.comp1 k _) (Y.map_id TwoPointObj.mid)).trans
        ((A.id1_comp1 _).trans (A.comp1_id1 _).symm)


theorem tpExt_comp {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y) (f : Pshv2Hom X Y) :
    (PshvTwoCat TwoPointCat A).comp1 (tpExt P hY f) (tpEta P X) = f := by
  apply pshvHom_ext; intro U; cases U
  · exact A.comp1_id1 _
  · exact A.comp1_id1 _
  · show A.comp1 (A.comp1 (tpInv P Y hY)
        (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _))))
        (P.pair1 (X.map (U := .mid) (V := .left) ()) (X.map (U := .mid) (V := .right) ())) = _
    have e : A.comp1 (P.pair1 (A.comp1 (f.app .left) (P.fst _ _)) (A.comp1 (f.app .right) (P.snd _ _)))
        (P.pair1 (X.map (U := .mid) (V := .left) ()) (X.map (U := .mid) (V := .right) ())) =
        A.comp1 (pY P Y) (f.app .mid) := by
      erw [pair1_comp, pair1_comp, A.assoc1, A.assoc1, P.fst_pair1, P.snd_pair1]
      exact congrArg₂ P.pair1 (f.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).symm
        (f.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).symm
    erw [A.assoc1, e, ← A.assoc1, tpInv_l, A.id1_comp1]

theorem tpExt_uniq {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    (g₁ g₂ : Pshv2Hom (tpL P X) Y)
    (h : (PshvTwoCat TwoPointCat A).comp1 g₁ (tpEta P X) =
      (PshvTwoCat TwoPointCat A).comp1 g₂ (tpEta P X)) : g₁ = g₂ := by
  have hl : g₁.app TwoPointObj.left = g₂.app TwoPointObj.left := by
    have := congrArg (fun k => Pshv2Hom.app k TwoPointObj.left) h
    exact (A.comp1_id1 _).symm.trans (this.trans (A.comp1_id1 _))
  have hr : g₁.app TwoPointObj.right = g₂.app TwoPointObj.right := by
    have := congrArg (fun k => Pshv2Hom.app k TwoPointObj.right) h
    exact (A.comp1_id1 _).symm.trans (this.trans (A.comp1_id1 _))
  apply pshvHom_ext; intro U; cases U
  · exact hl
  · exact hr
  · erw [← mid_eq P hY g₁, ← mid_eq P hY g₂, hl, hr]

noncomputable def tpExt2App {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    {g₁ g₂ : Pshv2Hom (tpL P X) Y}
    (α : Pshv2Cell ((PshvTwoCat TwoPointCat A).comp1 g₁ (tpEta P X))
      ((PshvTwoCat TwoPointCat A).comp1 g₂ (tpEta P X))) :
    ∀ U : TwoPointObj, A.TwoCell (g₁.app U) (g₂.app U)
  | .left => castC (A.comp1_id1 _) (A.comp1_id1 _) (α.app .left)
  | .right => castC (A.comp1_id1 _) (A.comp1_id1 _) (α.app .right)
  | .mid => castC (mid_eq P hY g₁) (mid_eq P hY g₂) (A.whiskerL (tpInv P Y hY)
      (pr2 P (A.whiskerR (castC (A.comp1_id1 _) (A.comp1_id1 _) (α.app .left)) (P.fst _ _))
        (A.whiskerR (castC (A.comp1_id1 _) (A.comp1_id1 _) (α.app .right)) (P.snd _ _))))

noncomputable def tpExt2 {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    {g₁ g₂ : Pshv2Hom (tpL P X) Y}
    (α : Pshv2Cell ((PshvTwoCat TwoPointCat A).comp1 g₁ (tpEta P X))
      ((PshvTwoCat TwoPointCat A).comp1 g₂ (tpEta P X))) : Pshv2Cell g₁ g₂ where
  app := tpExt2App P hY α
  nat := fun {U V} f => by
    cases U <;> cases V <;> cases f
    · exact (hwL (Y.map_id TwoPointObj.left) rfl rfl HEq.rfl).trans
        ((A.whiskerL_id1 _).trans (A.whiskerR_id1 _).symm)
    · exact (hwL (Y.map_id TwoPointObj.right) rfl rfl HEq.rfl).trans
        ((A.whiskerL_id1 _).trans (A.whiskerR_id1 _).symm)
    · exact (hwL rfl (mid_eq P hY g₁).symm (mid_eq P hY g₂).symm (castC_heq _ _ _)).trans
        ((A.whiskerL_comp1 _ _ _).symm.trans ((hwL (Yl_inv P Y hY) rfl rfl HEq.rfl).trans
          (pr2_fst P _ _)))
    · exact (hwL rfl (mid_eq P hY g₁).symm (mid_eq P hY g₂).symm (castC_heq _ _ _)).trans
        ((A.whiskerL_comp1 _ _ _).symm.trans ((hwL (Yr_inv P Y hY) rfl rfl HEq.rfl).trans
          (pr2_snd P _ _)))
    · exact (hwL (Y.map_id TwoPointObj.mid) rfl rfl HEq.rfl).trans
        ((A.whiskerL_id1 _).trans (A.whiskerR_id1 _).symm)

theorem fpY {Z : A.Obj} {Y : Pshv2Obj TwoPointCat A} {h1 h2 : A.Hom Z (Y.obj TwoPointObj.mid)}
    (T : A.TwoCell h1 h2) :
    HEq (A.whiskerL (P.fst _ _) (A.whiskerL (pY P Y) T))
      (A.whiskerL (Y.map (U := .mid) (V := .left) ()) T) :=
  (A.whiskerL_comp1 _ _ _).symm.trans (hwL (P.fst_pair1 _ _) rfl rfl HEq.rfl)

theorem spY {Z : A.Obj} {Y : Pshv2Obj TwoPointCat A} {h1 h2 : A.Hom Z (Y.obj TwoPointObj.mid)}
    (T : A.TwoCell h1 h2) :
    HEq (A.whiskerL (P.snd _ _) (A.whiskerL (pY P Y) T))
      (A.whiskerL (Y.map (U := .mid) (V := .right) ()) T) :=
  (A.whiskerL_comp1 _ _ _).symm.trans (hwL (P.snd_pair1 _ _) rfl rfl HEq.rfl)

theorem tpExt2_whisker {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    {g₁ g₂ : Pshv2Hom (tpL P X) Y}
    (α : Pshv2Cell ((PshvTwoCat TwoPointCat A).comp1 g₁ (tpEta P X))
      ((PshvTwoCat TwoPointCat A).comp1 g₂ (tpEta P X))) :
    (PshvTwoCat TwoPointCat A).whiskerR (tpExt2 P hY α) (tpEta P X) = α := by
  apply pcell_ext; intro U; cases U
  · exact eq_of_heq ((A.whiskerR_id1 _).trans (castC_heq _ _ _))
  · exact eq_of_heq ((A.whiskerR_id1 _).trans (castC_heq _ _ _))
  · apply wL_inj (tpInv_l P Y hY)
    apply eq_of_heq
    apply pair_hext P rfl rfl
    · refine (fpY P _).trans (HEq.trans ?_ (fpY P _).symm)
      exact (A.whisker_assoc _ _ _).symm.trans
        ((hwR (g₁.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ())
          (g₂.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ())
          ((tpExt2 P hY α).nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()) rfl).trans
        ((A.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (P.fst_pair1 _ _)).trans
        ((hwR (A.comp1_id1 _).symm (A.comp1_id1 _).symm (castC_heq _ _ _) rfl).trans
        (α.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).symm))))
    · refine (spY P _).trans (HEq.trans ?_ (spY P _).symm)
      exact (A.whisker_assoc _ _ _).symm.trans
        ((hwR (g₁.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ())
          (g₂.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ())
          ((tpExt2 P hY α).nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()) rfl).trans
        ((A.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (P.snd_pair1 _ _)).trans
        ((hwR (A.comp1_id1 _).symm (A.comp1_id1 _).symm (castC_heq _ _ _) rfl).trans
        (α.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).symm))))

theorem tpExt2_uniq {X Y : Pshv2Obj TwoPointCat A} (hY : IsTwoPointSheaf A P Y)
    {g₁ g₂ : Pshv2Hom (tpL P X) Y} (β₁ β₂ : Pshv2Cell g₁ g₂)
    (h : (PshvTwoCat TwoPointCat A).whiskerR β₁ (tpEta P X) =
      (PshvTwoCat TwoPointCat A).whiskerR β₂ (tpEta P X)) : β₁ = β₂ := by
  have hl : β₁.app TwoPointObj.left = β₂.app TwoPointObj.left := by
    have := congrArg (fun k => Pshv2Cell.app k TwoPointObj.left) h
    exact eq_of_heq ((A.whiskerR_id1 _).symm.trans ((heq_of_eq this).trans (A.whiskerR_id1 _)))
  have hr : β₁.app TwoPointObj.right = β₂.app TwoPointObj.right := by
    have := congrArg (fun k => Pshv2Cell.app k TwoPointObj.right) h
    exact eq_of_heq ((A.whiskerR_id1 _).symm.trans ((heq_of_eq this).trans (A.whiskerR_id1 _)))
  apply pcell_ext; intro U; cases U
  · exact hl
  · exact hr
  · apply wL_inj (tpInv_l P Y hY)
    apply eq_of_heq
    apply pair_hext P rfl rfl
    · exact (fpY P _).trans ((β₁.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).trans
        ((heq_of_eq (congrArg (fun k => A.whiskerR k _) hl)).trans
          ((β₂.nat (U := TwoPointObj.mid) (V := TwoPointObj.left) ()).symm.trans (fpY P _).symm)))
    · exact (spY P _).trans ((β₁.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).trans
        ((heq_of_eq (congrArg (fun k => A.whiskerR k _) hr)).trans
          ((β₂.nat (U := TwoPointObj.mid) (V := TwoPointObj.right) ()).symm.trans (spY P _).symm)))

def sw (a b c d : A.Obj) : A.Hom (P.prod (P.prod a b) (P.prod c d)) (P.prod (P.prod a c) (P.prod b d)) :=
  P.pair1 (P.pair1 (A.comp1 (P.fst _ _) (P.fst _ _)) (A.comp1 (P.fst _ _) (P.snd _ _)))
    (P.pair1 (A.comp1 (P.snd _ _) (P.fst _ _)) (A.comp1 (P.snd _ _) (P.snd _ _)))

theorem sw_sw (a b c d : A.Obj) : A.comp1 (sw P a c b d) (sw P a b c d) = A.id1 _ := by
  unfold sw
  apply prod_eq P <;> apply prod_eq P <;>
    simp only [A.assoc1, fst_pair1_assoc, snd_pair1_assoc, P.fst_pair1, P.snd_pair1, A.comp1_id1]

theorem part4 : ∀ (A : TwoCat) (P : HasBinaryProducts2 A),
      ∃ R_A : ReflectiveSubTwoCat (PshvTwoCat TwoPointCat A),
        (∀ F, R_A.IsSheaf F ↔ IsTwoPointSheaf A P F) ∧
        PreservesBinProd2 (PshvTwoCat TwoPointCat A) (pshvBinProd TwoPointCat A P) R_A.L := by
  intro A P
  refine ⟨{ IsSheaf := IsTwoPointSheaf A P
            L := tpFun P
            η := tpEtaT P
            L_is_sheaf := fun F => ⟨A.id1 _, (A.id1_comp1 _).trans (pair1_fst_snd P),
              (A.comp1_id1 _).trans (pair1_fst_snd P)⟩
            extend1 := fun hY f => tpExt P hY f
            extend1_comp := fun {_ _} hY f => tpExt_comp P hY f
            extend1_uniq := fun hY g₁ g₂ h => tpExt_uniq P hY g₁ g₂ h
            extend2 := fun {_ _} hY {_ _} α => tpExt2 P hY α
            extend2_whisker := fun {_ _} hY {_ _} α => tpExt2_whisker P hY α
            extend2_uniq := fun {_ _} hY {_ _} β₁ β₂ h => tpExt2_uniq P hY β₁ β₂ h }, fun F => Iff.rfl, ?_⟩
  intro F G
  let φ := (pshvBinProd TwoPointCat A P).pair1 ((tpFun P).map1 ((pshvBinProd TwoPointCat A P).fst F G))
      ((tpFun P).map1 ((pshvBinProd TwoPointCat A P).snd F G))
  let ψ : ∀ U : TwoPointObj, A.Hom (((pshvBinProd TwoPointCat A P).prod (tpL P F) (tpL P G)).obj U)
      ((tpL P ((pshvBinProd TwoPointCat A P).prod F G)).obj U) := fun U =>
    match U with
    | .left => A.id1 _
    | .right => A.id1 _
    | .mid => sw P _ _ _ _
  have h1 : ∀ U, A.comp1 (ψ U) (φ.app U) = A.id1 _ := by
    intro U; cases U
    · exact (A.id1_comp1 _).trans (pair1_fst_snd P)
    · exact (A.id1_comp1 _).trans (pair1_fst_snd P)
    · exact sw_sw P _ _ _ _
  have h2 : ∀ U, A.comp1 (φ.app U) (ψ U) = A.id1 _ := by
    intro U; cases U
    · exact (A.comp1_id1 _).trans (pair1_fst_snd P)
    · exact (A.comp1_id1 _).trans (pair1_fst_snd P)
    · exact sw_sw P _ _ _ _
  exact ⟨invHom φ ψ h1 h2, pshvHom_ext h1, pshvHom_ext h2⟩

end tps

section alg
variable {K : TwoCat} {M : TwoMonad K}

theorem algHom_ext {A B : AlgObj M} {f g : AlgHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem algCell_ext {A B : AlgObj M} {f g : AlgHom A B} {x y : AlgTwoCell f g}
    (h : x.cell = y.cell) : x = y := by
  cases x; cases y; cases h; rfl

theorem algCell_hext {A B : AlgObj M} {f1 f2 f1' f2' : AlgHom A B} (e1 : f1 = f1') (e2 : f2 = f2')
    {x : AlgTwoCell f1 f2} {y : AlgTwoCell f1' f2'} (h : HEq x.cell y.cell) : HEq x y := by
  subst e1; subst e2; exact heq_of_eq (algCell_ext (eq_of_heq h))

end alg

theorem hmap2 {K L : TwoCat} (F : TwoFunctor K L) {A B : K.Obj} {f1 f2 f1' f2' : K.Hom A B}
    (h1 : f1 = f1') (h2 : f2 = f2') {x : K.TwoCell f1 f2} {y : K.TwoCell f1' f2'}
    (hxy : HEq x y) : HEq (F.map2 x) (F.map2 y) := by
  subst h1; subst h2; obtain rfl := eq_of_heq hxy; rfl

theorem wR_inj {K : TwoCat} {A B C : K.Obj} {f : K.Hom A B} {fi : K.Hom B A}
    (h : K.comp1 f fi = K.id1 B) {g1 g2 : K.Hom B C} {x y : K.TwoCell g1 g2}
    (hxy : K.whiskerR x f = K.whiskerR y f) : x = y := by
  have e1 : HEq x (K.whiskerR (K.whiskerR x f) fi) :=
    (K.whiskerR_id1 x).symm.trans ((hwR rfl rfl HEq.rfl h.symm).trans (K.whiskerR_comp1 x f fi))
  have e2 : HEq y (K.whiskerR (K.whiskerR y f) fi) :=
    (K.whiskerR_id1 y).symm.trans ((hwR rfl rfl HEq.rfl h.symm).trans (K.whiskerR_comp1 y f fi))
  rw [hxy] at e1
  exact eq_of_heq (e1.trans e2.symm)

section p1
variable {K : TwoCat} {R : ReflectiveSubTwoCat K} {M : TwoMonad K} (Lf : MonadReflectionLift R M)

def algL (A : AlgObj M) : AlgObj M where
  carrier := R.L.obj A.carrier
  act := K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)
  act_unit := by
    erw [K.assoc1, Lf.lift_unit, ← R.L.map1_comp, A.act_unit, R.L.map1_id]; rfl
  act_mult := by
    have n1 : K.comp1 (R.L.map1 (M.T.map1 A.act)) (Lf.lift.app (M.T.obj A.carrier)) =
        K.comp1 (Lf.lift.app A.carrier) (M.T.map1 (R.L.map1 A.act)) := Lf.lift.nat1 A.act
    have e1 : K.comp1 (R.L.map1 A.act) (R.L.map1 (M.mult.app A.carrier)) =
        K.comp1 (R.L.map1 A.act) (R.L.map1 (M.T.map1 A.act)) := by
      erw [← R.L.map1_comp, ← R.L.map1_comp, A.act_mult]; rfl
    erw [K.assoc1, Lf.lift_mult, M.T.map1_comp]
    erw [← K.assoc1, e1, K.assoc1, ← K.assoc1 (R.L.map1 (M.T.map1 A.act)), n1]
    exact (congrArg (K.comp1 _) (K.assoc1 _ _ _)).trans (K.assoc1 _ _ _).symm

def algHomL {A B : AlgObj M} (f : AlgHom A B) : AlgHom (algL Lf A) (algL Lf B) where
  hom := R.L.map1 f.hom
  comm := by
    have n : K.comp1 (R.L.map1 (M.T.map1 f.hom)) (Lf.lift.app A.carrier) =
        K.comp1 (Lf.lift.app B.carrier) (M.T.map1 (R.L.map1 f.hom)) := Lf.lift.nat1 f.hom
    show K.comp1 (R.L.map1 f.hom) (K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)) =
      K.comp1 (K.comp1 (R.L.map1 B.act) (Lf.lift.app B.carrier)) (M.T.map1 (R.L.map1 f.hom))
    erw [← K.assoc1, ← R.L.map1_comp, f.comm, R.L.map1_comp, K.assoc1, n, ← K.assoc1]
    all_goals rfl

def algCellL {A B : AlgObj M} {f g : AlgHom A B} (σ : AlgTwoCell f g) :
    AlgTwoCell (algHomL Lf f) (algHomL Lf g) where
  cell := R.L.map2 σ.cell
  comm := by
    show HEq (K.whiskerR (R.L.map2 σ.cell) (K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)))
      (K.whiskerL (K.comp1 (R.L.map1 B.act) (Lf.lift.app B.carrier)) (M.T.map2 (R.L.map2 σ.cell)))
    exact (K.whiskerR_comp1 _ _ _).trans
      ((hwR (R.L.map1_comp f.hom A.act).symm (R.L.map1_comp g.hom A.act).symm
        (R.L.map2_whiskerR σ.cell A.act).symm rfl).trans
      ((hwR (congrArg R.L.map1 f.comm) (congrArg R.L.map1 g.comm)
        (hmap2 R.L f.comm g.comm σ.comm) rfl).trans
      ((hwR (R.L.map1_comp _ _) (R.L.map1_comp _ _) (R.L.map2_whiskerL _ _) rfl).trans
      ((K.whisker_assoc _ _ _).trans
      ((hwL rfl (Lf.lift.nat1 f.hom) (Lf.lift.nat1 g.hom) (Lf.lift.nat2 σ.cell)).trans
      (K.whiskerL_comp1 _ _ _).symm)))))

def etaAlg (A : AlgObj M) : AlgHom A (algL Lf A) where
  hom := R.η.app A.carrier
  comm := by
    show K.comp1 (R.η.app A.carrier) A.act =
      K.comp1 (K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)) (M.T.map1 (R.η.app A.carrier))
    erw [K.assoc1, Lf.lift_η]
    exact (R.η.nat1 A.act).symm

def algFun (Lf : MonadReflectionLift R M) : TwoFunctor (AlgTwoCat M) (AlgTwoCat M) where
  obj := algL Lf
  map1 := algHomL Lf
  map2 := algCellL Lf
  map1_id := fun A => algHom_ext (R.L.map1_id A.carrier)
  map1_comp := fun g f => algHom_ext (R.L.map1_comp g.hom f.hom)
  map2_id := fun f => algCell_ext (R.L.map2_id f.hom)
  map2_vcomp := fun β α => algCell_ext (R.L.map2_vcomp β.cell α.cell)
  map2_whiskerL := fun {_ _ _} g {f₁ f₂} α =>
    algCell_hext (algHom_ext (R.L.map1_comp g.hom f₁.hom)) (algHom_ext (R.L.map1_comp g.hom f₂.hom))
      (R.L.map2_whiskerL g.hom α.cell)
  map2_whiskerR := fun {_ _ _ g₁ g₂} β f =>
    algCell_hext (algHom_ext (R.L.map1_comp g₁.hom f.hom)) (algHom_ext (R.L.map1_comp g₂.hom f.hom))
      (R.L.map2_whiskerR β.cell f.hom)

def etaAlgT (Lf : MonadReflectionLift R M) : TwoNatTrans (idTwoFunctor (AlgTwoCat M)) (algFun Lf) where
  app := etaAlg Lf
  nat1 := fun f => algHom_ext (R.η.nat1 f.hom)
  nat2 := fun {_ _ f g} σ =>
    algCell_hext (algHom_ext (R.η.nat1 f.hom)) (algHom_ext (R.η.nat1 g.hom)) (R.η.nat2 σ.cell)

theorem liftInv_eta (X : K.Obj) :
    K.comp1 (Lf.liftInv X) (R.η.app (M.T.obj X)) = M.T.map1 (R.η.app X) := by
  erw [← Lf.lift_η, ← K.assoc1, Lf.lift_inv_hom, K.id1_comp1]

def algExt1 {A B : AlgObj M} (hB : R.IsSheaf B.carrier) (f : AlgHom A B) :
    AlgHom (algL Lf A) B where
  hom := R.extend1 hB f.hom
  comm := by
    show K.comp1 (R.extend1 hB f.hom) (K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)) =
      K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom))
    have k := liftInv_eta Lf A.carrier
    have hx : K.comp1 (K.comp1 (K.comp1 (R.extend1 hB f.hom)
        (K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier))) (Lf.liftInv A.carrier))
        (R.η.app (M.T.obj A.carrier)) = K.comp1 f.hom A.act := by
      erw [K.assoc1, k, K.assoc1, K.assoc1, Lf.lift_η]
      have n : K.comp1 (R.L.map1 A.act) (R.η.app (M.T.obj A.carrier)) =
          K.comp1 (R.η.app A.carrier) A.act := R.η.nat1 A.act
      erw [n, ← K.assoc1, R.extend1_comp]
      all_goals rfl
    have hy : K.comp1 (K.comp1 (K.comp1 B.act (M.T.map1 (R.extend1 hB f.hom)))
        (Lf.liftInv A.carrier)) (R.η.app (M.T.obj A.carrier)) = K.comp1 f.hom A.act := by
      erw [K.assoc1, k, K.assoc1, ← M.T.map1_comp, R.extend1_comp, f.comm]
      all_goals rfl
    have H := R.extend1_uniq hB _ _ (hx.trans hy.symm)
    exact (K.comp1_id1 _).symm.trans ((congrArg (K.comp1 _) (Lf.lift_inv_hom _).symm).trans
      ((K.assoc1 _ _ _).symm.trans ((congrArg (fun k => K.comp1 k _) H).trans
      ((K.assoc1 _ _ _).trans ((congrArg (K.comp1 _) (Lf.lift_inv_hom _)).trans
      (K.comp1_id1 _))))))

def algExt2 (Lf : MonadReflectionLift R M) {A B : AlgObj M} (hB : R.IsSheaf B.carrier)
    {g₁ g₂ : AlgHom (algL Lf A) B}
    (α : AlgTwoCell (K := K) (M := M) ((AlgTwoCat M).comp1 g₁ (etaAlg Lf A))
      ((AlgTwoCat M).comp1 g₂ (etaAlg Lf A))) : AlgTwoCell g₁ g₂ where
  cell := R.extend2 hB α.cell
  comm := by
    let β := R.extend2 hB α.cell
    let act' := K.comp1 (R.L.map1 A.act) (Lf.lift.app A.carrier)
    let X : K.TwoCell (K.comp1 B.act (M.T.map1 g₁.hom)) (K.comp1 B.act (M.T.map1 g₂.hom)) :=
      castC g₁.comm g₂.comm (K.whiskerR β act')
    let Y : K.TwoCell (K.comp1 B.act (M.T.map1 g₁.hom)) (K.comp1 B.act (M.T.map1 g₂.hom)) :=
      K.whiskerL B.act (M.T.map2 β)
    have k := liftInv_eta Lf A.carrier
    have hw : R.extend2 hB α.cell = β := rfl
    have common : ∀ (Z : K.TwoCell (K.comp1 B.act (M.T.map1 g₁.hom)) (K.comp1 B.act (M.T.map1 g₂.hom))),
        HEq (K.whiskerR (K.whiskerR Z (Lf.liftInv A.carrier)) (R.η.app (M.T.obj A.carrier)))
          (K.whiskerR Z (M.T.map1 (R.η.app A.carrier))) := fun Z =>
      (K.whiskerR_comp1 _ _ _).symm.trans (hwR rfl rfl HEq.rfl k)
    have hX : HEq (K.whiskerR X (M.T.map1 (R.η.app A.carrier)))
        (K.whiskerL B.act (M.T.map2 α.cell)) :=
      (hwR g₁.comm.symm g₂.comm.symm (castC_heq _ _ _) rfl).trans
        ((K.whiskerR_comp1 _ _ _).symm.trans
        ((hwR rfl rfl HEq.rfl (etaAlg Lf A).comm.symm).trans
        ((K.whiskerR_comp1 _ _ _).trans
        ((hwR rfl rfl (heq_of_eq (R.extend2_whisker hB α.cell)) rfl).trans α.comm))))
    have hY : HEq (K.whiskerR Y (M.T.map1 (R.η.app A.carrier)))
        (K.whiskerL B.act (M.T.map2 α.cell)) :=
      (K.whisker_assoc _ _ _).trans
        ((hwL rfl (M.T.map1_comp _ _).symm (M.T.map1_comp _ _).symm
          (M.T.map2_whiskerR _ _).symm).trans
        (hwL rfl rfl rfl (heq_of_eq (congrArg M.T.map2 (R.extend2_whisker hB α.cell)))))
    have E2 := R.extend2_uniq hB (K.whiskerR X (Lf.liftInv A.carrier))
      (K.whiskerR Y (Lf.liftInv A.carrier))
      (eq_of_heq ((common X).trans (hX.trans (hY.symm.trans (common Y).symm))))
    have E : X = Y := wR_inj (Lf.lift_inv_hom A.carrier) E2
    exact (castC_heq g₁.comm g₂.comm (K.whiskerR β act')).symm.trans (heq_of_eq E)

theorem part1 : ∀ (K : TwoCat) (R : ReflectiveSubTwoCat K) (M : TwoMonad K)
        (_L : MonadReflectionLift R M),
      ∃ R_alg : ReflectiveSubTwoCat (AlgTwoCat M),
        (∀ A : AlgObj M, R_alg.IsSheaf A ↔ R.IsSheaf A.carrier) ∧
        (∀ A : AlgObj M, (R_alg.L.obj A).carrier = R.L.obj A.carrier) ∧
        (∀ A : AlgObj M, HEq (R_alg.η.app A).hom (R.η.app A.carrier)) := by
  intro K R M Lf
  refine ⟨{ IsSheaf := fun A => R.IsSheaf A.carrier
            L := algFun Lf
            η := etaAlgT Lf
            L_is_sheaf := fun A => R.L_is_sheaf A.carrier
            extend1 := fun hB f => algExt1 Lf hB f
            extend1_comp := fun hB f => algHom_ext (R.extend1_comp hB f.hom)
            extend1_uniq := fun hB g₁ g₂ h =>
              algHom_ext (R.extend1_uniq hB g₁.hom g₂.hom (congrArg AlgHom.hom h))
            extend2 := fun {_ _} hB {_ _} α => algExt2 Lf hB α
            extend2_whisker := fun {_ _} hB {_ _} α => algCell_ext (R.extend2_whisker hB α.cell)
            extend2_uniq := fun {_ _} hB {_ _} β₁ β₂ h =>
              algCell_ext (R.extend2_uniq hB β₁.cell β₂.cell (congrArg AlgTwoCell.cell h)) },
    fun A => Iff.rfl, fun A => rfl, fun A => HEq.rfl⟩

end p1

section catTools

def castH (C : SmallCat) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (f : C.Hom a b) :
    C.Hom a' b' := ha ▸ hb ▸ f

theorem castH_heq (C : SmallCat) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (f : C.Hom a b) :
    HEq (castH C ha hb f) f := by
  subst ha; subst hb; rfl

theorem hidC (C : SmallCat) {a b : C.Obj} (h : a = b) : HEq (C.id a) (C.id b) := by
  subst h; rfl

theorem hcompC (C : SmallCat) {a b c a' b' c' : C.Obj} (ha : a = a') (hb : b = b') (hc : c = c')
    {g : C.Hom b c} {g' : C.Hom b' c'} {f : C.Hom a b} {f' : C.Hom a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst ha; subst hb; subst hc; obtain rfl := eq_of_heq hg; obtain rfl := eq_of_heq hf; rfl

theorem hmapF {C D : SmallCat} (G : CatFunctor C D) {a b a' b' : C.Obj} (ha : a = a') (hb : b = b')
    {x : C.Hom a b} {y : C.Hom a' b'} (hxy : HEq x y) : HEq (G.map x) (G.map y) := by
  subst ha; subst hb; obtain rfl := eq_of_heq hxy; rfl

theorem fheq_map {C D : SmallCat} {G1 G2 : CatFunctor C D} (h : G1 = G2) {a b : C.Obj}
    (x : C.Hom a b) : HEq (G1.map x) (G2.map x) := by
  subst h; rfl

theorem fobj_eq {C D : SmallCat} {G1 G2 : CatFunctor C D} (h : G1 = G2) (a : C.Obj) :
    G1.obj a = G2.obj a := by
  subst h; rfl

theorem catFunctor_ext {C D : SmallCat} {G1 G2 : CatFunctor C D} (ho : ∀ x, G1.obj x = G2.obj x)
    (hm : ∀ {x y : C.Obj} (f : C.Hom x y), HEq (G1.map f) (G2.map f)) : G1 = G2 := by
  cases G1 with | mk o1 m1 _ _ =>
  cases G2 with | mk o2 m2 _ _ =>
  have ho' : o1 = o2 := funext ho
  subst ho'
  have hm' : @m1 = @m2 := by
    funext x y f
    exact eq_of_heq (hm f)
  subst hm'
  rfl

theorem smf_ext {C D : StrictMonCat} {F G : StrictMonFunctor C D} (h : F.toFunctor = G.toFunctor) :
    F = G := by
  cases F; cases G; cases h; rfl

theorem smnt_ext {C D : StrictMonCat} {F G : StrictMonFunctor C D} {x y : StrictMonNatTrans F G}
    (h : ∀ t, x.toNatTrans.app t = y.toNatTrans.app t) : x = y := by
  cases x with | mk x1 _ _ =>
  cases y with | mk y1 _ _ =>
  cases x1 with | mk a1 _ =>
  cases y1 with | mk a2 _ =>
  have : a1 = a2 := funext h
  subst this; rfl

theorem smnt_app_heq {C D : StrictMonCat} {F1 G1 F2 G2 : StrictMonFunctor C D} (e1 : F1 = F2)
    (e2 : G1 = G2) {x : StrictMonNatTrans F1 G1} {y : StrictMonNatTrans F2 G2} (h : HEq x y)
    (t : C.cat.Obj) : HEq (x.toNatTrans.app t) (y.toNatTrans.app t) := by
  subst e1; subst e2; obtain rfl := eq_of_heq h; rfl

theorem smnt_hext {C D : StrictMonCat} {F1 G1 F2 G2 : StrictMonFunctor C D} (e1 : F1 = F2)
    (e2 : G1 = G2) {x : StrictMonNatTrans F1 G1} {y : StrictMonNatTrans F2 G2}
    (h : ∀ t, HEq (x.toNatTrans.app t) (y.toNatTrans.app t)) : HEq x y := by
  subst e1; subst e2; exact heq_of_eq (smnt_ext fun t => eq_of_heq (h t))

theorem htensor (D : StrictMonCat) {a1 b1 a2 b2 a1' b1' a2' b2' : D.cat.Obj}
    (h1 : a1 = a1') (h2 : b1 = b1') (h3 : a2 = a2') (h4 : b2 = b2')
    {f : D.cat.Hom a1 b1} {f' : D.cat.Hom a1' b1'} {g : D.cat.Hom a2 b2} {g' : D.cat.Hom a2' b2'}
    (hf : HEq f f') (hg : HEq g g') : HEq (D.tensorHom f g) (D.tensorHom f' g') := by
  subst h1; subst h2; subst h3; subst h4
  obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

end catTools

section sep
variable {S : GrothendieckSite} {G : Pshv2Obj S.base Cat2}

theorem restr_obj_eq {U : S.base.Obj} (cov : CoveringFamily S.base U) (x : (G.obj U).Obj)
    (i j : cov.Idx) (W : S.base.Obj) (p₁ : S.base.Hom W (cov.dom i)) (p₂ : S.base.Hom W (cov.dom j))
    (h : S.base.comp (cov.mor i) p₁ = S.base.comp (cov.mor j) p₂) :
    (G.map p₁).obj ((G.map (cov.mor i)).obj x) = (G.map p₂).obj ((G.map (cov.mor j)).obj x) := by
  have h1 := fobj_eq (G.map_comp (cov.mor i) p₁).symm x
  have h2 := fobj_eq (G.map_comp (cov.mor j) p₂).symm x
  exact h1.trans ((congrArg (fun k => (G.map k).obj x) h).trans h2.symm)

theorem restr_hom_heq {U : S.base.Obj} (cov : CoveringFamily S.base U) {x y : (G.obj U).Obj}
    (g : (G.obj U).Hom x y)
    (i j : cov.Idx) (W : S.base.Obj) (p₁ : S.base.Hom W (cov.dom i)) (p₂ : S.base.Hom W (cov.dom j))
    (h : S.base.comp (cov.mor i) p₁ = S.base.comp (cov.mor j) p₂) :
    HEq ((G.map p₁).map ((G.map (cov.mor i)).map g)) ((G.map p₂).map ((G.map (cov.mor j)).map g)) := by
  have h1 := fheq_map (G.map_comp (cov.mor i) p₁).symm g
  have h2 := fheq_map (G.map_comp (cov.mor j) p₂).symm g
  have h3 : HEq ((G.map (S.base.comp (cov.mor i) p₁)).map g)
      ((G.map (S.base.comp (cov.mor j) p₂)).map g) := by rw [h]
  exact h1.trans (h3.trans h2.symm)

theorem sep_obj (hG : IsCatTwoSheaf S G) {U : S.base.Obj} (c : S.Cov U) (x y : (G.obj U).Obj)
    (h : ∀ i, (G.map ((S.family c).mor i)).obj x = (G.map ((S.family c).mor i)).obj y) : x = y := by
  obtain ⟨z, _, hz⟩ := (hG U c).1
    ⟨fun i => (G.map ((S.family c).mor i)).obj x, restr_obj_eq (S.family c) x⟩
  exact (hz x fun i => rfl).trans (hz y fun i => (h i).symm).symm

theorem sep_hom (hG : IsCatTwoSheaf S G) {U : S.base.Obj} (c : S.Cov U) {x y : (G.obj U).Obj}
    (g₁ g₂ : (G.obj U).Hom x y)
    (h : ∀ i, (G.map ((S.family c).mor i)).map g₁ = (G.map ((S.family c).mor i)).map g₂) :
    g₁ = g₂ := by
  obtain ⟨z, _, hz⟩ := (hG U c).2 x y
    ⟨fun i => (G.map ((S.family c).mor i)).map g₁, restr_hom_heq (S.family c) g₁⟩
  exact (hz g₁ fun i => rfl).trans (hz g₂ fun i => (h i).symm).symm

theorem sep_hom_heq (hG : IsCatTwoSheaf S G) {U : S.base.Obj} (c : S.Cov U)
    {x y x' y' : (G.obj U).Obj} (hx : x = x') (hy : y = y')
    (g₁ : (G.obj U).Hom x y) (g₂ : (G.obj U).Hom x' y')
    (h : ∀ i, HEq ((G.map ((S.family c).mor i)).map g₁) ((G.map ((S.family c).mor i)).map g₂)) :
    HEq g₁ g₂ := by
  subst hx; subst hy
  exact heq_of_eq (sep_hom hG c g₁ g₂ fun i => eq_of_heq (h i))

theorem glue_obj (hG : IsCatTwoSheaf S G) {U : S.base.Obj} (c : S.Cov U)
    (m : CatMatchingObj G (S.family c)) :
    ∃ x : (G.obj U).Obj, ∀ i, (G.map ((S.family c).mor i)).obj x = m.sec i := by
  obtain ⟨z, hz, _⟩ := (hG U c).1 m
  exact ⟨z, hz⟩

theorem glue_hom (hG : IsCatTwoSheaf S G) {U : S.base.Obj} (c : S.Cov U) (x y : (G.obj U).Obj)
    (s : ∀ i, (G.obj ((S.family c).dom i)).Hom ((G.map ((S.family c).mor i)).obj x)
      ((G.map ((S.family c).mor i)).obj y))
    (hs : ∀ (i j : (S.family c).Idx) (W : S.base.Obj) (p₁ : S.base.Hom W ((S.family c).dom i))
      (p₂ : S.base.Hom W ((S.family c).dom j)),
      S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
      HEq ((G.map p₁).map (s i)) ((G.map p₂).map (s j))) :
    ∃ f : (G.obj U).Hom x y, ∀ i, (G.map ((S.family c).mor i)).map f = s i := by
  obtain ⟨z, hz, _⟩ := (hG U c).2 x y ⟨s, hs⟩
  exact ⟨z, hz⟩

end sep

theorem p2_back (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2)
    (hF : IsCatTwoSheaf S (forgetMonPshv S.base F)) : IsMonTwoSheaf S F := by
  intro U c T
  constructor
  · intro k hk
    have compat_obj : ∀ t (i j : (S.family c).Idx) (W : S.base.Obj)
        (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
        S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
        ((forgetMonPshv S.base F).map p₁).obj ((k i).toFunctor.obj t) =
          ((forgetMonPshv S.base F).map p₂).obj ((k j).toFunctor.obj t) :=
      fun t i j W p₁ p₂ h =>
        congrArg (fun H : StrictMonFunctor T (F.obj W) => H.toFunctor.obj t) (hk i j W p₁ p₂ h)
    choose hobj hhobj using fun t => glue_obj hF c ⟨fun i => (k i).toFunctor.obj t, compat_obj t⟩
    have compat_hom : ∀ {t t' : T.cat.Obj} (u : T.cat.Hom t t') (i j : (S.family c).Idx)
        (W : S.base.Obj)
        (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
        S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
        HEq (((forgetMonPshv S.base F).map p₁).map
              (castH _ (hhobj t i).symm (hhobj t' i).symm ((k i).toFunctor.map u)))
            (((forgetMonPshv S.base F).map p₂).map
              (castH _ (hhobj t j).symm (hhobj t' j).symm ((k j).toFunctor.map u))) :=
      fun {t t'} u i j W p₁ p₂ h =>
        (hmapF _ (hhobj t i) (hhobj t' i) (castH_heq _ _ _ _)).trans
          ((fheq_map (congrArg StrictMonFunctor.toFunctor (hk i j W p₁ p₂ h)) u).trans
            (hmapF _ (hhobj t j) (hhobj t' j) (castH_heq _ _ _ _)).symm)
    choose hmap hhmap using fun (t t' : T.cat.Obj) (u : T.cat.Hom t t') =>
      glue_hom hF c (hobj t) (hobj t')
        (fun i => castH _ (hhobj t i).symm (hhobj t' i).symm ((k i).toFunctor.map u))
        (compat_hom u)
    have hm_heq : ∀ {t t' : T.cat.Obj} (u : T.cat.Hom t t') (i : (S.family c).Idx),
        HEq ((F.map ((S.family c).mor i)).toFunctor.map (hmap t t' u)) ((k i).toFunctor.map u) :=
      fun u i => (heq_of_eq (hhmap _ _ u i)).trans (castH_heq _ _ _ _)
    let H0 : CatFunctor T.cat (F.obj U).cat :=
      { obj := hobj
        map := fun {t t'} u => hmap t t' u
        map_id := fun t => sep_hom hF c _ _ fun i => eq_of_heq ((hm_heq _ i).trans
          ((heq_of_eq ((k i).toFunctor.map_id t)).trans ((hidC _ (hhobj t i).symm).trans
            (heq_of_eq ((F.map ((S.family c).mor i)).toFunctor.map_id _).symm))))
        map_comp := fun g f => sep_hom hF c _ _ fun i => eq_of_heq ((hm_heq _ i).trans
          ((heq_of_eq ((k i).toFunctor.map_comp g f)).trans
          ((hcompC _ (hhobj _ i).symm (hhobj _ i).symm (hhobj _ i).symm (hm_heq g i).symm
            (hm_heq f i).symm).trans
          (heq_of_eq ((F.map ((S.family c).mor i)).toFunctor.map_comp _ _).symm)))) }
    have pto : ∀ t t' : T.cat.Obj, hobj (T.tensorObj t t') = (F.obj U).tensorObj (hobj t) (hobj t') :=
      fun t t' => sep_obj hF c _ _ fun i =>
        (hhobj _ i).trans (((k i).preserves_tensor_obj t t').trans
          ((congrArg₂ _ (hhobj t i).symm (hhobj t' i).symm).trans
            ((F.map ((S.family c).mor i)).preserves_tensor_obj _ _).symm))
    let H : StrictMonFunctor T (F.obj U) :=
      { toFunctor := H0
        preserves_unit := sep_obj hF c _ _ fun i =>
          (hhobj _ i).trans ((k i).preserves_unit.trans (F.map ((S.family c).mor i)).preserves_unit.symm)
        preserves_tensor_obj := pto
        preserves_tensor_hom := fun {X₁ Y₁ X₂ Y₂} f₁ f₂ =>
          sep_hom_heq hF c (pto X₁ X₂) (pto Y₁ Y₂) _ _ fun i =>
            (hm_heq _ i).trans (((k i).preserves_tensor_hom f₁ f₂).trans
              ((htensor _ (hhobj _ i).symm (hhobj _ i).symm (hhobj _ i).symm (hhobj _ i).symm
                (hm_heq f₁ i).symm (hm_heq f₂ i).symm).trans
              ((F.map ((S.family c).mor i)).preserves_tensor_hom _ _).symm)) }
    refine ⟨H, fun i => smf_ext (catFunctor_ext (fun t => hhobj t i) (fun u => hm_heq u i)),
      fun h' hh' => ?_⟩
    have ho : ∀ t, h'.toFunctor.obj t = hobj t := fun t => sep_obj hF c _ _ fun i =>
      (fobj_eq (congrArg StrictMonFunctor.toFunctor (hh' i)) t).trans (hhobj t i).symm
    exact smf_ext (catFunctor_ext ho (fun u => sep_hom_heq hF c (ho _) (ho _) _ _ fun i =>
      (fheq_map (congrArg StrictMonFunctor.toFunctor (hh' i)) u).trans (hm_heq u i).symm))
  · intro h₁ h₂ α hα
    have feq : ∀ (i j : (S.family c).Idx) (W : S.base.Obj)
        (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
        S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
        ∀ h' : StrictMonFunctor T (F.obj U),
        MonCat2.comp1 (F.map p₁) (MonCat2.comp1 (F.map ((S.family c).mor i)) h') =
          MonCat2.comp1 (F.map p₂) (MonCat2.comp1 (F.map ((S.family c).mor j)) h') := by
      intro i j W p₁ p₂ h h'
      exact (MonCat2.assoc1 _ _ _).symm.trans ((congrArg (fun k => MonCat2.comp1 k h')
        ((F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _)))).trans
        (MonCat2.assoc1 _ _ _))
    have compat : ∀ t (i j : (S.family c).Idx) (W : S.base.Obj)
        (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
        S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
        HEq (((forgetMonPshv S.base F).map p₁).map ((α i).toNatTrans.app t))
          (((forgetMonPshv S.base F).map p₂).map ((α j).toNatTrans.app t)) :=
      fun t i j W p₁ p₂ h =>
        smnt_app_heq (feq i j W p₁ p₂ h h₁) (feq i j W p₁ p₂ h h₂) (hα i j W p₁ p₂ h) t
    choose bapp hbapp using fun t => glue_hom hF c (h₁.toFunctor.obj t) (h₂.toFunctor.obj t)
      (fun i => (α i).toNatTrans.app t) (compat t)
    let β0 : CatNatTrans h₁.toFunctor h₂.toFunctor :=
      { app := bapp
        naturality := fun {t t'} u => sep_hom hF c _ _ fun i => by
          erw [(F.map ((S.family c).mor i)).toFunctor.map_comp,
            (F.map ((S.family c).mor i)).toFunctor.map_comp, hbapp, hbapp]
          exact (α i).toNatTrans.naturality u }
    let β : StrictMonNatTrans h₁ h₂ :=
      { toNatTrans := β0
        unit_app := sep_hom_heq hF c h₁.preserves_unit h₂.preserves_unit _ _ fun i =>
          (heq_of_eq (hbapp _ i)).trans ((α i).unit_app.trans
            ((hidC _ (F.map ((S.family c).mor i)).preserves_unit).symm.trans
              (heq_of_eq ((F.map ((S.family c).mor i)).toFunctor.map_id _).symm)))
        tensor_app := fun t t' =>
          sep_hom_heq hF c (h₁.preserves_tensor_obj t t') (h₂.preserves_tensor_obj t t') _ _ fun i =>
            (heq_of_eq (hbapp _ i)).trans (((α i).tensor_app t t').trans
              ((htensor _ rfl rfl rfl rfl (heq_of_eq (hbapp t i).symm)
                (heq_of_eq (hbapp t' i).symm)).trans
              ((F.map ((S.family c).mor i)).preserves_tensor_hom _ _).symm)) }
    refine ⟨β, fun i => smnt_ext fun t => hbapp t i, fun β' hβ' => smnt_ext fun t =>
      sep_hom hF c _ _ fun i => ?_⟩
    exact (congrArg (fun z : StrictMonNatTrans _ _ => z.toNatTrans.app t) (hβ' i)).trans
      (hbapp t i).symm

section natm

abbrev natDisc : SmallCat where
  Obj := ℕ
  Hom := fun n m => PLift (n = m)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

theorem plift_heq {a b c d : ℕ} (h1 : a = c) (h2 : b = d) (x : PLift (a = b)) (y : PLift (c = d)) :
    HEq x y := by
  subst h1; subst h2; cases x; cases y; rfl

abbrev natMon : StrictMonCat where
  cat := natDisc
  tensorObj := fun (a b : ℕ) => a + b
  tensorHom := fun f g => ⟨congrArg₂ (· + ·) f.down g.down⟩
  unit := (0 : ℕ)
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  tensor_assoc_obj := Nat.add_assoc
  tensor_assoc_hom := fun _ _ _ => plift_heq (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) _ _
  tensor_unit_left_obj := Nat.zero_add
  tensor_unit_left_hom := fun _ => plift_heq (Nat.zero_add _) (Nat.zero_add _) _ _
  tensor_unit_right_obj := Nat.add_zero
  tensor_unit_right_hom := fun _ => plift_heq (Nat.add_zero _) (Nat.add_zero _) _ _

variable (D : StrictMonCat)

def pw (X : D.cat.Obj) : ℕ → D.cat.Obj
  | 0 => D.unit
  | n + 1 => D.tensorObj X (pw X n)

theorem pw_add (X : D.cat.Obj) (n m : ℕ) : pw D X (n + m) = D.tensorObj (pw D X n) (pw D X m) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact (D.tensor_unit_left_obj _).symm
  | succ n ih =>
    rw [Nat.add_right_comm]
    show D.tensorObj X (pw D X (n + m)) = D.tensorObj (D.tensorObj X (pw D X n)) (pw D X m)
    rw [ih, D.tensor_assoc_obj]

theorem pw_one (X : D.cat.Obj) : pw D X 1 = X := D.tensor_unit_right_obj X

def pwF (X : D.cat.Obj) : StrictMonFunctor natMon D where
  toFunctor :=
    { obj := pw D X
      map := fun {n m} f => castH D.cat rfl (congrArg (pw D X) f.down) (D.cat.id (pw D X n))
      map_id := fun _ => rfl
      map_comp := fun {a b c} g f => by
        obtain ⟨hf⟩ := f; obtain ⟨hg⟩ := g; subst hf; subst hg
        exact (D.cat.id_comp _).symm }
  preserves_unit := rfl
  preserves_tensor_obj := pw_add D X
  preserves_tensor_hom := fun {X₁ Y₁ X₂ Y₂} f₁ f₂ =>
    (castH_heq D.cat rfl _ (D.cat.id (pw D X (X₁ + X₂)))).trans ((hidC _ (pw_add D X X₁ X₂)).trans
      ((heq_of_eq (D.tensor_id _ _)).symm.trans
        (htensor D rfl (congrArg (pw D X) f₁.down) rfl (congrArg (pw D X) f₂.down)
          (castH_heq D.cat rfl _ (D.cat.id (pw D X X₁))).symm
          (castH_heq D.cat rfl _ (D.cat.id (pw D X X₂))).symm)))

theorem nat_smf_ext {H1 H2 : StrictMonFunctor natMon D}
    (h : ∀ n, H1.toFunctor.obj n = H2.toFunctor.obj n) : H1 = H2 :=
  smf_ext (catFunctor_ext h (fun {x y} f => by
    obtain ⟨hf⟩ := f; subst hf
    exact (heq_of_eq (H1.toFunctor.map_id x)).trans ((hidC _ (h x)).trans
      (heq_of_eq (H2.toFunctor.map_id x).symm))))

theorem pw_map {D E : StrictMonCat} (G : StrictMonFunctor D E) (X : D.cat.Obj) (n : ℕ) :
    G.toFunctor.obj (pw D X n) = pw E (G.toFunctor.obj X) n := by
  induction n with
  | zero => exact G.preserves_unit
  | succ n ih => exact (G.preserves_tensor_obj _ _).trans (congrArg _ ih)

def pwH {X Y : D.cat.Obj} (g : D.cat.Hom X Y) : ∀ n, D.cat.Hom (pw D X n) (pw D Y n)
  | 0 => D.cat.id D.unit
  | n + 1 => D.tensorHom g (pwH g n)

theorem pwH_congr {X Y : D.cat.Obj} (g : D.cat.Hom X Y) {n n' : ℕ} (h : n = n') :
    HEq (pwH D g n) (pwH D g n') := by subst h; rfl

theorem pwH_hcongr {X Y X' Y' : D.cat.Obj} (hX : X = X') (hY : Y = Y') {g : D.cat.Hom X Y}
    {g' : D.cat.Hom X' Y'} (hg : HEq g g') (n : ℕ) : HEq (pwH D g n) (pwH D g' n) := by
  subst hX; subst hY; obtain rfl := eq_of_heq hg; rfl

theorem pwH_add {X Y : D.cat.Obj} (g : D.cat.Hom X Y) (n m : ℕ) :
    HEq (pwH D g (n + m)) (D.tensorHom (pwH D g n) (pwH D g m)) := by
  induction n with
  | zero => exact (pwH_congr D g (Nat.zero_add m)).trans (D.tensor_unit_left_hom _).symm
  | succ n ih =>
    exact (pwH_congr D g (Nat.add_right_comm n 1 m)).trans
      ((htensor D rfl rfl (pw_add D X n m) (pw_add D Y n m) HEq.rfl ih).trans
        (D.tensor_assoc_hom _ _ _).symm)

theorem pwH_one {X Y : D.cat.Obj} (g : D.cat.Hom X Y) : HEq (pwH D g 1) g :=
  D.tensor_unit_right_hom g

theorem map_pwH {D E : StrictMonCat} (G : StrictMonFunctor D E) {X Y : D.cat.Obj}
    (g : D.cat.Hom X Y) (n : ℕ) :
    HEq (G.toFunctor.map (pwH D g n)) (pwH E (G.toFunctor.map g) n) := by
  induction n with
  | zero => exact (heq_of_eq (G.toFunctor.map_id _)).trans (hidC _ G.preserves_unit)
  | succ n ih =>
    exact (G.preserves_tensor_hom _ _).trans
      (htensor E rfl rfl (pw_map G X n) (pw_map G Y n) HEq.rfl ih)

def pwNT {X Y : D.cat.Obj} (g : D.cat.Hom X Y) : StrictMonNatTrans (pwF D X) (pwF D Y) where
  toNatTrans :=
    { app := pwH D g
      naturality := fun {n m} u => by
        obtain ⟨hu⟩ := u; subst hu
        exact (D.cat.id_comp _).trans (D.cat.comp_id _).symm }
  unit_app := HEq.rfl
  tensor_app := fun n m => pwH_add D g n m

def castNT {C E : StrictMonCat} {F1 F2 G1 G2 : StrictMonFunctor C E} (e1 : F1 = F2) (e2 : G1 = G2)
    (x : StrictMonNatTrans F1 G1) : StrictMonNatTrans F2 G2 := e1 ▸ e2 ▸ x

theorem castNT_heq {C E : StrictMonCat} {F1 F2 G1 G2 : StrictMonFunctor C E} (e1 : F1 = F2)
    (e2 : G1 = G2) (x : StrictMonNatTrans F1 G1) : HEq (castNT e1 e2 x) x := by
  subst e1; subst e2; rfl

end natm

theorem p2_fwd (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2)
    (hM : IsMonTwoSheaf S F) : IsCatTwoSheaf S (forgetMonPshv S.base F) := by
  intro U c
  have feq : ∀ (i j : (S.family c).Idx) (W : S.base.Obj)
      (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
      S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
      ∀ h' : StrictMonFunctor natMon (F.obj U),
      MonCat2.comp1 (F.map p₁) (MonCat2.comp1 (F.map ((S.family c).mor i)) h') =
        MonCat2.comp1 (F.map p₂) (MonCat2.comp1 (F.map ((S.family c).mor j)) h') := by
    intro i j W p₁ p₂ h h'
    exact (MonCat2.assoc1 _ _ _).symm.trans ((congrArg (fun k => MonCat2.comp1 k h')
      ((F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _)))).trans
      (MonCat2.assoc1 _ _ _))
  constructor
  · intro m
    let k : ∀ i, StrictMonFunctor natMon (F.obj ((S.family c).dom i)) := fun i =>
      pwF (F.obj ((S.family c).dom i)) (m.sec i)
    obtain ⟨h, hh, huniq⟩ := (hM U c natMon).1 k (fun i j W p₁ p₂ hp => nat_smf_ext _ fun n =>
      (pw_map (F.map p₁) _ n).trans ((congrArg (fun z => pw _ z n) (m.compat i j W p₁ p₂ hp)).trans
        (pw_map (F.map p₂) _ n).symm))
    refine ⟨h.toFunctor.obj 1, fun i => ?_, fun y hy => ?_⟩
    · exact (fobj_eq (congrArg StrictMonFunctor.toFunctor (hh i)) 1).trans (pw_one _ _)
    · have e := huniq (pwF (F.obj U) y) (fun i => nat_smf_ext _ fun n =>
        (pw_map (F.map ((S.family c).mor i)) y n).trans (congrArg (fun z => pw _ z n) (hy i)))
      exact (pw_one _ y).symm.trans (fobj_eq (congrArg StrictMonFunctor.toFunctor e) 1)
  · intro x y mh
    have hx : ∀ (z : (F.obj U).cat.Obj) i, MonCat2.comp1 (F.map ((S.family c).mor i)) (pwF (F.obj U) z) =
        pwF (F.obj ((S.family c).dom i)) ((F.map ((S.family c).mor i)).toFunctor.obj z) :=
      fun z i => nat_smf_ext _ fun n => pw_map (F.map ((S.family c).mor i)) z n
    let α : ∀ i, StrictMonNatTrans (MonCat2.comp1 (F.map ((S.family c).mor i)) (pwF (F.obj U) x))
        (MonCat2.comp1 (F.map ((S.family c).mor i)) (pwF (F.obj U) y)) := fun i =>
      castNT (hx x i).symm (hx y i).symm (pwNT _ (mh.sec i))
    have happ : ∀ i n, HEq ((α i).toNatTrans.app n) (pwH _ (mh.sec i) n) := fun i n =>
      smnt_app_heq (hx x i) (hx y i) (castNT_heq _ _ _) n
    obtain ⟨β, hβ, hβu⟩ := (hM U c natMon).2 (pwF (F.obj U) x) (pwF (F.obj U) y) α
      (fun i j W p₁ p₂ hp => smnt_hext (feq i j W p₁ p₂ hp _) (feq i j W p₁ p₂ hp _) fun n =>
        (hmapF _ (pw_map _ x n) (pw_map _ y n) (happ i n)).trans
        ((map_pwH (F.map p₁) (mh.sec i) n).trans
        ((pwH_hcongr _ (restr_obj_eq (G := forgetMonPshv S.base F) (S.family c) x i j W p₁ p₂ hp)
            (restr_obj_eq (G := forgetMonPshv S.base F) (S.family c) y i j W p₁ p₂ hp)
            (mh.compat i j W p₁ p₂ hp) n).trans
        ((map_pwH (F.map p₂) (mh.sec j) n).symm.trans
        (hmapF _ (pw_map _ x n) (pw_map _ y n) (happ j n)).symm))))
    refine ⟨castH _ (pw_one _ x) (pw_one _ y) (β.toNatTrans.app 1), fun i => ?_, fun g hg => ?_⟩
    · exact eq_of_heq ((hmapF _ (pw_one _ x).symm (pw_one _ y).symm (castH_heq _ _ _ _)).trans
        ((heq_of_eq (congrArg (fun z : StrictMonNatTrans _ _ => z.toNatTrans.app 1) (hβ i))).trans
        ((happ i 1).trans (pwH_one _ _))))
    · have e := hβu (pwNT _ g) (fun i => smnt_ext fun n => eq_of_heq
        ((map_pwH (F.map ((S.family c).mor i)) g n).trans
          ((heq_of_eq (congrArg (fun z => pwH _ z n) (hg i))).trans (happ i n).symm)))
      exact eq_of_heq ((pwH_one _ g).symm.trans
        ((heq_of_eq (congrArg (fun z : StrictMonNatTrans _ _ => z.toNatTrans.app 1) e)).trans
          (castH_heq _ _ _ _).symm))

theorem part2 : ∀ (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2),
      IsMonTwoSheaf S F ↔ IsCatTwoSheaf S (forgetMonPshv S.base F) :=
  fun S F => ⟨p2_fwd S F, p2_back S F⟩

theorem iso_of_comp {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} (φ : Pshv2Hom F G)
    (ψ : ∀ U, A.Hom (G.obj U) (F.obj U))
    (h1 : ∀ U, A.comp1 (ψ U) (φ.app U) = A.id1 (F.obj U))
    (h2 : ∀ U, A.comp1 (φ.app U) (ψ U) = A.id1 (G.obj U)) :
    (PshvTwoCat X A).comp1 (invHom φ ψ h1 h2) φ = (PshvTwoCat X A).id1 F ∧
    (PshvTwoCat X A).comp1 φ (invHom φ ψ h1 h2) = (PshvTwoCat X A).id1 G :=
  ⟨pshvHom_ext h1, pshvHom_ext h2⟩

theorem part5 : ∀ (S : GrothendieckSite) (A : TwoCat) (P : HasBinaryProducts2 A)
        (Pl : PlusSystem S A P),
      (∀ G : Pshv2Obj S.base A, Pl.IsSheaf G →
        Nonempty (Iso1 (PshvTwoCat S.base A) G (Pl.plus.obj G))) ∧
      PreservesBinProd2 (PshvTwoCat S.base A) (pshvBinProd S.base A P) Pl.plus := by
  intro S A P Pl
  constructor
  · intro G hG
    choose invc hinvc1 hinvc2 using Pl.sheaf_desc_iso G hG
    have cond : ∀ U (c₁ c₂ : S.Cov U),
        A.comp1 (invc U c₁) (Pl.descProj G U c₁) = A.comp1 (invc U c₂) (Pl.descProj G U c₂) := by
      intro U c₁ c₂; rw [hinvc1, hinvc1]
    choose h hh1 hh2 using fun U => Pl.colimUniv G U (G.obj U) (invc U) (cond U)
    have condI : ∀ U (c₁ c₂ : S.Cov U),
        A.comp1 (Pl.colimInj G U c₁) (Pl.descProj G U c₁) =
          A.comp1 (Pl.colimInj G U c₂) (Pl.descProj G U c₂) := by
      intro U c₁ c₂; rw [Pl.colimInj_comm, Pl.colimInj_comm]
    have k1 : ∀ U, A.comp1 (h U) ((Pl.toPlus.app G).app U) = A.id1 (G.obj U) := by
      intro U
      obtain ⟨c⟩ := Pl.covNonempty U
      rw [← Pl.colimInj_comm G U c]; erw [← A.assoc1, hh1, hinvc1]
    have k2 : ∀ U, A.comp1 ((Pl.toPlus.app G).app U) (h U) = A.id1 ((Pl.plus.obj G).obj U) := by
      intro U
      obtain ⟨g, hg1, hg2⟩ := Pl.colimUniv G U _ (Pl.colimInj G U) (condI U)
      have e1 := hg2 (A.comp1 ((Pl.toPlus.app G).app U) (h U)) (by
        intro c
        erw [A.assoc1, hh1, ← Pl.colimInj_comm G U c, A.assoc1, hinvc2, A.comp1_id1])
      have e2 := hg2 (A.id1 _) (by intro c; rw [A.id1_comp1])
      rw [e1, e2]
    exact ⟨{ hom := Pl.toPlus.app G
             inv := invHom (Pl.toPlus.app G) h k1 k2
             inv_hom := (iso_of_comp (Pl.toPlus.app G) h k1 k2).1
             hom_inv := (iso_of_comp (Pl.toPlus.app G) h k1 k2).2 }⟩
  · intro F G
    choose inv hinv using Pl.exact_colim_prod F G
    let FG : Pshv2Obj S.base A := (pshvBinProd S.base A P).prod F G
    let φ := (pshvBinProd S.base A P).pair1 (Pl.plus.map1 ((pshvBinProd S.base A P).fst F G))
      (Pl.plus.map1 ((pshvBinProd S.base A P).snd F G))
    have condI : ∀ U (c₁ c₂ : S.Cov U),
        A.comp1 (Pl.colimInj FG U c₁) (Pl.descProj FG U c₁) =
          A.comp1 (Pl.colimInj FG U c₂) (Pl.descProj FG U c₂) := by
      intro U c₁ c₂; exact (Pl.colimInj_comm FG U c₁).trans (Pl.colimInj_comm FG U c₂).symm
    have k1 : ∀ U, A.comp1 (inv U) (φ.app U) = A.id1 _ := by
      intro U
      obtain ⟨g, hg1, hg2⟩ := Pl.colimUniv FG U _ (Pl.colimInj FG U) (condI U)
      have e1 := hg2 (A.comp1 (inv U) (φ.app U)) (by
        intro c
        have := Pl.exact_colim_prod_nat F G U c
        erw [A.assoc1]
        change A.comp1 (inv U) (A.comp1 (P.pair1 _ _) (Pl.colimInj FG U c)) = _
        erw [this, ← A.assoc1, hinv, A.assoc1, (Pl.desc_prod_iso F G U c).inv_hom, A.comp1_id1])
      have e2 := hg2 (A.id1 _) (by intro c; rw [A.id1_comp1])
      rw [e1, e2]
    have k2 : ∀ U, A.comp1 (φ.app U) (inv U) = A.id1 _ := by
      intro U
      apply Pl.exact_colim_prod_epic F G U
      intro c
      erw [A.assoc1, hinv, A.id1_comp1, ← A.assoc1]
      change A.comp1 (A.comp1 (P.pair1 _ _) (Pl.colimInj FG U c)) _ = _
      erw [Pl.exact_colim_prod_nat, A.assoc1, (Pl.desc_prod_iso F G U c).hom_inv, A.comp1_id1]
    exact ⟨invHom φ inv k1 k2, (iso_of_comp φ inv k1 k2).1, (iso_of_comp φ inv k1 k2).2⟩

theorem arrow_thin : ∀ {x y : arrowCat.Obj} (f g : arrowCat.Hom x y), f = g := by
  intro x y f g
  cases x <;> cases y <;> first | rfl | exact (f : Empty).elim

theorem part6 : ((∀ u : TwoPointObj, IsLinOrdCat (linOrdObstructionPshv.obj u)) ∧
      (∀ G : Pshv2Obj TwoPointCat Cat2,
        IsTwoPointSheaf Cat2 cat2BinProd G →
        Iso1 Cat2 (G.obj .left) arrowCat →
        Iso1 Cat2 (G.obj .right) arrowCat →
        ¬ IsLinOrdCat (G.obj .mid))) := by
  constructor
  · intro u
    cases u
    · exact ⟨arrow_thin, fun x y => by
        cases x <;> cases y
        · exact Or.inl ⟨()⟩
        · exact Or.inl ⟨()⟩
        · exact Or.inr ⟨()⟩
        · exact Or.inl ⟨()⟩⟩
    · exact ⟨arrow_thin, fun x y => by
        cases x <;> cases y
        · exact Or.inl ⟨()⟩
        · exact Or.inl ⟨()⟩
        · exact Or.inr ⟨()⟩
        · exact Or.inl ⟨()⟩⟩
    · exact ⟨fun _ _ => rfl, fun _ _ => Or.inl ⟨()⟩⟩
  · intro G hG iL iR hlin
    obtain ⟨ψ, _, h2⟩ := hG
    let pL : CatFunctor (G.obj .mid) (G.obj .left) := G.map (U := .mid) (V := .left) ()
    let pR : CatFunctor (G.obj .mid) (G.obj .right) := G.map (U := .mid) (V := .right) ()
    have hpL : ∀ a b, pL.obj (ψ.obj (a, b)) = a := fun a b =>
      congrArg (fun (F : CatFunctor (prodSmallCat (G.obj .left) (G.obj .right))
        (prodSmallCat (G.obj .left) (G.obj .right))) => (F.obj (a, b)).1) h2
    have hpR : ∀ a b, pR.obj (ψ.obj (a, b)) = b := fun a b =>
      congrArg (fun (F : CatFunctor (prodSmallCat (G.obj .left) (G.obj .right))
        (prodSmallCat (G.obj .left) (G.obj .right))) => (F.obj (a, b)).2) h2
    have hL : ∀ t, iL.hom.obj (iL.inv.obj t) = t := fun t =>
      congrArg (fun (F : CatFunctor _ _) => F.obj t) iL.hom_inv
    have hR : ∀ t, iR.hom.obj (iR.inv.obj t) = t := fun t =>
      congrArg (fun (F : CatFunctor _ _) => F.obj t) iR.hom_inv
    let x := ψ.obj (iL.inv.obj false, iR.inv.obj true)
    let y := ψ.obj (iL.inv.obj true, iR.inv.obj false)
    have hxL : iL.hom.obj (pL.obj x) = false := (congrArg iL.hom.obj (hpL _ _)).trans (hL _)
    have hxR : iR.hom.obj (pR.obj x) = true := (congrArg iR.hom.obj (hpR _ _)).trans (hR _)
    have hyL : iL.hom.obj (pL.obj y) = true := (congrArg iL.hom.obj (hpL _ _)).trans (hL _)
    have hyR : iR.hom.obj (pR.obj y) = false := (congrArg iR.hom.obj (hpR _ _)).trans (hR _)
    rcases hlin.2 x y with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have g := iR.hom.map (pR.map f)
      rw [hxR, hyR] at g
      exact (g : Empty).elim
    · have g := iL.hom.map (pL.map f)
      rw [hxL, hyL] at g
      exact (g : Empty).elim


section gen3
variable {K : TwoCat} (P : HasBinaryProducts2 K) (R : ReflectiveSubTwoCat K)
  (hPP : PreservesBinProd2 K P R.L)

def thA (X Y : K.Obj) : K.Hom (R.L.obj (P.prod X Y)) (P.prod (R.L.obj X) (R.L.obj Y)) :=
  P.pair1 (R.L.map1 (P.fst X Y)) (R.L.map1 (P.snd X Y))

noncomputable def thI (X Y : K.Obj) : K.Hom (P.prod (R.L.obj X) (R.L.obj Y)) (R.L.obj (P.prod X Y)) :=
  Classical.choose (hPP X Y)

theorem thI_thA (X Y : K.Obj) : K.comp1 (thI P R hPP X Y) (thA P R X Y) = K.id1 _ :=
  (Classical.choose_spec (hPP X Y)).1

theorem thA_thI (X Y : K.Obj) : K.comp1 (thA P R X Y) (thI P R hPP X Y) = K.id1 _ :=
  (Classical.choose_spec (hPP X Y)).2

def etaR (X : K.Obj) : K.Hom X (R.L.obj X) := R.η.app X

def E2 (X Y : K.Obj) : K.Hom (P.prod X Y) (P.prod (R.L.obj X) (R.L.obj Y)) :=
  P.pair1 (K.comp1 (etaR R X) (P.fst X Y)) (K.comp1 (etaR R Y) (P.snd X Y))

theorem thA_eta (X Y : K.Obj) : K.comp1 (thA P R X Y) (etaR R (P.prod X Y)) = E2 P R X Y := by
  unfold thA E2
  erw [pair1_comp]
  exact congrArg₂ P.pair1 (R.η.nat1 (P.fst X Y)) (R.η.nat1 (P.snd X Y))

theorem thI_E2 (X Y : K.Obj) : K.comp1 (thI P R hPP X Y) (E2 P R X Y) = etaR R (P.prod X Y) := by
  erw [← thA_eta, ← K.assoc1, thI_thA, K.id1_comp1]

theorem E2_pair {W X Y : K.Obj} (a : K.Hom W X) (b : K.Hom W Y) :
    K.comp1 (E2 P R X Y) (P.pair1 a b) = P.pair1 (K.comp1 (etaR R X) a) (K.comp1 (etaR R Y) b) := by
  unfold E2
  erw [pair1_comp, K.assoc1, K.assoc1, P.fst_pair1, P.snd_pair1]

theorem epi1 (hPP : PreservesBinProd2 K P R.L) {X Y Z : K.Obj} (hZ : R.IsSheaf Z) (u v : K.Hom (P.prod (R.L.obj X) (R.L.obj Y)) Z)
    (h : K.comp1 u (E2 P R X Y) = K.comp1 v (E2 P R X Y)) : u = v := by
  have e : K.comp1 u (thA P R X Y) = K.comp1 v (thA P R X Y) :=
    R.extend1_uniq hZ _ _ (by erw [K.assoc1, K.assoc1, thA_eta, h]; all_goals rfl)
  erw [← K.comp1_id1 u, ← K.comp1_id1 v, ← thA_thI P R hPP, ← K.assoc1, ← K.assoc1, e]

theorem epi2cell (hPP : PreservesBinProd2 K P R.L) {X Y Z : K.Obj} (hZ : R.IsSheaf Z) {u v : K.Hom (P.prod (R.L.obj X) (R.L.obj Y)) Z}
    (γ₁ γ₂ : K.TwoCell u v)
    (h : K.whiskerR γ₁ (E2 P R X Y) = K.whiskerR γ₂ (E2 P R X Y)) : γ₁ = γ₂ := by
  have c : ∀ γ : K.TwoCell u v, HEq (K.whiskerR (K.whiskerR γ (thA P R X Y)) (etaR R (P.prod X Y)))
      (K.whiskerR γ (E2 P R X Y)) := fun γ =>
    (K.whiskerR_comp1 _ _ _).symm.trans (hwR rfl rfl HEq.rfl (thA_eta P R X Y))
  have e : K.whiskerR γ₁ (thA P R X Y) = K.whiskerR γ₂ (thA P R X Y) :=
    R.extend2_uniq hZ _ _ (eq_of_heq ((c γ₁).trans ((heq_of_eq h).trans (c γ₂).symm)))
  exact wR_inj (thA_thI P R hPP X Y) e

def E3 (X Y Z : K.Obj) : K.Hom (P.prod (P.prod X Y) Z)
    (P.prod (P.prod (R.L.obj X) (R.L.obj Y)) (R.L.obj Z)) :=
  P.pair1 (K.comp1 (E2 P R X Y) (P.fst _ _)) (K.comp1 (etaR R Z) (P.snd _ _))

theorem epi3 (hPP : PreservesBinProd2 K P R.L) {X Y Z W : K.Obj} (hW : R.IsSheaf W)
    (u v : K.Hom (P.prod (P.prod (R.L.obj X) (R.L.obj Y)) (R.L.obj Z)) W)
    (h : K.comp1 u (E3 P R X Y Z) = K.comp1 v (E3 P R X Y Z)) : u = v := by
  let ι := P.pair1 (K.comp1 (thA P R X Y) (P.fst (R.L.obj (P.prod X Y)) (R.L.obj Z)))
    (P.snd (R.L.obj (P.prod X Y)) (R.L.obj Z))
  let ιi := P.pair1 (K.comp1 (thI P R hPP X Y) (P.fst (P.prod (R.L.obj X) (R.L.obj Y)) (R.L.obj Z)))
    (P.snd (P.prod (R.L.obj X) (R.L.obj Y)) (R.L.obj Z))
  have hE2f : ∀ A B : K.Obj, K.comp1 (P.fst _ _) (E2 P R A B) = K.comp1 (etaR R A) (P.fst A B) :=
    fun A B => P.fst_pair1 _ _
  have hE2s : ∀ A B : K.Obj, K.comp1 (P.snd _ _) (E2 P R A B) = K.comp1 (etaR R B) (P.snd A B) :=
    fun A B => P.snd_pair1 _ _
  have hιE : K.comp1 ι (E2 P R (P.prod X Y) Z) = E3 P R X Y Z := by
    apply prod_eq P
    · erw [fst_pair1_assoc, P.fst_pair1, K.assoc1, hE2f, ← K.assoc1, thA_eta]
    · erw [snd_pair1_assoc, P.snd_pair1]
      exact (P.snd_pair1 _ _).symm
  have hιι : K.comp1 ι ιi = K.id1 _ := by
    apply prod_eq P
    · simp only [ι, ιi, fst_pair1_assoc, K.assoc1, P.fst_pair1, K.comp1_id1]
      erw [← K.assoc1, thA_thI, K.id1_comp1]
    · simp only [ι, ιi, snd_pair1_assoc, K.assoc1, P.snd_pair1, K.comp1_id1]
  have e := epi1 P R hPP hW (K.comp1 u ι) (K.comp1 v ι) (by erw [K.assoc1, K.assoc1, hιE, h]; all_goals rfl)
  erw [← K.comp1_id1 u, ← K.comp1_id1 v, ← hιι, ← K.assoc1, ← K.assoc1, e]
  all_goals rfl

theorem pr2_whiskerR {W X A B : K.Obj} {f1 f2 : K.Hom X A} {g1 g2 : K.Hom X B}
    (x : K.TwoCell f1 f2) (y : K.TwoCell g1 g2) (h : K.Hom W X) :
    HEq (K.whiskerR (pr2 P x y) h) (pr2 P (K.whiskerR x h) (K.whiskerR y h)) :=
  pair_hext P (pair1_comp P _ _ _) (pair1_comp P _ _ _)
    ((K.whisker_assoc _ _ _).symm.trans ((hwR (P.fst_pair1 _ _) (P.fst_pair1 _ _) (pr2_fst P x y) rfl).trans
      (pr2_fst P _ _).symm))
    ((K.whisker_assoc _ _ _).symm.trans ((hwR (P.snd_pair1 _ _) (P.snd_pair1 _ _) (pr2_snd P x y) rfl).trans
      (pr2_snd P _ _).symm))

theorem hpr2 {X A B : K.Obj} {f1 f2 f1' f2' : K.Hom X A} {g1 g2 g1' g2' : K.Hom X B}
    (e1 : f1 = f1') (e2 : f2 = f2') (e3 : g1 = g1') (e4 : g2 = g2')
    {x : K.TwoCell f1 f2} {x' : K.TwoCell f1' f2'} {y : K.TwoCell g1 g2} {y' : K.TwoCell g1' g2'}
    (hx : HEq x x') (hy : HEq y y') : HEq (pr2 P x y) (pr2 P x' y') := by
  subst e1; subst e2; subst e3; subst e4
  obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq hy; rfl

theorem wL_pr2 {X A B A' B' : K.Obj} {f1 f2 : K.Hom X A} {g1 g2 : K.Hom X B}
    (a : K.Hom A A') (b : K.Hom B B') (x : K.TwoCell f1 f2) (y : K.TwoCell g1 g2) :
    HEq (K.whiskerL (P.pair1 (K.comp1 a (P.fst A B)) (K.comp1 b (P.snd A B))) (pr2 P x y))
      (pr2 P (K.whiskerL a x) (K.whiskerL b y)) := by
  have e : ∀ (h1 : K.Hom X A) (h2 : K.Hom X B),
      K.comp1 (P.pair1 (K.comp1 a (P.fst A B)) (K.comp1 b (P.snd A B))) (P.pair1 h1 h2) =
        P.pair1 (K.comp1 a h1) (K.comp1 b h2) := by
    intro h1 h2; erw [pair1_comp, K.assoc1, K.assoc1, P.fst_pair1, P.snd_pair1]
  exact pair_hext P (e _ _) (e _ _)
    ((K.whiskerL_comp1 _ _ _).symm.trans ((hwL (P.fst_pair1 _ _) rfl rfl HEq.rfl).trans
      ((K.whiskerL_comp1 _ _ _).trans ((hwL rfl (P.fst_pair1 _ _) (P.fst_pair1 _ _) (pr2_fst P x y)).trans
        (pr2_fst P _ _).symm))))
    ((K.whiskerL_comp1 _ _ _).symm.trans ((hwL (P.snd_pair1 _ _) rfl rfl HEq.rfl).trans
      ((K.whiskerL_comp1 _ _ _).trans ((hwL rfl (P.snd_pair1 _ _) (P.snd_pair1 _ _) (pr2_snd P x y)).trans
        (pr2_snd P _ _).symm))))

end gen3

section gen3b
variable {K : TwoCat} (P : HasBinaryProducts2 K) (T : HasTerminal2 K) (R : ReflectiveSubTwoCat K)
  (hPP : PreservesBinProd2 K P R.L) (hTT : PreservesTerm2 K T R.L)

noncomputable def LtG {X : K.Obj} (t : K.Hom (P.prod X X) X) :
    K.Hom (P.prod (R.L.obj X) (R.L.obj X)) (R.L.obj X) :=
  K.comp1 (R.L.map1 t) (thI P R hPP X X)

theorem K1g {X : K.Obj} (t : K.Hom (P.prod X X) X) :
    K.comp1 (LtG P R hPP t) (E2 P R X X) = K.comp1 (etaR R X) t := by
  unfold LtG
  erw [K.assoc1, thI_E2]
  exact R.η.nat1 t

theorem K1ag {X W : K.Obj} (t : K.Hom (P.prod X X) X) (h : K.Hom W (P.prod X X)) :
    K.comp1 (LtG P R hPP t) (K.comp1 (E2 P R X X) h) = K.comp1 (etaR R X) (K.comp1 t h) := by
  erw [← K.assoc1, K1g]
  exact K.assoc1 _ _ _

theorem K1'g {X W : K.Obj} (t : K.Hom (P.prod X X) X) (a b : K.Hom W X) :
    K.comp1 (LtG P R hPP t) (P.pair1 (K.comp1 (etaR R X) a) (K.comp1 (etaR R X) b)) =
      K.comp1 (etaR R X) (K.comp1 t (P.pair1 a b)) := by
  erw [← E2_pair, K1ag]

theorem E2f_ag {X Y W : K.Obj} (h : K.Hom W (P.prod X Y)) :
    K.comp1 (P.fst _ _) (K.comp1 (E2 P R X Y) h) = K.comp1 (etaR R X) (K.comp1 (P.fst _ _) h) := by
  erw [← K.assoc1]; unfold E2; erw [P.fst_pair1]; exact K.assoc1 _ _ _

theorem E2s_ag {X Y W : K.Obj} (h : K.Hom W (P.prod X Y)) :
    K.comp1 (P.snd _ _) (K.comp1 (E2 P R X Y) h) = K.comp1 (etaR R Y) (K.comp1 (P.snd _ _) h) := by
  erw [← K.assoc1]; unfold E2; erw [P.snd_pair1]; exact K.assoc1 _ _ _

theorem assocG {X : K.Obj} (t : K.Hom (P.prod X X) X)
    (ht : K.comp1 t (P.pair1 (K.comp1 t (P.fst _ _)) (P.snd _ _)) =
      K.comp1 t (P.pair1 (K.comp1 (P.fst _ _) (P.fst _ _))
        (K.comp1 t (P.pair1 (K.comp1 (P.snd _ _) (P.fst _ _)) (P.snd _ _))))) :
    K.comp1 (LtG P R hPP t) (P.pair1 (K.comp1 (LtG P R hPP t) (P.fst _ _)) (P.snd _ _)) =
      K.comp1 (LtG P R hPP t) (P.pair1 (K.comp1 (P.fst _ _) (P.fst _ _))
        (K.comp1 (LtG P R hPP t) (P.pair1 (K.comp1 (P.snd _ _) (P.fst _ _)) (P.snd _ _)))) := by
  apply epi3 P R hPP (R.L_is_sheaf _)
  simp only [E3, K.assoc1, pair1_comp, fst_pair1_assoc, snd_pair1_assoc, P.fst_pair1,
    P.snd_pair1, E2f_ag, E2s_ag, K1ag, K1'g]
  rw [ht]

noncomputable def tIG : K.Hom T.term (R.L.obj T.term) := Classical.choose hTT

theorem into_LtermG (hTT : PreservesTerm2 K T R.L) {Y : K.Obj} (f g : K.Hom Y (R.L.obj T.term)) : f = g := by
  have h1 := (Classical.choose_spec hTT).1
  have e : ∀ k : K.Hom Y (R.L.obj T.term), k = K.comp1 (tIG T R hTT) (K.comp1 (T.toTerm _) k) :=
    fun k => by rw [← K.assoc1]; erw [h1]; rw [K.id1_comp1]
  rw [e f, e g, T.toTerm_uniq (K.comp1 (T.toTerm _) f)]

noncomputable def LuG {X : K.Obj} (u : K.Hom T.term X) : K.Hom T.term (R.L.obj X) :=
  K.comp1 (R.L.map1 u) (tIG T R hTT)

theorem K2g {X : K.Obj} (u : K.Hom T.term X) : LuG T R hTT u = K.comp1 (etaR R X) u := by
  unfold LuG
  rw [into_LtermG T R hTT (tIG T R hTT) (etaR R T.term)]
  exact R.η.nat1 u

theorem ulG {X : K.Obj} (t : K.Hom (P.prod X X) X) (u : K.Hom T.term X)
    (hu : K.comp1 t (P.pair1 (K.comp1 u (T.toTerm X)) (K.id1 X)) = K.id1 X) :
    K.comp1 (LtG P R hPP t) (P.pair1 (K.comp1 (LuG T R hTT u) (T.toTerm _)) (K.id1 _)) =
      K.id1 (R.L.obj X) := by
  apply R.extend1_uniq (R.L_is_sheaf X)
  show K.comp1 _ (etaR R X) = K.comp1 _ (etaR R X)
  have e1 : K.comp1 (P.pair1 (K.comp1 (LuG T R hTT u) (T.toTerm _)) (K.id1 _)) (etaR R X) =
      P.pair1 (K.comp1 (etaR R X) (K.comp1 u (T.toTerm X))) (K.comp1 (etaR R X) (K.id1 X)) := by
    rw [pair1_comp, K.assoc1, T.toTerm_uniq (K.comp1 (T.toTerm _) (etaR R X)) (T.toTerm X), K2g,
      K.assoc1, K.id1_comp1, K.comp1_id1]
  rw [K.assoc1, e1, K1'g, hu, K.comp1_id1, K.id1_comp1]

theorem urG {X : K.Obj} (t : K.Hom (P.prod X X) X) (u : K.Hom T.term X)
    (hu : K.comp1 t (P.pair1 (K.id1 X) (K.comp1 u (T.toTerm X))) = K.id1 X) :
    K.comp1 (LtG P R hPP t) (P.pair1 (K.id1 _) (K.comp1 (LuG T R hTT u) (T.toTerm _))) =
      K.id1 (R.L.obj X) := by
  apply R.extend1_uniq (R.L_is_sheaf X)
  show K.comp1 _ (etaR R X) = K.comp1 _ (etaR R X)
  have e1 : K.comp1 (P.pair1 (K.id1 _) (K.comp1 (LuG T R hTT u) (T.toTerm _))) (etaR R X) =
      P.pair1 (K.comp1 (etaR R X) (K.id1 X)) (K.comp1 (etaR R X) (K.comp1 u (T.toTerm X))) := by
    rw [pair1_comp, K.assoc1, T.toTerm_uniq (K.comp1 (T.toTerm _) (etaR R X)) (T.toTerm X), K2g,
      K.assoc1, K.id1_comp1, K.comp1_id1]
  rw [K.assoc1, e1, K1'g, hu, K.comp1_id1, K.id1_comp1]


theorem E2f {X Y : K.Obj} : K.comp1 (P.fst _ _) (E2 P R X Y) = K.comp1 (etaR R X) (P.fst X Y) :=
  P.fst_pair1 _ _

theorem E2s {X Y : K.Obj} : K.comp1 (P.snd _ _) (E2 P R X Y) = K.comp1 (etaR R Y) (P.snd X Y) :=
  P.snd_pair1 _ _

theorem MonCellT {X Y : K.Obj} (hY : R.IsSheaf Y) (t : K.Hom (P.prod X X) X)
    (tZ : K.Hom (P.prod Y Y) Y) {g1 g2 : K.Hom (R.L.obj X) Y} (β : K.TwoCell g1 g2)
    (hg1 : K.comp1 g1 (LtG P R hPP t) = K.comp1 tZ (P.pair1 (K.comp1 g1 (P.fst _ _)) (K.comp1 g1 (P.snd _ _))))
    (hg2 : K.comp1 g2 (LtG P R hPP t) = K.comp1 tZ (P.pair1 (K.comp1 g2 (P.fst _ _)) (K.comp1 g2 (P.snd _ _))))
    (T1 : HEq (K.whiskerR (K.whiskerR β (etaR R X)) t)
      (K.whiskerL tZ (pr2 P (K.whiskerR (K.whiskerR β (etaR R X)) (P.fst _ _))
        (K.whiskerR (K.whiskerR β (etaR R X)) (P.snd _ _))))) :
    HEq (K.whiskerR β (LtG P R hPP t))
      (K.whiskerL tZ (pr2 P (K.whiskerR β (P.fst _ _)) (K.whiskerR β (P.snd _ _)))) := by
  have gef : ∀ g : K.Hom (R.L.obj X) Y,
      K.comp1 (K.comp1 g (P.fst _ _)) (E2 P R X X) = K.comp1 (K.comp1 g (etaR R X)) (P.fst _ _) :=
    fun g => by rw [K.assoc1, E2f, ← K.assoc1]
  have ges : ∀ g : K.Hom (R.L.obj X) Y,
      K.comp1 (K.comp1 g (P.snd _ _)) (E2 P R X X) = K.comp1 (K.comp1 g (etaR R X)) (P.snd _ _) :=
    fun g => by rw [K.assoc1, E2s, ← K.assoc1]
  have E : castC hg1 hg2 (K.whiskerR β (LtG P R hPP t)) =
      K.whiskerL tZ (pr2 P (K.whiskerR β (P.fst _ _)) (K.whiskerR β (P.snd _ _))) := by
    apply epi2cell P R hPP hY
    apply eq_of_heq
    refine ((hwR hg1.symm hg2.symm (castC_heq _ _ _) rfl).trans ((K.whiskerR_comp1 _ _ _).symm.trans
      ((hwR rfl rfl HEq.rfl (K1g P R hPP t)).trans ((K.whiskerR_comp1 _ _ _).trans T1)))).trans ?_
    refine HEq.symm ((K.whisker_assoc _ _ _).trans ?_)
    refine (hwL rfl (pair1_comp P _ _ _) (pair1_comp P _ _ _) (pr2_whiskerR P _ _ _)).trans ?_
    refine hwL rfl ((congrArg₂ P.pair1 (gef g1) (ges g1))) ((congrArg₂ P.pair1 (gef g2) (ges g2))) ?_
    exact hpr2 P (gef g1) (gef g2) (ges g1) (ges g2)
      ((K.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (E2f P R)).trans (K.whiskerR_comp1 _ _ _)))
      ((K.whiskerR_comp1 _ _ _).symm.trans ((hwR rfl rfl HEq.rfl (E2s P R)).trans (K.whiskerR_comp1 _ _ _)))
  exact (castC_heq hg1 hg2 _).symm.trans (heq_of_eq E)

theorem MonCellU {X Y : K.Obj} (u : K.Hom T.term X) (uZ : K.Hom T.term Y)
    {g1 g2 : K.Hom (R.L.obj X) Y} (β : K.TwoCell g1 g2)
    (U1 : HEq (K.whiskerR (K.whiskerR β (etaR R X)) u) (K.id2 uZ)) :
    HEq (K.whiskerR β (LuG T R hTT u)) (K.id2 uZ) :=
  (hwR rfl rfl HEq.rfl (K2g T R hTT u)).trans ((K.whiskerR_comp1 _ _ _).trans U1)

end gen3b

section p3
variable {S : GrothendieckSite}

abbrev PB (S : GrothendieckSite) := pshvBinProd S.base Cat2 cat2BinProd
abbrev TB (S : GrothendieckSite) := pshvTerm S.base Cat2 cat2Terminal
abbrev KB (S : GrothendieckSite) := PshvTwoCat S.base Cat2

def tens (F : Pshv2Obj S.base MonCat2) :
    Pshv2Hom ((PB S).prod (forgetMonPshv S.base F) (forgetMonPshv S.base F))
      (forgetMonPshv S.base F) where
  app U :=
    { obj := fun p => (F.obj U).tensorObj p.1 p.2
      map := fun f => (F.obj U).tensorHom f.1 f.2
      map_id := fun p => (F.obj U).tensor_id p.1 p.2
      map_comp := fun g f => (F.obj U).tensor_comp g.1 f.1 g.2 f.2 }
  nat f := catFunctor_ext (fun p => (F.map f).preserves_tensor_obj p.1 p.2)
    (fun u => (F.map f).preserves_tensor_hom u.1 u.2)

def un (F : Pshv2Obj S.base MonCat2) :
    Pshv2Hom (TB S).term (forgetMonPshv S.base F) where
  app U :=
    { obj := fun _ => (F.obj U).unit
      map := fun _ => (F.obj U).cat.id _
      map_id := fun _ => rfl
      map_comp := fun _ _ => ((F.obj U).cat.id_comp _).symm }
  nat f := catFunctor_ext (fun _ => (F.map f).preserves_unit)
    (fun _ => (heq_of_eq ((F.map f).toFunctor.map_id _)).trans (hidC _ (F.map f).preserves_unit))

def fH {F F' : Pshv2Obj S.base MonCat2} (φ : Pshv2Hom F F') :
    Pshv2Hom (forgetMonPshv S.base F) (forgetMonPshv S.base F') where
  app U := (φ.app U).toFunctor
  nat f := congrArg StrictMonFunctor.toFunctor (φ.nat f)

theorem smnt_toNT_heq {C D : StrictMonCat} {F1 G1 F2 G2 : StrictMonFunctor C D} (e1 : F1 = F2)
    (e2 : G1 = G2) {x : StrictMonNatTrans F1 G1} {y : StrictMonNatTrans F2 G2} (h : HEq x y) :
    HEq x.toNatTrans y.toNatTrans := by
  subst e1; subst e2; obtain rfl := eq_of_heq h; rfl

theorem smnt_hext_toNT {C D : StrictMonCat} {F1 G1 F2 G2 : StrictMonFunctor C D} (e1 : F1 = F2)
    (e2 : G1 = G2) {x : StrictMonNatTrans F1 G1} {y : StrictMonNatTrans F2 G2}
    (h : HEq x.toNatTrans y.toNatTrans) : HEq x y := by
  subst e1; subst e2
  cases x; cases y; obtain rfl := eq_of_heq h; rfl

def fC {F F' : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F F'} (σ : Pshv2Cell φ ψ) :
    Pshv2Cell (fH φ) (fH ψ) where
  app U := (σ.app U).toNatTrans
  nat f := smnt_toNT_heq (φ.nat f) (ψ.nat f) (σ.nat f)

variable (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
  (hTT : PreservesTerm2 (KB S) (TB S) R.L)

end p3

section p3c
variable {S : GrothendieckSite}
theorem Gassoc (F : Pshv2Obj S.base MonCat2) :
    (KB S).comp1 (tens F) ((PB S).pair1 ((KB S).comp1 (tens F) ((PB S).fst _ _)) ((PB S).snd _ _)) =
    (KB S).comp1 (tens F) ((PB S).pair1 ((KB S).comp1 ((PB S).fst _ _) ((PB S).fst _ _))
      ((KB S).comp1 (tens F) ((PB S).pair1 ((KB S).comp1 ((PB S).snd _ _) ((PB S).fst _ _))
        ((PB S).snd _ _)))) :=
  pshvHom_ext fun U => catFunctor_ext (fun p => (F.obj U).tensor_assoc_obj p.1.1 p.1.2 p.2)
    (fun u => (F.obj U).tensor_assoc_hom u.1.1 u.1.2 u.2)

theorem Gul (F : Pshv2Obj S.base MonCat2) :
    (KB S).comp1 (tens F) ((PB S).pair1 ((KB S).comp1 (un F) ((TB S).toTerm _))
      ((KB S).id1 (forgetMonPshv S.base F))) = (KB S).id1 _ :=
  pshvHom_ext fun U => catFunctor_ext (fun a => (F.obj U).tensor_unit_left_obj a)
    (fun f => (F.obj U).tensor_unit_left_hom f)

theorem Gur (F : Pshv2Obj S.base MonCat2) :
    (KB S).comp1 (tens F) ((PB S).pair1 ((KB S).id1 (forgetMonPshv S.base F))
      ((KB S).comp1 (un F) ((TB S).toTerm _))) = (KB S).id1 _ :=
  pshvHom_ext fun U => catFunctor_ext (fun a => (F.obj U).tensor_unit_right_obj a)
    (fun f => (F.obj U).tensor_unit_right_hom f)


noncomputable abbrev LtF (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (F : Pshv2Obj S.base MonCat2) := LtG (PB S) R hPP (tens F)
noncomputable abbrev LuF (R : ReflectiveSubTwoCat (KB S)) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) := LuG (TB S) R hTT (un F)


noncomputable def monLG (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) (U : S.base.Obj) : StrictMonCat where
  cat := (R.L.obj (forgetMonPshv S.base F)).obj U
  tensorObj a b := ((LtF R hPP F).app U).obj (a, b)
  tensorHom f g := ((LtF R hPP F).app U).map (f, g)
  unit := ((LuF R hTT F).app U).obj ()
  tensor_id a b := ((LtF R hPP F).app U).map_id (a, b)
  tensor_comp := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} g₁ f₁ g₂ f₂ =>
    ((LtF R hPP F).app U).map_comp (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (Z := (Z₁, Z₂)) (g₁, g₂) (f₁, f₂)
  tensor_assoc_obj a b c :=
    fobj_eq (congrArg (fun φ : Pshv2Hom _ _ => φ.app U) (assocG (PB S) R hPP (tens F) (Gassoc F))) ((a, b), c)
  tensor_assoc_hom := fun {X₁ Y₁ X₂ Y₂ X₃ Y₃} f₁ f₂ f₃ =>
    fheq_map (a := ((X₁, X₂), X₃)) (b := ((Y₁, Y₂), Y₃))
      (congrArg (fun φ : Pshv2Hom _ _ => φ.app U) (assocG (PB S) R hPP (tens F) (Gassoc F))) ((f₁, f₂), f₃)
  tensor_unit_left_obj a :=
    fobj_eq (congrArg (fun φ : Pshv2Hom _ _ => φ.app U) (ulG (PB S) (TB S) R hPP hTT (tens F) (un F) (Gul F))) a
  tensor_unit_left_hom := fun {X Y} f => by
    have h1 := fheq_map (a := X) (b := Y) (congrArg (fun φ : Pshv2Hom _ _ => φ.app U)
      (ulG (PB S) (TB S) R hPP hTT (tens F) (un F) (Gul F))) f
    have h2 : ((LuF R hTT F).app U).map (X := ()) (Y := ()) () =
        ((R.L.obj (forgetMonPshv S.base F)).obj U).id (((LuF R hTT F).app U).obj ()) :=
      ((LuF R hTT F).app U).map_id ()
    refine HEq.trans ?_ h1
    show HEq (((LtF R hPP F).app U).map (X := (((LuF R hTT F).app U).obj (), X)) (Y := (((LuF R hTT F).app U).obj (), Y)) (((R.L.obj (forgetMonPshv S.base F)).obj U).id _, f))
      (((LtF R hPP F).app U).map (X := (((LuF R hTT F).app U).obj (), X)) (Y := (((LuF R hTT F).app U).obj (), Y)) (((LuF R hTT F).app U).map (X := ()) (Y := ()) (), f))
    rw [h2]
  tensor_unit_right_obj a :=
    fobj_eq (congrArg (fun φ : Pshv2Hom _ _ => φ.app U)
      (urG (PB S) (TB S) R hPP hTT (tens F) (un F) (Gur F))) a
  tensor_unit_right_hom := fun {X Y} f => by
    have h1 := fheq_map (a := X) (b := Y) (congrArg (fun φ : Pshv2Hom _ _ => φ.app U)
      (urG (PB S) (TB S) R hPP hTT (tens F) (un F) (Gur F))) f
    have h2 : ((LuF R hTT F).app U).map (X := ()) (Y := ()) () =
        ((R.L.obj (forgetMonPshv S.base F)).obj U).id (((LuF R hTT F).app U).obj ()) :=
      ((LuF R hTT F).app U).map_id ()
    refine HEq.trans ?_ h1
    show HEq (((LtF R hPP F).app U).map (X := (X, ((LuF R hTT F).app U).obj ())) (Y := (Y, ((LuF R hTT F).app U).obj ())) (f, ((R.L.obj (forgetMonPshv S.base F)).obj U).id _))
      (((LtF R hPP F).app U).map (X := (X, ((LuF R hTT F).app U).obj ())) (Y := (Y, ((LuF R hTT F).app U).obj ())) (f, ((LuF R hTT F).app U).map (X := ()) (Y := ()) ()))
    rw [h2]

noncomputable def monRes (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) {U V : S.base.Obj} (f : S.base.Hom V U) :
    StrictMonFunctor (monLG R hPP hTT F U) (monLG R hPP hTT F V) where
  toFunctor := (R.L.obj (forgetMonPshv S.base F)).map f
  preserves_unit := fobj_eq ((LuF R hTT F).nat f) ()
  preserves_tensor_obj a b := fobj_eq ((LtF R hPP F).nat f) (a, b)
  preserves_tensor_hom := fun {X₁ Y₁ X₂ Y₂} f₁ f₂ =>
    fheq_map (a := (X₁, X₂)) (b := (Y₁, Y₂)) ((LtF R hPP F).nat f) (f₁, f₂)

noncomputable def Lmon (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) : Pshv2Obj S.base MonCat2 where
  obj := monLG R hPP hTT F
  map := fun f => monRes R hPP hTT F f
  map_id := fun U => smf_ext ((R.L.obj (forgetMonPshv S.base F)).map_id U)
  map_comp := fun g f => smf_ext ((R.L.obj (forgetMonPshv S.base F)).map_comp g f)

theorem forget_Lmon (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) :
    forgetMonPshv S.base (Lmon R hPP hTT F) = R.L.obj (forgetMonPshv S.base F) := rfl

theorem tens_Lmon (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) : tens (Lmon R hPP hTT F) = LtF R hPP F := rfl

theorem un_Lmon (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L) (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) : un (Lmon R hPP hTT F) = LuF R hTT F :=
  pshvHom_ext fun U => catFunctor_ext (fun _ => rfl)
    (fun _ => heq_of_eq (((LuF R hTT F).app U).map_id ()).symm)

end p3c

section gen3c
variable {K : TwoCat} (P : HasBinaryProducts2 K) (T : HasTerminal2 K) (R : ReflectiveSubTwoCat K)
  (hPP : PreservesBinProd2 K P R.L) (hTT : PreservesTerm2 K T R.L)

theorem LtG_nat {X Y : K.Obj} (t : K.Hom (P.prod X X) X) (tY : K.Hom (P.prod Y Y) Y) (h : K.Hom X Y)
    (hh : K.comp1 h t = K.comp1 tY (P.pair1 (K.comp1 h (P.fst _ _)) (K.comp1 h (P.snd _ _)))) :
    K.comp1 (R.L.map1 h) (LtG P R hPP t) = K.comp1 (LtG P R hPP tY)
      (P.pair1 (K.comp1 (R.L.map1 h) (P.fst _ _)) (K.comp1 (R.L.map1 h) (P.snd _ _))) := by
  apply epi1 P R hPP (R.L_is_sheaf Y)
  have nh : K.comp1 (R.L.map1 h) (etaR R X) = K.comp1 (etaR R Y) h := R.η.nat1 h
  have nh' : ∀ {W : K.Obj} (k : K.Hom W X), K.comp1 (R.L.map1 h) (K.comp1 (etaR R X) k) =
      K.comp1 (etaR R Y) (K.comp1 h k) := fun k => by rw [← K.assoc1, nh, K.assoc1]
  simp only [K.assoc1, K1g, nh', hh, pair1_comp, E2f, E2s, K1'g]

theorem LuG_nat {X Y : K.Obj} (u : K.Hom T.term X) (uY : K.Hom T.term Y) (h : K.Hom X Y)
    (hu : K.comp1 h u = uY) :
    K.comp1 (R.L.map1 h) (LuG T R hTT u) = LuG T R hTT uY := by
  have nh : K.comp1 (R.L.map1 h) (etaR R X) = K.comp1 (etaR R Y) h := R.η.nat1 h
  rw [K2g, K2g, ← K.assoc1, nh, K.assoc1, hu]

theorem extT {X Y : K.Obj} (hY : R.IsSheaf Y) (t : K.Hom (P.prod X X) X) (tY : K.Hom (P.prod Y Y) Y)
    (f : K.Hom X Y)
    (hf : K.comp1 f t = K.comp1 tY (P.pair1 (K.comp1 f (P.fst _ _)) (K.comp1 f (P.snd _ _)))) :
    K.comp1 (R.extend1 hY f) (LtG P R hPP t) = K.comp1 tY
      (P.pair1 (K.comp1 (R.extend1 hY f) (P.fst _ _)) (K.comp1 (R.extend1 hY f) (P.snd _ _))) := by
  apply epi1 P R hPP hY
  have ec : K.comp1 (R.extend1 hY f) (etaR R X) = f := R.extend1_comp hY f
  have ec' : ∀ {W : K.Obj} (k : K.Hom W X), K.comp1 (R.extend1 hY f) (K.comp1 (etaR R X) k) =
      K.comp1 f k := fun k => by rw [← K.assoc1, ec]
  simp only [K.assoc1, K1g, ec', hf, pair1_comp, E2f, E2s]

theorem extU {X Y : K.Obj} (hY : R.IsSheaf Y) (u : K.Hom T.term X) (uY : K.Hom T.term Y)
    (f : K.Hom X Y) (hf : K.comp1 f u = uY) :
    K.comp1 (R.extend1 hY f) (LuG T R hTT u) = uY := by
  have ec : K.comp1 (R.extend1 hY f) (etaR R X) = f := R.extend1_comp hY f
  rw [K2g, ← K.assoc1, ec, hf]

theorem T1L {X Y : K.Obj} (t : K.Hom (P.prod X X) X) (tY : K.Hom (P.prod Y Y) Y) {h1 h2 : K.Hom X Y}
    (ht1 : K.comp1 h1 t = K.comp1 tY (P.pair1 (K.comp1 h1 (P.fst _ _)) (K.comp1 h1 (P.snd _ _))))
    (ht2 : K.comp1 h2 t = K.comp1 tY (P.pair1 (K.comp1 h2 (P.fst _ _)) (K.comp1 h2 (P.snd _ _))))
    (σ : K.TwoCell h1 h2)
    (hσ : HEq (K.whiskerR σ t) (K.whiskerL tY (pr2 P (K.whiskerR σ (P.fst X X)) (K.whiskerR σ (P.snd X X)))))
    {k1 k2 : K.Hom X (R.L.obj Y)} (e1 : k1 = K.comp1 (etaR R Y) h1) (e2 : k2 = K.comp1 (etaR R Y) h2)
    (γ : K.TwoCell k1 k2) (hγ : HEq γ (K.whiskerL (etaR R Y) σ)) :
    HEq (K.whiskerR γ t) (K.whiskerL (LtG P R hPP tY)
      (pr2 P (K.whiskerR γ (P.fst X X)) (K.whiskerR γ (P.snd X X)))) := by
  subst e1; subst e2; obtain rfl := eq_of_heq hγ
  have eA : ∀ h : K.Hom X Y, K.comp1 (E2 P R Y Y) (P.pair1 (K.comp1 h (P.fst X X)) (K.comp1 h (P.snd X X))) =
      P.pair1 (K.comp1 (etaR R Y) (K.comp1 h (P.fst X X))) (K.comp1 (etaR R Y) (K.comp1 h (P.snd X X))) :=
    fun h => E2_pair P R _ _
  have eB : ∀ h : K.Hom X Y, P.pair1 (K.comp1 (etaR R Y) (K.comp1 h (P.fst X X))) (K.comp1 (etaR R Y) (K.comp1 h (P.snd X X))) =
      P.pair1 (K.comp1 (K.comp1 (etaR R Y) h) (P.fst X X)) (K.comp1 (K.comp1 (etaR R Y) h) (P.snd X X)) :=
    fun h => by rw [K.assoc1, K.assoc1]
  refine (K.whisker_assoc _ _ _).trans ?_
  refine (hwL rfl ht1 ht2 hσ).trans ?_
  refine (K.whiskerL_comp1 _ _ _).symm.trans ?_
  refine (hwL (K1g P R hPP tY).symm rfl rfl HEq.rfl).trans ?_
  refine (K.whiskerL_comp1 _ _ _).trans ?_
  refine hwL rfl ((eA h1).trans (eB h1)) ((eA h2).trans (eB h2)) ?_
  refine (wL_pr2 P (etaR R Y) (etaR R Y) _ _).trans ?_
  exact hpr2 P (K.assoc1 _ _ _).symm (K.assoc1 _ _ _).symm (K.assoc1 _ _ _).symm (K.assoc1 _ _ _).symm
    (K.whisker_assoc _ _ _).symm (K.whisker_assoc _ _ _).symm

theorem U1L {X Y : K.Obj} (u : K.Hom T.term X) (uY : K.Hom T.term Y) {h1 h2 : K.Hom X Y}
    (hu1 : K.comp1 h1 u = uY) (hu2 : K.comp1 h2 u = uY) (σ : K.TwoCell h1 h2)
    (hσ : HEq (K.whiskerR σ u) (K.id2 uY))
    {k1 k2 : K.Hom X (R.L.obj Y)} (e1 : k1 = K.comp1 (etaR R Y) h1) (e2 : k2 = K.comp1 (etaR R Y) h2)
    (γ : K.TwoCell k1 k2) (hγ : HEq γ (K.whiskerL (etaR R Y) σ)) :
    HEq (K.whiskerR γ u) (K.id2 (LuG T R hTT uY)) := by
  subst e1; subst e2; obtain rfl := eq_of_heq hγ
  refine (K.whisker_assoc _ _ _).trans ?_
  refine (hwL rfl hu1 hu2 hσ).trans ?_
  rw [K.whiskerL_id2]; exact hid2 (K2g T R hTT uY).symm

end gen3c

section p3d
variable {S : GrothendieckSite}

theorem tensH {F G : Pshv2Obj S.base MonCat2} (φ : Pshv2Hom F G) :
    (KB S).comp1 (fH φ) (tens F) = (KB S).comp1 (tens G) ((PB S).pair1
      ((KB S).comp1 (fH φ) ((PB S).fst _ _)) ((KB S).comp1 (fH φ) ((PB S).snd _ _))) :=
  pshvHom_ext fun U => catFunctor_ext (fun p => (φ.app U).preserves_tensor_obj p.1 p.2)
    (fun u => (φ.app U).preserves_tensor_hom u.1 u.2)

theorem unH {F G : Pshv2Obj S.base MonCat2} (φ : Pshv2Hom F G) :
    (KB S).comp1 (fH φ) (un F) = un G :=
  pshvHom_ext fun U => catFunctor_ext (fun _ => (φ.app U).preserves_unit)
    (fun _ => (heq_of_eq ((φ.app U).toFunctor.map_id _)).trans (hidC _ (φ.app U).preserves_unit))

def mkH {F G : Pshv2Obj S.base MonCat2}
    (h : Pshv2Hom (forgetMonPshv S.base F) (forgetMonPshv S.base G))
    (hT : (KB S).comp1 h (tens F) = (KB S).comp1 (tens G) ((PB S).pair1
      ((KB S).comp1 h ((PB S).fst _ _)) ((KB S).comp1 h ((PB S).snd _ _))))
    (hU : (KB S).comp1 h (un F) = un G) : Pshv2Hom F G where
  app U :=
    { toFunctor := h.app U
      preserves_unit := fobj_eq (congrArg (fun k : Pshv2Hom _ _ => k.app U) hU) ()
      preserves_tensor_obj := fun a b => fobj_eq (congrArg (fun k : Pshv2Hom _ _ => k.app U) hT) (a, b)
      preserves_tensor_hom := fun {X₁ Y₁ X₂ Y₂} f₁ f₂ =>
        fheq_map (a := (X₁, X₂)) (b := (Y₁, Y₂)) (congrArg (fun k : Pshv2Hom _ _ => k.app U) hT) (f₁, f₂) }
  nat f := smf_ext (h.nat f)

theorem mh_ext {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G} (h : fH φ = fH ψ) : φ = ψ :=
  pshvHom_ext fun U => smf_ext (congrArg (fun k : Pshv2Hom _ _ => k.app U) h)

theorem cnt_app_heq {C D : SmallCat} {F1 G1 F2 G2 : CatFunctor C D} (e1 : F1 = F2) (e2 : G1 = G2)
    {x : CatNatTrans F1 G1} {y : CatNatTrans F2 G2} (h : HEq x y) (t : C.Obj) :
    HEq (x.app t) (y.app t) := by
  subst e1; subst e2; obtain rfl := eq_of_heq h; rfl

theorem cnt_hext {C D : SmallCat} {F1 G1 F2 G2 : CatFunctor C D} (e1 : F1 = F2) (e2 : G1 = G2)
    {x : CatNatTrans F1 G1} {y : CatNatTrans F2 G2} (h : ∀ t, HEq (x.app t) (y.app t)) : HEq x y := by
  subst e1; subst e2
  cases x with | mk a1 _ =>
  cases y with | mk a2 _ =>
  obtain rfl : a1 = a2 := funext fun t => eq_of_heq (h t)
  rfl

theorem pcell_app_heq {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A} {a1 b1 a2 b2 : Pshv2Hom F G}
    (e1 : a1 = a2) (e2 : b1 = b2) {x : Pshv2Cell a1 b1} {y : Pshv2Cell a2 b2} (h : HEq x y)
    (U : X.Obj) : HEq (x.app U) (y.app U) := by
  subst e1; subst e2; obtain rfl := eq_of_heq h; rfl

theorem cellT {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G} (α : Pshv2Cell φ ψ) :
    HEq ((KB S).whiskerR (fC α) (tens F)) ((KB S).whiskerL (tens G)
      (pr2 (PB S) ((KB S).whiskerR (fC α) ((PB S).fst _ _)) ((KB S).whiskerR (fC α) ((PB S).snd _ _)))) :=
  pcell_hext (tensH φ) (tensH ψ) fun U =>
    cnt_hext (congrArg (fun k : Pshv2Hom _ _ => k.app U) (tensH φ))
      (congrArg (fun k : Pshv2Hom _ _ => k.app U) (tensH ψ)) fun p => (α.app U).tensor_app p.1 p.2

theorem cellU {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G} (α : Pshv2Cell φ ψ) :
    HEq ((KB S).whiskerR (fC α) (un F)) ((KB S).id2 (un G)) :=
  pcell_hext (unH φ) (unH ψ) fun U =>
    cnt_hext (congrArg (fun k : Pshv2Hom _ _ => k.app U) (unH φ))
      (congrArg (fun k : Pshv2Hom _ _ => k.app U) (unH ψ)) fun _ => (α.app U).unit_app

def mkC {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G} (σ : Pshv2Cell (fH φ) (fH ψ))
    (hT : HEq ((KB S).whiskerR σ (tens F)) ((KB S).whiskerL (tens G)
      (pr2 (PB S) ((KB S).whiskerR σ ((PB S).fst _ _)) ((KB S).whiskerR σ ((PB S).snd _ _)))))
    (hU : HEq ((KB S).whiskerR σ (un F)) ((KB S).id2 (un G))) : Pshv2Cell φ ψ where
  app U :=
    { toNatTrans := σ.app U
      unit_app := cnt_app_heq (congrArg (fun k : Pshv2Hom _ _ => k.app U) (unH φ))
        (congrArg (fun k : Pshv2Hom _ _ => k.app U) (unH ψ)) (pcell_app_heq (unH φ) (unH ψ) hU U) ()
      tensor_app := fun a b => cnt_app_heq (congrArg (fun k : Pshv2Hom _ _ => k.app U) (tensH φ))
        (congrArg (fun k : Pshv2Hom _ _ => k.app U) (tensH ψ)) (pcell_app_heq (tensH φ) (tensH ψ) hT U) (a, b) }
  nat f := smnt_hext_toNT (φ.nat f) (ψ.nat f) (σ.nat f)

theorem mc_ext {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G} {σ τ : Pshv2Cell φ ψ}
    (h : fC σ = fC τ) : σ = τ :=
  pcell_ext fun U => smnt_ext fun t => congrArg (fun c : Pshv2Cell (fH φ) (fH ψ) => CatNatTrans.app (c.app U) t) h

theorem mc_hext {F G : Pshv2Obj S.base MonCat2} {φ1 ψ1 φ2 ψ2 : Pshv2Hom F G} (e1 : φ1 = φ2)
    (e2 : ψ1 = ψ2) {σ : Pshv2Cell φ1 ψ1} {τ : Pshv2Cell φ2 ψ2} (h : HEq (fC σ) (fC τ)) : HEq σ τ := by
  subst e1; subst e2; exact heq_of_eq (mc_ext (eq_of_heq h))

end p3d

section p3e
variable {S : GrothendieckSite}

noncomputable def LmM1 (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) {F G : Pshv2Obj S.base MonCat2} (φ : Pshv2Hom F G) :
    Pshv2Hom (Lmon R hPP hTT F) (Lmon R hPP hTT G) :=
  mkH (R.L.map1 (fH φ)) (LtG_nat (PB S) R hPP (tens F) (tens G) (fH φ) (tensH φ))
    (by rw [un_Lmon R hPP hTT F, un_Lmon R hPP hTT G]; exact LuG_nat (TB S) R hTT (un F) (un G) (fH φ) (unH φ))

noncomputable def LmM2 (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) {F G : Pshv2Obj S.base MonCat2} {φ ψ : Pshv2Hom F G}
    (σ : Pshv2Cell φ ψ) : Pshv2Cell (LmM1 R hPP hTT φ) (LmM1 R hPP hTT ψ) :=
  mkC (R.L.map2 (fC σ))
    (MonCellT (PB S) R hPP (R.L_is_sheaf _) (tens F) (LtG (PB S) R hPP (tens G)) (R.L.map2 (fC σ))
      (LtG_nat (PB S) R hPP (tens F) (tens G) (fH φ) (tensH φ))
      (LtG_nat (PB S) R hPP (tens F) (tens G) (fH ψ) (tensH ψ))
      (T1L (PB S) R hPP (tens F) (tens G) (tensH φ) (tensH ψ) (fC σ) (cellT σ)
        (R.η.nat1 (fH φ)) (R.η.nat1 (fH ψ)) _ (R.η.nat2 (fC σ))))
    ((hwR rfl rfl HEq.rfl (un_Lmon R hPP hTT F)).trans
      ((MonCellU (TB S) R hTT (un F) (LuG (TB S) R hTT (un G)) (R.L.map2 (fC σ))
        (U1L (TB S) R hTT (un F) (un G) (unH φ) (unH ψ) (fC σ) (cellU σ)
          (R.η.nat1 (fH φ)) (R.η.nat1 (fH ψ)) _ (R.η.nat2 (fC σ)))).trans
        (hid2 (un_Lmon R hPP hTT G).symm)))

theorem LmM1_comp (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) {F G H : Pshv2Obj S.base MonCat2} (g : Pshv2Hom G H)
    (f : Pshv2Hom F G) : LmM1 R hPP hTT ((PshvTwoCat S.base MonCat2).comp1 g f) =
      (PshvTwoCat S.base MonCat2).comp1 (LmM1 R hPP hTT g) (LmM1 R hPP hTT f) :=
  mh_ext (R.L.map1_comp (fH g) (fH f))

noncomputable def LmF (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) :
    TwoFunctor (PshvTwoCat S.base MonCat2) (PshvTwoCat S.base MonCat2) where
  obj := Lmon R hPP hTT
  map1 := LmM1 R hPP hTT
  map2 := LmM2 R hPP hTT
  map1_id := fun F => mh_ext (R.L.map1_id (forgetMonPshv S.base F))
  map1_comp := fun g f => LmM1_comp R hPP hTT g f
  map2_id := fun f => mc_ext (R.L.map2_id (fH f))
  map2_vcomp := fun β α => mc_ext (R.L.map2_vcomp (fC β) (fC α))
  map2_whiskerL := fun {_ _ _} g {_ _} α => mc_hext (LmM1_comp R hPP hTT _ _)
    (LmM1_comp R hPP hTT _ _) (R.L.map2_whiskerL (fH g) (fC α))
  map2_whiskerR := fun {_ _ _ _ _} β f => mc_hext (LmM1_comp R hPP hTT _ _)
    (LmM1_comp R hPP hTT _ _) (R.L.map2_whiskerR (fC β) (fH f))

noncomputable def etM (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) (F : Pshv2Obj S.base MonCat2) :
    Pshv2Hom F (Lmon R hPP hTT F) :=
  mkH (etaR R (forgetMonPshv S.base F)) (K1g (PB S) R hPP (tens F)).symm
    ((K2g (TB S) R hTT (un F)).symm.trans (un_Lmon R hPP hTT F).symm)

theorem etM_nat (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) {F G : Pshv2Obj S.base MonCat2} (f : Pshv2Hom F G) :
    (PshvTwoCat S.base MonCat2).comp1 (LmM1 R hPP hTT f) (etM R hPP hTT F) =
      (PshvTwoCat S.base MonCat2).comp1 (etM R hPP hTT G) f :=
  mh_ext (R.η.nat1 (fH f))

noncomputable def etMT (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) :
    TwoNatTrans (idTwoFunctor (PshvTwoCat S.base MonCat2)) (LmF R hPP hTT) where
  app := etM R hPP hTT
  nat1 := fun f => etM_nat R hPP hTT f
  nat2 := fun α => mc_hext (etM_nat R hPP hTT _) (etM_nat R hPP hTT _) (R.η.nat2 (fC α))

noncomputable def Rmon (R : ReflectiveSubTwoCat (KB S)) (hPP : PreservesBinProd2 (KB S) (PB S) R.L)
    (hTT : PreservesTerm2 (KB S) (TB S) R.L) : ReflectiveSubTwoCat (PshvTwoCat S.base MonCat2) where
  IsSheaf F := R.IsSheaf (forgetMonPshv S.base F)
  L := LmF R hPP hTT
  η := etMT R hPP hTT
  L_is_sheaf F := R.L_is_sheaf (forgetMonPshv S.base F)
  extend1 := fun {X Y} hY f => mkH (R.extend1 hY (fH f))
    (extT (PB S) R hPP hY (tens X) (tens Y) (fH f) (tensH f))
    ((congrArg ((KB S).comp1 (R.extend1 hY (fH f))) (un_Lmon R hPP hTT X)).trans
      (extU (TB S) R hTT hY (un X) (un Y) (fH f) (unH f)))
  extend1_comp := fun {_ _} hY f => mh_ext (R.extend1_comp hY (fH f))
  extend1_uniq := fun {_ _} hY g1 g2 h => mh_ext (R.extend1_uniq hY (fH g1) (fH g2) (congrArg fH h))
  extend2 := fun {X Y} hY {g1 g2} α => mkC (R.extend2 (g₁ := fH g1) (g₂ := fH g2) hY (fC α))
    (MonCellT (PB S) R hPP hY (tens X) (tens Y) (R.extend2 (g₁ := fH g1) (g₂ := fH g2) hY (fC α)) (tensH g1) (tensH g2)
      (by
        have e : (KB S).whiskerR (R.extend2 (g₁ := fH g1) (g₂ := fH g2) hY (fC α)) (etaR R _) = fC α := R.extend2_whisker (g₁ := fH g1) (g₂ := fH g2) hY (fC α)
        rw [e]; exact cellT α))
    ((hwR rfl rfl HEq.rfl (un_Lmon R hPP hTT X)).trans
      (MonCellU (TB S) R hTT (un X) (un Y) (R.extend2 (g₁ := fH g1) (g₂ := fH g2) hY (fC α))
        (by
          have e : (KB S).whiskerR (R.extend2 (g₁ := fH g1) (g₂ := fH g2) hY (fC α)) (etaR R _) = fC α := R.extend2_whisker (g₁ := fH g1) (g₂ := fH g2) hY (fC α)
          rw [e]; exact cellU α)))
  extend2_whisker := fun {_ _} hY {g1 g2} α => mc_ext (R.extend2_whisker (g₁ := fH g1) (g₂ := fH g2) hY (fC α))
  extend2_uniq := fun {_ _} hY {_ _} β1 β2 h => mc_ext (R.extend2_uniq hY (fC β1) (fC β2) (congrArg fC h))

theorem part3 : ∀ (S : GrothendieckSite) (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2)),
      (∀ F, R.IsSheaf F ↔ IsCatTwoSheaf S F) →
      PreservesBinProd2 (PshvTwoCat S.base Cat2) (pshvBinProd S.base Cat2 cat2BinProd) R.L →
      PreservesTerm2 (PshvTwoCat S.base Cat2) (pshvTerm S.base Cat2 cat2Terminal) R.L →
      ∃ R_mon : ReflectiveSubTwoCat (PshvTwoCat S.base MonCat2),
        (∀ F, R_mon.IsSheaf F ↔ IsMonTwoSheaf S F) ∧
        (∀ F, forgetMonPshv S.base (R_mon.L.obj F) = R.L.obj (forgetMonPshv S.base F)) :=
  fun S R hR hPP hTT => ⟨Rmon R hPP hTT, fun F => (hR _).trans (part2 S F).symm, fun _ => rfl⟩

end p3e

end OMA.X245484

theorem OMA.solution : type_of% @OMA.S_mo_245484.main :=
  ⟨OMA.X245484.part1, OMA.X245484.part2, OMA.X245484.part3, OMA.X245484.part4,
    OMA.X245484.part5, OMA.X245484.part6⟩
