import OMAStatements.S_mo_474549

namespace OMA_mo_474549_Proof

open OMA.S_mo_474549

universe u

-- ============================================================================
-- Section 1: HEq & Extensionality Toolkit
-- ============================================================================

private theorem comp1_heq {C : Strict2Cat.{u}} {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : C.Hom Y Z} {g' : C.Hom Y' Z'} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (C.comp1 g f) (C.comp1 g' f') := by
  subst hX; subst hY; subst hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl

private theorem id2_heq_obj {C : Strict2Cat.{u}} {x1 x2 y1 y2 : C.Obj}
    (hx : x1 = x2) (hy : y1 = y2) {f1 : C.Hom x1 y1} {f2 : C.Hom x2 y2}
    (hf : HEq f1 f2) : HEq (C.id2 f1) (C.id2 f2) := by
  subst hx; subst hy; cases eq_of_heq hf; rfl

private theorem id2_heq {C : Strict2Cat.{u}} {X Y : C.Obj} {f f' : C.Hom X Y}
    (h : f = f') : HEq (C.id2 f) (C.id2 f') := by
  subst h; rfl

private theorem id2_heq' {C : Strict2Cat.{u}} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (hf : HEq f f') : HEq (C.id2 f) (C.id2 f') := by
  subst hX; subst hY; cases eq_of_heq hf; rfl

private theorem vcomp_heq {C : Strict2Cat.{u}} {X Y : C.Obj}
    {f f' g g' h h' : C.Hom X Y}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {β : C.Cell g h} {β' : C.Cell g' h'} {α : C.Cell f g} {α' : C.Cell f' g'}
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (C.vcomp β α) (C.vcomp β' α') := by
  subst hf; subst hg; subst hh; cases eq_of_heq hβ; cases eq_of_heq hα; rfl

private theorem hcomp_heq {C : Strict2Cat.{u}} {X Y Z : C.Obj}
    {g1 g1' g2 g2' : C.Hom Y Z} {f1 f1' f2 f2' : C.Hom X Y}
    (hg1 : g1 = g2) (hg1' : g1' = g2') (hf1 : f1 = f2) (hf1' : f1' = f2')
    {β1 : C.Cell g1 g1'} {β2 : C.Cell g2 g2'} {α1 : C.Cell f1 f1'} {α2 : C.Cell f2 f2'}
    (hβ : HEq β1 β2) (hα : HEq α1 α2) :
    HEq (C.hcomp β1 α1) (C.hcomp β2 α2) := by
  subst hg1; subst hg1'; subst hf1; subst hf1'; cases eq_of_heq hβ; cases eq_of_heq hα; rfl

private theorem hcomp_heq_obj {C : Strict2Cat.{u}} {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g1 g1' : C.Hom Y Z} {g2 g2' : C.Hom Y' Z'}
    {f1 f1' : C.Hom X Y} {f2 f2' : C.Hom X' Y'}
    (hg1 : HEq g1 g2) (hg1' : HEq g1' g2') (hf1 : HEq f1 f2) (hf1' : HEq f1' f2')
    {β1 : C.Cell g1 g1'} {β2 : C.Cell g2 g2'} {α1 : C.Cell f1 f1'} {α2 : C.Cell f2 f2'}
    (hβ : HEq β1 β2) (hα : HEq α1 α2) :
    HEq (C.hcomp β1 α1) (C.hcomp β2 α2) := by
  subst hX; subst hY; subst hZ
  cases eq_of_heq hg1; cases eq_of_heq hg1'; cases eq_of_heq hf1; cases eq_of_heq hf1'
  cases eq_of_heq hβ; cases eq_of_heq hα; rfl

private theorem map2_heq {C D : Strict2Cat.{u}} (F : Strict2Functor C D) {X Y : C.Obj}
    {f1 f2 g1 g2 : C.Hom X Y} (hf : f1 = f2) (hg : g1 = g2)
    {α1 : C.Cell f1 g1} {α2 : C.Cell f2 g2} (hα : HEq α1 α2) :
    HEq (F.map2 α1) (F.map2 α2) := by
  subst hf; subst hg; cases eq_of_heq hα; rfl

private theorem strict2Functor_ext {C D : Strict2Cat.{u}} {F G : Strict2Functor C D}
    (hobj : F.obj = G.obj)
    (hmap1 : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (F.map1 f) (G.map1 f))
    (hmap2 : ∀ {X Y : C.Obj} {f g : C.Hom X Y} (α : C.Cell f g), HEq (F.map2 α) (G.map2 α)) :
    F = G := by
  cases F with
  | mk o1 m11 _ _ m21 _ _ _ =>
    cases G with
    | mk o2 m12 _ _ m22 _ _ _ =>
      dsimp at hobj hmap1 hmap2
      subst hobj
      have hm1 : @m11 = @m12 := by
        funext X Y f
        exact eq_of_heq (hmap1 f)
      subst hm1
      have hm2 : @m21 = @m22 := by
        funext X Y f g α
        exact eq_of_heq (hmap2 α)
      subst hm2
      rfl

private theorem strict2NatTrans_ext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α β : Strict2NatTrans F G} (h : ∀ a, α.app a = β.app a) : α = β := by
  rcases α with ⟨app1, _, _⟩
  rcases β with ⟨app2, _, _⟩
  have happ : app1 = app2 := funext h
  subst happ
  rfl

private theorem strict2NatTrans_heq {A B : Strict2Cat.{u}}
    {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2)
    {α : Strict2NatTrans F1 G1} {β : Strict2NatTrans F2 G2}
    (h : ∀ a, HEq (α.app a) (β.app a)) : HEq α β := by
  subst hF; subst hG
  exact heq_of_eq (strict2NatTrans_ext (fun a => eq_of_heq (h a)))

private theorem modification_ext {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α β : Strict2NatTrans F G} {Ξ Θ : Modification α β}
    (h : ∀ a, Ξ.comp a = Θ.comp a) : Ξ = Θ := by
  rcases Ξ with ⟨comp1, _⟩
  rcases Θ with ⟨comp2, _⟩
  have hcomp : comp1 = comp2 := funext h
  subst hcomp
  rfl

private theorem modification_heq {A B : Strict2Cat.{u}}
    {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2)
    {α1 β1 : Strict2NatTrans F1 G1} {α2 β2 : Strict2NatTrans F2 G2}
    (hα : HEq α1 α2) (hβ : HEq β1 β2)
    {Ξ : Modification α1 β1} {Θ : Modification α2 β2}
    (h : ∀ a, HEq (Ξ.comp a) (Θ.comp a)) : HEq Ξ Θ := by
  subst hF; subst hG; cases eq_of_heq hα; cases eq_of_heq hβ
  exact heq_of_eq (modification_ext (fun a => eq_of_heq (h a)))

-- ============================================================================
-- Section 2: Canonical Internal Hom 2-Category Hom2Cat A B = [A, B]
-- ============================================================================

private def natTransId {A B : Strict2Cat.{u}} (F : Strict2Functor A B) :
    Strict2NatTrans F F where
  app := fun a => B.id1 (F.obj a)
  nat1 := fun u => (B.id1_comp1 (F.map1 u)).trans (B.comp1_id1 (F.map1 u)).symm
  nat2 := fun φ => (B.id1_hcomp (F.map2 φ)).trans (B.hcomp_id1 (F.map2 φ)).symm

private def natTransComp {A B : Strict2Cat.{u}} {F G H : Strict2Functor A B}
    (β : Strict2NatTrans G H) (α : Strict2NatTrans F G) : Strict2NatTrans F H where
  app := fun a => B.comp1 (β.app a) (α.app a)
  nat1 := fun u => by
    rw [B.comp1_assoc, α.nat1 u, ← B.comp1_assoc, β.nat1 u, B.comp1_assoc]
  nat2 := fun {a a' u u'} φ => by
    have s1 : HEq (B.hcomp (B.id2 (B.comp1 (β.app a') (α.app a'))) (F.map2 φ))
        (B.hcomp (B.hcomp (B.id2 (β.app a')) (B.id2 (α.app a'))) (F.map2 φ)) :=
      hcomp_heq rfl rfl rfl rfl (heq_of_eq (B.hcomp_id2 (β.app a') (α.app a')).symm) HEq.rfl
    have s2 := B.hcomp_assoc (B.id2 (β.app a')) (B.id2 (α.app a')) (F.map2 φ)
    have s3 : HEq (B.hcomp (B.id2 (β.app a')) (B.hcomp (B.id2 (α.app a')) (F.map2 φ)))
        (B.hcomp (B.id2 (β.app a')) (B.hcomp (G.map2 φ) (B.id2 (α.app a)))) :=
      hcomp_heq rfl rfl (α.nat1 u) (α.nat1 u') HEq.rfl (α.nat2 φ)
    have s4 := (B.hcomp_assoc (B.id2 (β.app a')) (G.map2 φ) (B.id2 (α.app a))).symm
    have s5 : HEq (B.hcomp (B.hcomp (B.id2 (β.app a')) (G.map2 φ)) (B.id2 (α.app a)))
        (B.hcomp (B.hcomp (H.map2 φ) (B.id2 (β.app a))) (B.id2 (α.app a))) :=
      hcomp_heq (β.nat1 u) (β.nat1 u') rfl rfl (β.nat2 φ) HEq.rfl
    have s6 := B.hcomp_assoc (H.map2 φ) (B.id2 (β.app a)) (B.id2 (α.app a))
    have s7 : HEq (B.hcomp (H.map2 φ) (B.hcomp (B.id2 (β.app a)) (B.id2 (α.app a))))
        (B.hcomp (H.map2 φ) (B.id2 (B.comp1 (β.app a) (α.app a)))) :=
      hcomp_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (B.hcomp_id2 (β.app a) (α.app a)))
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

private def modId {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (α : Strict2NatTrans F G) : Modification α α where
  comp := fun a => B.id2 (α.app a)
  mod_nat := fun u => by
    rw [B.hcomp_id2, B.hcomp_id2]
    exact id2_heq (α.nat1 u)

private def modVComp {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α β γ : Strict2NatTrans F G}
    (Θ : Modification β γ) (Ξ : Modification α β) : Modification α γ where
  comp := fun a => B.vcomp (Θ.comp a) (Ξ.comp a)
  mod_nat := fun {a a'} u => by
    have s1 : B.hcomp (B.vcomp (Θ.comp a') (Ξ.comp a')) (B.id2 (F.map1 u)) =
        B.vcomp (B.hcomp (Θ.comp a') (B.id2 (F.map1 u))) (B.hcomp (Ξ.comp a') (B.id2 (F.map1 u))) := by
      rw [B.interchange, B.id2_vcomp]
    have s2 : HEq (B.vcomp (B.hcomp (Θ.comp a') (B.id2 (F.map1 u))) (B.hcomp (Ξ.comp a') (B.id2 (F.map1 u))))
        (B.vcomp (B.hcomp (B.id2 (G.map1 u)) (Θ.comp a)) (B.hcomp (B.id2 (G.map1 u)) (Ξ.comp a))) :=
      vcomp_heq (α.nat1 u) (β.nat1 u) (γ.nat1 u) (Θ.mod_nat u) (Ξ.mod_nat u)
    have s3 : B.vcomp (B.hcomp (B.id2 (G.map1 u)) (Θ.comp a)) (B.hcomp (B.id2 (G.map1 u)) (Ξ.comp a)) =
        B.hcomp (B.id2 (G.map1 u)) (B.vcomp (Θ.comp a) (Ξ.comp a)) := by
      rw [B.interchange, B.id2_vcomp]
    exact (heq_of_eq s1).trans (s2.trans (heq_of_eq s3))

private def modHComp {A B : Strict2Cat.{u}} {F G H : Strict2Functor A B}
    {β β' : Strict2NatTrans G H} {α α' : Strict2NatTrans F G}
    (Θ : Modification β β') (Ξ : Modification α α') :
    Modification (natTransComp β α) (natTransComp β' α') where
  comp := fun a => B.hcomp (Θ.comp a) (Ξ.comp a)
  mod_nat := fun {a a'} u => by
    have s1 := B.hcomp_assoc (Θ.comp a') (Ξ.comp a') (B.id2 (F.map1 u))
    have s2 : HEq (B.hcomp (Θ.comp a') (B.hcomp (Ξ.comp a') (B.id2 (F.map1 u))))
        (B.hcomp (Θ.comp a') (B.hcomp (B.id2 (G.map1 u)) (Ξ.comp a))) :=
      hcomp_heq rfl rfl (α.nat1 u) (α'.nat1 u) HEq.rfl (Ξ.mod_nat u)
    have s3 := (B.hcomp_assoc (Θ.comp a') (B.id2 (G.map1 u)) (Ξ.comp a)).symm
    have s4 : HEq (B.hcomp (B.hcomp (Θ.comp a') (B.id2 (G.map1 u))) (Ξ.comp a))
        (B.hcomp (B.hcomp (B.id2 (H.map1 u)) (Θ.comp a)) (Ξ.comp a)) :=
      hcomp_heq (β.nat1 u) (β'.nat1 u) rfl rfl (Θ.mod_nat u) HEq.rfl
    have s5 := B.hcomp_assoc (B.id2 (H.map1 u)) (Θ.comp a) (Ξ.comp a)
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private def Hom2Cat (A B : Strict2Cat.{u}) : Strict2Cat.{u} where
  Obj := Strict2Functor A B
  Hom := Strict2NatTrans
  id1 := natTransId
  comp1 := natTransComp
  id1_comp1 := fun α => strict2NatTrans_ext (fun a => B.id1_comp1 (α.app a))
  comp1_id1 := fun α => strict2NatTrans_ext (fun a => B.comp1_id1 (α.app a))
  comp1_assoc := fun γ β α => strict2NatTrans_ext (fun a => B.comp1_assoc (γ.app a) (β.app a) (α.app a))
  Cell := Modification
  id2 := modId
  vcomp := modVComp
  id2_vcomp := fun Ξ => modification_ext (fun a => B.id2_vcomp (Ξ.comp a))
  vcomp_id2 := fun Ξ => modification_ext (fun a => B.vcomp_id2 (Ξ.comp a))
  vcomp_assoc := fun Θ₂ Θ₁ Ξ => modification_ext (fun a => B.vcomp_assoc (Θ₂.comp a) (Θ₁.comp a) (Ξ.comp a))
  hcomp := modHComp
  hcomp_id2 := fun β α => modification_ext (fun a => B.hcomp_id2 (β.app a) (α.app a))
  interchange := fun Θ' Θ Ξ' Ξ =>
    modification_ext (fun a => B.interchange (Θ'.comp a) (Θ.comp a) (Ξ'.comp a) (Ξ.comp a))
  id1_hcomp := fun {F G α α'} Ξ =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => B.id1_comp1 (α.app a))))
      (heq_of_eq (strict2NatTrans_ext (fun a => B.id1_comp1 (α'.app a))))
      (fun a => B.id1_hcomp (Ξ.comp a))
  hcomp_id1 := fun {F G α α'} Ξ =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => B.comp1_id1 (α.app a))))
      (heq_of_eq (strict2NatTrans_ext (fun a => B.comp1_id1 (α'.app a))))
      (fun a => B.hcomp_id1 (Ξ.comp a))
  hcomp_assoc := fun {F G H K γ γ' β β' α α'} Θ₂ Θ₁ Ξ =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => B.comp1_assoc (γ.app a) (β.app a) (α.app a))))
      (heq_of_eq (strict2NatTrans_ext (fun a => B.comp1_assoc (γ'.app a) (β'.app a) (α'.app a))))
      (fun a => B.hcomp_assoc (Θ₂.comp a) (Θ₁.comp a) (Ξ.comp a))

private def canonicalIsInternalHom (A B : Strict2Cat.{u}) :
    IsInternalHom2Cat A B (Hom2Cat A B) where
  e0 := Equiv.refl _
  e1 := Equiv.refl _
  e2 := Equiv.refl _
  e1_id := fun _ _ => rfl
  e1_comp := fun _ _ _ => rfl
  e2_id := fun _ _ => rfl
  e2_vcomp := fun _ _ _ => rfl
  e2_hcomp := fun _ _ _ => HEq.rfl

-- ============================================================================
-- Section 3: Strict 2-Isomorphism Helpers for Any IsInternalHom2Cat
-- ============================================================================

private def castNatTrans {A B : Strict2Cat.{u}} {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2) (α : Strict2NatTrans F2 G2) : Strict2NatTrans F1 G1 := by
  subst hF; subst hG; exact α

private theorem castNatTrans_app {A B : Strict2Cat.{u}} {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2) (α : Strict2NatTrans F2 G2) (a : A.Obj) :
    HEq ((castNatTrans hF hG α).app a) (α.app a) := by
  subst hF; subst hG; rfl

private theorem castNatTrans_id_app {A B : Strict2Cat.{u}} {F1 F2 : Strict2Functor A B}
    (hF : F1 = F2) (a : A.Obj) :
    (castNatTrans hF hF (natTransId F2)).app a = B.id1 (F1.obj a) := by
  subst hF; rfl

private def castMod {A B : Strict2Cat.{u}} {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2) {α β : Strict2NatTrans F2 G2}
    (Ξ : Modification α β) :
    Modification (castNatTrans hF hG α) (castNatTrans hF hG β) := by
  subst hF; subst hG; exact Ξ

private theorem castMod_comp {A B : Strict2Cat.{u}} {F1 F2 G1 G2 : Strict2Functor A B}
    (hF : F1 = F2) (hG : G1 = G2) {α β : Strict2NatTrans F2 G2}
    (Ξ : Modification α β) (a : A.Obj) :
    HEq ((castMod hF hG Ξ).comp a) (Ξ.comp a) := by
  subst hF; subst hG; rfl

private def castModEq {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α1 α2 β1 β2 : Strict2NatTrans F G} (hα : α1 = α2) (hβ : β1 = β2)
    (Ξ : Modification α2 β2) : Modification α1 β1 := by
  subst hα; subst hβ; exact Ξ

private theorem castModEq_comp {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    {α1 α2 β1 β2 : Strict2NatTrans F G} (hα : α1 = α2) (hβ : β1 = β2)
    (Ξ : Modification α2 β2) (a : A.Obj) :
    HEq ((castModEq hα hβ Ξ).comp a) (Ξ.comp a) := by
  subst hα; subst hβ; rfl

private def isoSymm {C D : Strict2Cat.{u}} (e : Strict2CatIso C D) : Strict2CatIso D C where
  toFun := e.invFun
  invFun := e.toFun
  left_inv_obj := e.right_inv_obj
  right_inv_obj := e.left_inv_obj
  left_inv_map1 := e.right_inv_map1
  right_inv_map1 := e.left_inv_map1
  left_inv_map2 := e.right_inv_map2
  right_inv_map2 := e.left_inv_map2

private def isoTrans {C D E : Strict2Cat.{u}} (e1 : Strict2CatIso C D) (e2 : Strict2CatIso D E) :
    Strict2CatIso C E where
  toFun := e2.toFun.comp e1.toFun
  invFun := e1.invFun.comp e2.invFun
  left_inv_obj := fun X => by
    dsimp [Strict2Functor.comp]
    rw [e2.left_inv_obj, e1.left_inv_obj]
  right_inv_obj := fun Z => by
    dsimp [Strict2Functor.comp]
    rw [e1.right_inv_obj, e2.right_inv_obj]
  left_inv_map1 := fun {X Y} f => by
    dsimp [Strict2Functor.comp]
    have h2 := e2.left_inv_map1 (e1.toFun.map1 f)
    have hmap : ∀ {U1 U2 V1 V2 : D.Obj} (hU : U1 = U2) (hV : V1 = V2)
        (g1 : D.Hom U1 V1) (g2 : D.Hom U2 V2), HEq g1 g2 →
        HEq (e1.invFun.map1 g1) (e1.invFun.map1 g2) := by
      intro U1 U2 V1 V2 hU hV g1 g2 hg; subst hU; subst hV; cases eq_of_heq hg; rfl
    exact (hmap (e2.left_inv_obj _) (e2.left_inv_obj _) _ _ h2).trans (e1.left_inv_map1 f)
  right_inv_map1 := fun {X Y} g => by
    dsimp [Strict2Functor.comp]
    have h1 := e1.right_inv_map1 (e2.invFun.map1 g)
    have hmap : ∀ {U1 U2 V1 V2 : D.Obj} (hU : U1 = U2) (hV : V1 = V2)
        (f1 : D.Hom U1 V1) (f2 : D.Hom U2 V2), HEq f1 f2 →
        HEq (e2.toFun.map1 f1) (e2.toFun.map1 f2) := by
      intro U1 U2 V1 V2 hU hV f1 f2 hf; subst hU; subst hV; cases eq_of_heq hf; rfl
    exact (hmap (e1.right_inv_obj _) (e1.right_inv_obj _) _ _ h1).trans (e2.right_inv_map1 g)
  left_inv_map2 := fun {X Y f f'} α => by
    dsimp [Strict2Functor.comp]
    have h2 := e2.left_inv_map2 (e1.toFun.map2 α)
    have hmap : ∀ {U1 U2 V1 V2 : D.Obj} (hU : U1 = U2) (hV : V1 = V2)
        {g1 g1' : D.Hom U1 V1} {g2 g2' : D.Hom U2 V2}
        (hg : HEq g1 g2) (hg' : HEq g1' g2')
        (β1 : D.Cell g1 g1') (β2 : D.Cell g2 g2'), HEq β1 β2 →
        HEq (e1.invFun.map2 β1) (e1.invFun.map2 β2) := by
      intro U1 U2 V1 V2 hU hV g1 g1' g2 g2' hg hg' β1 β2 hβ
      subst hU; subst hV; cases eq_of_heq hg; cases eq_of_heq hg'; cases eq_of_heq hβ; rfl
    exact (hmap (e2.left_inv_obj _) (e2.left_inv_obj _)
      (e2.left_inv_map1 _) (e2.left_inv_map1 _) _ _ h2).trans (e1.left_inv_map2 α)
  right_inv_map2 := fun {X Y g g'} β => by
    dsimp [Strict2Functor.comp]
    have h1 := e1.right_inv_map2 (e2.invFun.map2 β)
    have hmap : ∀ {U1 U2 V1 V2 : D.Obj} (hU : U1 = U2) (hV : V1 = V2)
        {f1 f1' : D.Hom U1 V1} {f2 f2' : D.Hom U2 V2}
        (hf : HEq f1 f2) (hf' : HEq f1' f2')
        (α1 : D.Cell f1 f1') (α2 : D.Cell f2 f2'), HEq α1 α2 →
        HEq (e2.toFun.map2 α1) (e2.toFun.map2 α2) := by
      intro U1 U2 V1 V2 hU hV f1 f1' f2 f2' hf hf' α1 α2 hα
      subst hU; subst hV; cases eq_of_heq hf; cases eq_of_heq hf'; cases eq_of_heq hα; rfl
    exact (hmap (e1.right_inv_obj _) (e1.right_inv_obj _)
      (e1.right_inv_map1 _) (e1.right_inv_map1 _) _ _ h1).trans (e2.right_inv_map2 β)

private def isoOfIsInternalHom {A B H : Strict2Cat.{u}} (ih : IsInternalHom2Cat A B H) :
    Strict2CatIso H (Hom2Cat A B) where
  toFun :=
    { obj := ih.e0
      map1 := fun p => ih.e1 p
      map1_id := fun x => strict2NatTrans_ext (fun a => ih.e1_id x a)
      map1_comp := fun q p => strict2NatTrans_ext (fun a => ih.e1_comp q p a)
      map2 := fun ξ => ih.e2 ξ
      map2_id := fun p => modification_ext (fun a => ih.e2_id p a)
      map2_vcomp := fun η ξ => modification_ext (fun a => ih.e2_vcomp η ξ a)
      map2_hcomp := fun {x y z q q' p p'} η ξ =>
        modification_heq rfl rfl
          (heq_of_eq (strict2NatTrans_ext (fun a => ih.e1_comp q p a)))
          (heq_of_eq (strict2NatTrans_ext (fun a => ih.e1_comp q' p' a)))
          (fun a => ih.e2_hcomp η ξ a) }
  invFun :=
    { obj := ih.e0.symm
      map1 := fun {F G} α => ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (α))
      map1_id := fun F => by
        apply ih.e1.injective
        rw [ih.e1.apply_symm_apply]
        apply strict2NatTrans_ext
        intro a
        have h := ih.e1_id (ih.e0.symm F) a
        rw [h]
        exact castNatTrans_id_app (ih.e0.apply_symm_apply F) a
      map1_comp := fun {F G K} β α => by
        apply ih.e1.injective
        rw [ih.e1.apply_symm_apply]
        apply strict2NatTrans_ext
        intro a
        have h := ih.e1_comp
          (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (β)))
          (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (α))) a
        rw [h, ih.e1.apply_symm_apply, ih.e1.apply_symm_apply]
        have hF := ih.e0.apply_symm_apply F
        have hG := ih.e0.apply_symm_apply G
        have hK := ih.e0.apply_symm_apply K
        exact eq_of_heq (by
          have castApp : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
              (t : Strict2NatTrans X2 Y2),
              HEq ((by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1).app a) (t.app a) := by
            intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
          have h1 := castApp hF hK (natTransComp β α)
          have h2 := castApp hG hK β
          have h3 := castApp hF hG α
          exact h1.trans (comp1_heq (congrArg (fun T : Strict2Functor A B => T.obj a) hF.symm)
            (congrArg (fun T : Strict2Functor A B => T.obj a) hG.symm)
            (congrArg (fun T : Strict2Functor A B => T.obj a) hK.symm) h2.symm h3.symm))
      map2 := fun {F G α β} Ξ =>
        ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
          (castMod (ih.e0.apply_symm_apply F) (ih.e0.apply_symm_apply G) Ξ))
      map2_id := fun {F G} α => by
        apply ih.e2.injective
        rw [ih.e2.apply_symm_apply]
        apply modification_ext
        intro a
        rw [ih.e2_id]
        have hF := ih.e0.apply_symm_apply F
        have hG := ih.e0.apply_symm_apply G
        exact eq_of_heq ((castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hG (modId α)) a).trans
          ((castMod_comp hF hG (modId α) a).trans
            ((id2_heq_obj (congrArg (fun T : Strict2Functor A B => T.obj a) hF.symm)
              (congrArg (fun T : Strict2Functor A B => T.obj a) hG.symm)
              (castNatTrans_app hF hG α a).symm).trans
              (id2_heq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _).symm)))))
      map2_vcomp := fun {F G α β γ} Θ Ξ => by
        apply ih.e2.injective
        rw [ih.e2.apply_symm_apply]
        apply modification_ext
        intro a
        rw [ih.e2_vcomp, ih.e2.apply_symm_apply, ih.e2.apply_symm_apply]
        have hF := ih.e0.apply_symm_apply F
        have hG := ih.e0.apply_symm_apply G
        have hL := (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hG (modVComp Θ Ξ)) a).trans (castMod_comp hF hG (modVComp Θ Ξ) a)
        have h1 := (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hG Θ) a).trans (castMod_comp hF hG Θ a)
        have h2 := (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hG Ξ) a).trans (castMod_comp hF hG Ξ a)
        have hR : HEq (B.vcomp
            ((castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hF hG Θ)).comp a)
            ((castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hF hG Ξ)).comp a))
            (B.vcomp (Θ.comp a) (Ξ.comp a)) := by
          have hv : ∀ {x1 x2 y1 y2 : B.Obj} (hx : x1 = x2) (hy : y1 = y2)
              {f1 g1 h1 : B.Hom x1 y1} {f2 g2 h2 : B.Hom x2 y2}
              (hf : HEq f1 f2) (hg : HEq g1 g2) (hh : HEq h1 h2)
              {m2 : B.Cell g1 h1} {m2' : B.Cell g2 h2} {m1 : B.Cell f1 g1} {m1' : B.Cell f2 g2},
              HEq m2 m2' → HEq m1 m1' → HEq (B.vcomp m2 m1) (B.vcomp m2' m1') := by
            intro x1 x2 y1 y2 hx hy f1 g1 h1 f2 g2 h2 hf hg hh m2 m2' m1 m1' hm2 hm1
            subst hx; subst hy; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
            cases eq_of_heq hm2; cases eq_of_heq hm1; rfl
          exact hv (congrArg (fun T : Strict2Functor A B => T.obj a) hF)
            (congrArg (fun T : Strict2Functor A B => T.obj a) hG)
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hF hG α a))
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hF hG β a))
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hF hG γ a))
            h1 h2
        exact eq_of_heq (hL.trans hR.symm)
      map2_hcomp := fun {F G K β β' α α'} Θ Ξ => by
        have hmap1 : ∀ (q : Strict2NatTrans G K) (p : Strict2NatTrans F G),
            ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (natTransComp q p)) =
            H.comp1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (q)))
                    (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (p))) := by
          intro q p
          apply ih.e1.injective
          rw [ih.e1.apply_symm_apply]
          apply strict2NatTrans_ext
          intro a
          rw [ih.e1_comp, ih.e1.apply_symm_apply, ih.e1.apply_symm_apply]
          have hF := ih.e0.apply_symm_apply F
          have hG := ih.e0.apply_symm_apply G
          have hK := ih.e0.apply_symm_apply K
          exact eq_of_heq ((castNatTrans_app hF hK (natTransComp q p) a).trans
            (comp1_heq (congrArg (fun T : Strict2Functor A B => T.obj a) hF.symm)
              (congrArg (fun T : Strict2Functor A B => T.obj a) hG.symm)
              (congrArg (fun T : Strict2Functor A B => T.obj a) hK.symm)
              (castNatTrans_app hG hK q a).symm (castNatTrans_app hF hG p a).symm))
        have he2_inj : ∀ {x y : H.Obj} {p1 p2 q1 q2 : H.Hom x y}
            (hp : p1 = p2) (hq : q1 = q2)
            (ξ1 : H.Cell p1 q1) (ξ2 : H.Cell p2 q2),
            HEq (ih.e2 ξ1) (ih.e2 ξ2) → HEq ξ1 ξ2 := by
          intro x y p1 p2 q1 q2 hp hq ξ1 ξ2 hξ
          subst hp; subst hq; exact heq_of_eq (ih.e2.injective (eq_of_heq hξ))
        apply he2_inj (hmap1 β α) (hmap1 β' α')
        apply modification_heq rfl rfl
          (heq_of_eq (congrArg ih.e1 (hmap1 β α)))
          (heq_of_eq (congrArg ih.e1 (hmap1 β' α')))
        intro a
        have hF := ih.e0.apply_symm_apply F
        have hG := ih.e0.apply_symm_apply G
        have hK := ih.e0.apply_symm_apply K
        have hL : HEq ((ih.e2 (ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hK (modHComp Θ Ξ))))).comp a)
            (B.hcomp (Θ.comp a) (Ξ.comp a)) := by
          rw [ih.e2.apply_symm_apply]
          exact (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
            (castMod hF hK (modHComp Θ Ξ)) a).trans (castMod_comp hF hK (modHComp Θ Ξ) a)
        have hR1 := ih.e2_hcomp
          (ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hG hK Θ)))
          (ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hF hG Ξ))) a
        have hR2 : HEq (B.hcomp
            ((ih.e2 (ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hG hK Θ)))).comp a)
            ((ih.e2 (ih.e2.symm (castModEq (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hF hG Ξ)))).comp a))
            (B.hcomp (Θ.comp a) (Ξ.comp a)) := by
          rw [ih.e2.apply_symm_apply, ih.e2.apply_symm_apply]
          exact hcomp_heq_obj
            (congrArg (fun T : Strict2Functor A B => T.obj a) hF)
            (congrArg (fun T : Strict2Functor A B => T.obj a) hG)
            (congrArg (fun T : Strict2Functor A B => T.obj a) hK)
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hG hK β a))
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hG hK β' a))
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hF hG α a))
            ((heq_of_eq (congrArg (fun t : Strict2NatTrans _ _ => t.app a) (ih.e1.apply_symm_apply _))).trans (castNatTrans_app hF hG α' a))
            ((castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hG hK Θ) a).trans (castMod_comp hG hK Θ a))
            ((castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _) (castMod hF hG Ξ) a).trans (castMod_comp hF hG Ξ a))
        exact hL.trans (hR2.symm.trans hR1.symm) }
  left_inv_obj := fun x => ih.e0.symm_apply_apply x
  right_inv_obj := fun F => ih.e0.apply_symm_apply F
  left_inv_map1 := fun {x y} p => by
    dsimp
    have hx := ih.e0.symm_apply_apply x
    have hy := ih.e0.symm_apply_apply y
    have haux : ∀ {x' y' : H.Obj} (hx' : x' = x) (hy' : y' = y)
        (q : Strict2NatTrans (ih.e0 x') (ih.e0 y')),
        HEq q (ih.e1 p) → HEq (ih.e1.symm q) p := by
      intro x' y' hx' hy' q hq
      subst hx'; subst hy'
      cases eq_of_heq hq
      exact heq_of_eq (ih.e1.symm_apply_apply p)
    apply haux hx hy
    have h1 := ih.e0.apply_symm_apply (ih.e0 x)
    have h2 := ih.e0.apply_symm_apply (ih.e0 y)
    have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
        (t : Strict2NatTrans X2 Y2),
        HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
      intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
    exact hcast h1 h2 (ih.e1 p)
  right_inv_map1 := fun {F G} α => by
    dsimp
    rw [ih.e1.apply_symm_apply]
    have hF := ih.e0.apply_symm_apply F
    have hG := ih.e0.apply_symm_apply G
    have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
        (t : Strict2NatTrans X2 Y2),
        HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
      intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
    exact hcast hF hG α
  left_inv_map2 := fun {x y p q} ξ => by
    dsimp
    have hx := ih.e0.symm_apply_apply x
    have hy := ih.e0.symm_apply_apply y
    have haux : ∀ {x' y' : H.Obj} (hx' : x' = x) (hy' : y' = y)
        {p' q' : H.Hom x' y'} (hp' : HEq p' p) (hq' : HEq q' q)
        (m : Modification (ih.e1 p') (ih.e1 q')),
        HEq m (ih.e2 ξ) → HEq (ih.e2.symm m) ξ := by
      intro x' y' hx' hy' p' q' hp' hq' m hm
      subst hx'; subst hy'; cases eq_of_heq hp'; cases eq_of_heq hq'
      cases eq_of_heq hm
      exact heq_of_eq (ih.e2.symm_apply_apply ξ)
    have hp : HEq (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (ih.e1 p))) p := by
      have h1 : ∀ {x' y' : H.Obj} (hx' : x' = x) (hy' : y' = y)
          (r : Strict2NatTrans (ih.e0 x') (ih.e0 y')),
          HEq r (ih.e1 p) → HEq (ih.e1.symm r) p := by
        intro x' y' hx' hy' r hr; subst hx'; subst hy'; cases eq_of_heq hr
        exact heq_of_eq (ih.e1.symm_apply_apply p)
      apply h1 hx hy
      have hX := ih.e0.apply_symm_apply (ih.e0 x)
      have hY := ih.e0.apply_symm_apply (ih.e0 y)
      have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
          (t : Strict2NatTrans X2 Y2),
          HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
        intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
      exact hcast hX hY (ih.e1 p)
    have hq : HEq (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (ih.e1 q))) q := by
      have h1 : ∀ {x' y' : H.Obj} (hx' : x' = x) (hy' : y' = y)
          (r : Strict2NatTrans (ih.e0 x') (ih.e0 y')),
          HEq r (ih.e1 q) → HEq (ih.e1.symm r) q := by
        intro x' y' hx' hy' r hr; subst hx'; subst hy'; cases eq_of_heq hr
        exact heq_of_eq (ih.e1.symm_apply_apply q)
      apply h1 hx hy
      have hX := ih.e0.apply_symm_apply (ih.e0 x)
      have hY := ih.e0.apply_symm_apply (ih.e0 y)
      have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
          (t : Strict2NatTrans X2 Y2),
          HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
        intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
      exact hcast hX hY (ih.e1 q)
    apply haux hx hy hp hq
    have hX := ih.e0.apply_symm_apply (ih.e0 x)
    have hY := ih.e0.apply_symm_apply (ih.e0 y)
    have hcastM : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
        {u1 v1 : Strict2NatTrans X1 Y1} {u2 v2 : Strict2NatTrans X2 Y2}
        (hu : HEq u1 u2) (hv : HEq v1 v2) (m : Modification u2 v2),
        HEq (by subst hX; subst hY; cases eq_of_heq hu; cases eq_of_heq hv; exact m : Modification u1 v1) m := by
      intro X1 X2 Y1 Y2 hX hY u1 v1 u2 v2 hu hv m
      subst hX; subst hY; cases eq_of_heq hu; cases eq_of_heq hv; rfl
    have he1p : HEq (ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (ih.e1 p)))) (ih.e1 p) := by
      rw [ih.e1.apply_symm_apply]
      have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
          (t : Strict2NatTrans X2 Y2),
          HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
        intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
      exact hcast hX hY (ih.e1 p)
    have he1q : HEq (ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (ih.e1 q)))) (ih.e1 q) := by
      rw [ih.e1.apply_symm_apply]
      have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
          (t : Strict2NatTrans X2 Y2),
          HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
        intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
      exact hcast hX hY (ih.e1 q)
    exact modification_heq hX hY he1p he1q (fun a => by
      exact (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
        (castMod hX hY (ih.e2 ξ)) a).trans (castMod_comp hX hY (ih.e2 ξ) a))
  right_inv_map2 := fun {F G α β} Ξ => by
    dsimp
    rw [ih.e2.apply_symm_apply]
    have hF := ih.e0.apply_symm_apply F
    have hG := ih.e0.apply_symm_apply G
    have hEq1 : ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (α))) =
        (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (α)) := ih.e1.apply_symm_apply _
    have hEq2 : ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (β))) =
        (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (β)) := ih.e1.apply_symm_apply _
    have hcast : ∀ {X1 X2 Y1 Y2 : Strict2Functor A B} (hX : X1 = X2) (hY : Y1 = Y2)
        (t : Strict2NatTrans X2 Y2),
        HEq (by subst hX; subst hY; exact t : Strict2NatTrans X1 Y1) t := by
      intro X1 X2 Y1 Y2 hX hY t; subst hX; subst hY; rfl
    have he1α : HEq (ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (α)))) α :=
      (heq_of_eq hEq1).trans (hcast hF hG α)
    have he1β : HEq (ih.e1 (ih.e1.symm (castNatTrans (ih.e0.apply_symm_apply _) (ih.e0.apply_symm_apply _) (β)))) β :=
      (heq_of_eq hEq2).trans (hcast hF hG β)
    exact modification_heq hF hG he1α he1β (fun a => by
      exact (castModEq_comp (ih.e1.apply_symm_apply _) (ih.e1.apply_symm_apply _)
        (castMod hF hG Ξ) a).trans (castMod_comp hF hG Ξ a))

-- ============================================================================
-- Section 4: Currying Adjunction (- × A) ⊣ [A, -] & Enriched 2-Isomorphism
-- ============================================================================

private def curryObj {C A B : Strict2Cat.{u}} (F : Strict2Functor (Prod2Cat C A) B) (c : C.Obj) :
    Strict2Functor A B where
  obj := fun a => F.obj (c, a)
  map1 := fun {a a'} u => F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u)
  map1_id := fun a => F.map1_id (c, a)
  map1_comp := fun {a0 a1 a2} v u => by
    have h := F.map1_comp (X := (c, a0)) (Y := (c, a1)) (Z := (c, a2)) (C.id1 c, v) (C.id1 c, u)
    dsimp [Prod2Cat] at h
    rw [C.id1_comp1] at h
    exact h
  map2 := fun {a a' u u'} φ => F.map2 (X := (c, a)) (Y := (c, a')) (C.id2 (C.id1 c), φ)
  map2_id := fun {a a'} u => F.map2_id (X := (c, a)) (Y := (c, a')) (C.id1 c, u)
  map2_vcomp := fun {a a' u v w} ψ φ => by
    have h := F.map2_vcomp (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, v)) (h := (C.id1 c, w)) (C.id2 (C.id1 c), ψ) (C.id2 (C.id1 c), φ)
    dsimp [Prod2Cat] at h
    rw [C.id2_vcomp] at h
    exact h
  map2_hcomp := fun {a0 a1 a2 v v' u u'} ψ φ => by
    have h := F.map2_hcomp (X := (c, a0)) (Y := (c, a1)) (Z := (c, a2))
      (g := (C.id1 c, v)) (g' := (C.id1 c, v')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
      (C.id2 (C.id1 c), ψ) (C.id2 (C.id1 c), φ)
    have hcell : HEq ((C.id2 (C.id1 c), A.hcomp ψ φ) :
        (Prod2Cat C A).Cell (X := (c, a0)) (Y := (c, a2)) (C.id1 c, A.comp1 v u) (C.id1 c, A.comp1 v' u'))
        ((C.hcomp (C.id2 (C.id1 c)) (C.id2 (C.id1 c)), A.hcomp ψ φ) :
          (Prod2Cat C A).Cell (X := (c, a0)) (Y := (c, a2)) (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v u)
                              (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v' u')) := by
      have hid := C.id1_hcomp (C.id2 (C.id1 c))
      have hprod : ∀ {X1 X2 : Type u} {Y1 : Type u} (hX : X1 = X2) (x1 : X1) (x2 : X2) (y : Y1),
          HEq x1 x2 → HEq (x1, y) (x2, y) := by
        intro X1 X2 Y1 hX x1 x2 y hx; subst hX; cases eq_of_heq hx; rfl
      exact hprod (congrArg₂ C.Cell (C.id1_comp1 (C.id1 c)).symm (C.id1_comp1 (C.id1 c)).symm)
        _ _ _ hid.symm
    exact (map2_heq F (X := (c, a0)) (Y := (c, a2))
      (f1 := (C.id1 c, A.comp1 v u)) (f2 := (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v u))
      (g1 := (C.id1 c, A.comp1 v' u')) (g2 := (C.comp1 (C.id1 c) (C.id1 c), A.comp1 v' u'))
      (Prod.ext (C.id1_comp1 (C.id1 c)).symm rfl)
      (Prod.ext (C.id1_comp1 (C.id1 c)).symm rfl) hcell).trans h

private def curryMap1 {C A B : Strict2Cat.{u}} (F : Strict2Functor (Prod2Cat C A) B)
    {c c' : C.Obj} (f : C.Hom c c') :
    Strict2NatTrans (curryObj F c) (curryObj F c') where
  app := fun a => F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a)
  nat1 := fun {a a'} u => by
    have h1 := (F.map1_comp (X := (c, a)) (Y := (c, a')) (Z := (c', a')) (f, A.id1 a') (C.id1 c, u)).symm
    have h2 := F.map1_comp (X := (c, a)) (Y := (c', a)) (Z := (c', a')) (C.id1 c', u) (f, A.id1 a)
    dsimp [Prod2Cat] at h1 h2
    rw [C.comp1_id1, A.id1_comp1] at h1
    rw [C.id1_comp1, A.comp1_id1] at h2
    exact h1.trans h2
  nat2 := fun {a a' u u'} φ => by
    have h1 := (F.map2_hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
      (g := (f, A.id1 a')) (g' := (f, A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
      (C.id2 f, A.id2 (A.id1 a')) (C.id2 (C.id1 c), φ)).symm
    have h2 := F.map2_hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
      (g := (C.id1 c', u)) (g' := (C.id1 c', u')) (f := (f, A.id1 a)) (f' := (f, A.id1 a))
      (C.id2 (C.id1 c'), φ) (C.id2 f, A.id2 (A.id1 a))
    have hm1 : HEq (B.hcomp (B.id2 (F.map1 (X := (c, a')) (Y := (c', a')) (f, A.id1 a'))) (F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u')) (C.id2 (C.id1 c), φ)))
        (B.hcomp (F.map2 (X := (c, a')) (Y := (c', a')) (f := (f, A.id1 a')) (g := (f, A.id1 a')) (C.id2 f, A.id2 (A.id1 a'))) (F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u')) (C.id2 (C.id1 c), φ))) :=
      hcomp_heq rfl rfl rfl rfl (heq_of_eq (F.map2_id (X := (c, a')) (Y := (c', a')) (f, A.id1 a')).symm) HEq.rfl
    have hm2 : HEq (B.hcomp (F.map2 (X := (c', a)) (Y := (c', a')) (f := (C.id1 c', u)) (g := (C.id1 c', u')) (C.id2 (C.id1 c'), φ)) (F.map2 (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (f, A.id1 a)) (C.id2 f, A.id2 (A.id1 a))))
        (B.hcomp (F.map2 (X := (c', a)) (Y := (c', a')) (f := (C.id1 c', u)) (g := (C.id1 c', u')) (C.id2 (C.id1 c'), φ)) (B.id2 (F.map1 (X := (c, a)) (Y := (c', a)) (f, A.id1 a)))) :=
      hcomp_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map2_id (X := (c, a)) (Y := (c', a)) (f, A.id1 a)))
    have hmid : HEq (F.map2 ((Prod2Cat C A).hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
          (g := (f, A.id1 a')) (g' := (f, A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u'))
          (C.id2 f, A.id2 (A.id1 a')) (C.id2 (C.id1 c), φ)))
        (F.map2 ((Prod2Cat C A).hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
          (g := (C.id1 c', u)) (g' := (C.id1 c', u')) (f := (f, A.id1 a)) (f' := (f, A.id1 a))
          (C.id2 (C.id1 c'), φ) (C.id2 f, A.id2 (A.id1 a)))) := by
      apply map2_heq F
      · exact Prod.ext ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
          ((A.id1_comp1 u).trans (A.comp1_id1 u).symm)
      · exact Prod.ext ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
          ((A.id1_comp1 u').trans (A.comp1_id1 u').symm)
      · have hC := (C.hcomp_id1 (C.id2 f)).trans (C.id1_hcomp (C.id2 f)).symm
        have hA := (A.id1_hcomp φ).trans (A.hcomp_id1 φ).symm
        have hprod : ∀ {X1 X2 Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
            (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
          intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy; subst hX; subst hY
          cases eq_of_heq hx; cases eq_of_heq hy; rfl
        exact hprod
          (congrArg₂ C.Cell ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
                            ((C.comp1_id1 f).trans (C.id1_comp1 f).symm))
          (congrArg₂ A.Cell ((A.id1_comp1 u).trans (A.comp1_id1 u).symm)
                            ((A.id1_comp1 u').trans (A.comp1_id1 u').symm))
          _ _ _ _ hC hA
    exact hm1.trans (h1.trans (hmid.trans (h2.trans hm2)))

private def curryMap2 {C A B : Strict2Cat.{u}} (F : Strict2Functor (Prod2Cat C A) B)
    {c c' : C.Obj} {f f' : C.Hom c c'} (γ : C.Cell f f') :
    Modification (curryMap1 F f) (curryMap1 F f') where
  comp := fun a => F.map2 (X := (c, a)) (Y := (c', a)) (γ, A.id2 (A.id1 a))
  mod_nat := fun {a a'} u => by
    have h1 := (F.map2_hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
      (g := (f, A.id1 a')) (g' := (f', A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u))
      (γ, A.id2 (A.id1 a')) (C.id2 (C.id1 c), A.id2 u)).symm
    have h2 := F.map2_hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
      (g := (C.id1 c', u)) (g' := (C.id1 c', u)) (f := (f, A.id1 a)) (f' := (f', A.id1 a))
      (C.id2 (C.id1 c'), A.id2 u) (γ, A.id2 (A.id1 a))
    have hm1 : HEq (B.hcomp (F.map2 (X := (c, a')) (Y := (c', a')) (f := (f, A.id1 a')) (g := (f', A.id1 a')) (γ, A.id2 (A.id1 a'))) (B.id2 (F.map1 (X := (c, a)) (Y := (c, a')) (C.id1 c, u))))
        (B.hcomp (F.map2 (X := (c, a')) (Y := (c', a')) (f := (f, A.id1 a')) (g := (f', A.id1 a')) (γ, A.id2 (A.id1 a'))) (F.map2 (X := (c, a)) (Y := (c, a')) (f := (C.id1 c, u)) (g := (C.id1 c, u)) (C.id2 (C.id1 c), A.id2 u))) :=
      hcomp_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map2_id (X := (c, a)) (Y := (c, a')) (C.id1 c, u)).symm)
    have hm2 : HEq (B.hcomp (F.map2 (X := (c', a)) (Y := (c', a')) (f := (C.id1 c', u)) (g := (C.id1 c', u)) (C.id2 (C.id1 c'), A.id2 u)) (F.map2 (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (f', A.id1 a)) (γ, A.id2 (A.id1 a))))
        (B.hcomp (B.id2 (F.map1 (X := (c', a)) (Y := (c', a')) (C.id1 c', u))) (F.map2 (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (f', A.id1 a)) (γ, A.id2 (A.id1 a)))) :=
      hcomp_heq rfl rfl rfl rfl (heq_of_eq (F.map2_id (X := (c', a)) (Y := (c', a')) (C.id1 c', u))) HEq.rfl
    have hmid : HEq (F.map2 ((Prod2Cat C A).hcomp (X := (c, a)) (Y := (c, a')) (Z := (c', a'))
          (g := (f, A.id1 a')) (g' := (f', A.id1 a')) (f := (C.id1 c, u)) (f' := (C.id1 c, u))
          (γ, A.id2 (A.id1 a')) (C.id2 (C.id1 c), A.id2 u)))
        (F.map2 ((Prod2Cat C A).hcomp (X := (c, a)) (Y := (c', a)) (Z := (c', a'))
          (g := (C.id1 c', u)) (g' := (C.id1 c', u)) (f := (f, A.id1 a)) (f' := (f', A.id1 a))
          (C.id2 (C.id1 c'), A.id2 u) (γ, A.id2 (A.id1 a)))) := by
      apply map2_heq F
      · exact Prod.ext ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
          ((A.id1_comp1 u).trans (A.comp1_id1 u).symm)
      · exact Prod.ext ((C.comp1_id1 f').trans (C.id1_comp1 f').symm)
          ((A.id1_comp1 u).trans (A.comp1_id1 u).symm)
      · have hC := (C.hcomp_id1 γ).trans (C.id1_hcomp γ).symm
        have hA := (A.id1_hcomp (A.id2 u)).trans (A.hcomp_id1 (A.id2 u)).symm
        have hprod : ∀ {X1 X2 Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
            (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
          intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy; subst hX; subst hY
          cases eq_of_heq hx; cases eq_of_heq hy; rfl
        exact hprod
          (congrArg₂ C.Cell ((C.comp1_id1 f).trans (C.id1_comp1 f).symm)
                            ((C.comp1_id1 f').trans (C.id1_comp1 f').symm))
          (congrArg₂ A.Cell ((A.id1_comp1 u).trans (A.comp1_id1 u).symm)
                            ((A.id1_comp1 u).trans (A.comp1_id1 u).symm))
          _ _ _ _ hC hA
    exact hm1.trans (h1.trans (hmid.trans (h2.trans hm2)))

private def curryFun {C A B : Strict2Cat.{u}} (F : Strict2Functor (Prod2Cat C A) B) :
    Strict2Functor C (Hom2Cat A B) where
  obj := curryObj F
  map1 := curryMap1 F
  map1_id := fun c => strict2NatTrans_ext (fun a => F.map1_id (c, a))
  map1_comp := fun {c0 c1 c2} g f => strict2NatTrans_ext (fun a => by
    have h := F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g, A.id1 a) (f, A.id1 a)
    dsimp [Prod2Cat] at h
    rw [A.id1_comp1] at h
    exact h)
  map2 := curryMap2 F
  map2_id := fun {c c'} f => modification_ext (fun a => F.map2_id (X := (c, a)) (Y := (c', a)) (f, A.id1 a))
  map2_vcomp := fun {c c' f g h} β α => modification_ext (fun a => by
    have hv := F.map2_vcomp (X := (c, a)) (Y := (c', a)) (f := (f, A.id1 a)) (g := (g, A.id1 a)) (h := (h, A.id1 a)) (β, A.id2 (A.id1 a)) (α, A.id2 (A.id1 a))
    dsimp [Prod2Cat] at hv
    rw [A.id2_vcomp] at hv
    exact hv)
  map2_hcomp := fun {c0 c1 c2 g g' f f'} β α =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => by
        have h := F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g, A.id1 a) (f, A.id1 a)
        dsimp [Prod2Cat] at h; rw [A.id1_comp1] at h; exact h)))
      (heq_of_eq (strict2NatTrans_ext (fun a => by
        have h := F.map1_comp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a)) (g', A.id1 a) (f', A.id1 a)
        dsimp [Prod2Cat] at h; rw [A.id1_comp1] at h; exact h)))
      (fun a => by
        have h := F.map2_hcomp (X := (c0, a)) (Y := (c1, a)) (Z := (c2, a))
          (g := (g, A.id1 a)) (g' := (g', A.id1 a)) (f := (f, A.id1 a)) (f' := (f', A.id1 a))
          (β, A.id2 (A.id1 a)) (α, A.id2 (A.id1 a))
        have hcell : HEq ((C.hcomp β α, A.id2 (A.id1 a)) :
            (Prod2Cat C A).Cell (X := (c0, a)) (Y := (c2, a)) (C.comp1 g f, A.id1 a) (C.comp1 g' f', A.id1 a))
            ((C.hcomp β α, A.hcomp (A.id2 (A.id1 a)) (A.id2 (A.id1 a))) :
              (Prod2Cat C A).Cell (X := (c0, a)) (Y := (c2, a)) (C.comp1 g f, A.comp1 (A.id1 a) (A.id1 a))
                                  (C.comp1 g' f', A.comp1 (A.id1 a) (A.id1 a))) := by
          have hid := A.id1_hcomp (A.id2 (A.id1 a))
          have hprod : ∀ {X1 : Type u} {Y1 Y2 : Type u} (hY : Y1 = Y2) (x : X1) (y1 : Y1) (y2 : Y2),
              HEq y1 y2 → HEq (x, y1) (x, y2) := by
            intro X1 Y1 Y2 hY x y1 y2 hy; subst hY; cases eq_of_heq hy; rfl
          exact hprod (congrArg₂ A.Cell (A.id1_comp1 (A.id1 a)).symm (A.id1_comp1 (A.id1 a)).symm)
            _ _ _ hid.symm
        exact (map2_heq F (X := (c0, a)) (Y := (c2, a))
          (f1 := (C.comp1 g f, A.id1 a)) (f2 := (C.comp1 g f, A.comp1 (A.id1 a) (A.id1 a)))
          (g1 := (C.comp1 g' f', A.id1 a)) (g2 := (C.comp1 g' f', A.comp1 (A.id1 a) (A.id1 a)))
          (Prod.ext rfl (A.id1_comp1 (A.id1 a)).symm)
          (Prod.ext rfl (A.id1_comp1 (A.id1 a)).symm) hcell).trans h)

private def uncurryFun {C A B : Strict2Cat.{u}} (G : Strict2Functor C (Hom2Cat A B)) :
    Strict2Functor (Prod2Cat C A) B where
  obj := fun X => (G.obj X.1).obj X.2
  map1 := fun {X Y} p => B.comp1 ((G.map1 p.1).app Y.2) ((G.obj X.1).map1 p.2)
  map1_id := fun X => by
    dsimp [Prod2Cat]
    rw [G.map1_id X.1, (G.obj X.1).map1_id X.2]
    exact B.id1_comp1 _
  map1_comp := fun {X Y Z} q p => by
    dsimp [Prod2Cat]
    rw [G.map1_comp q.1 p.1, (G.obj X.1).map1_comp q.2 p.2]
    dsimp [Hom2Cat, natTransComp]
    rw [B.comp1_assoc, ← B.comp1_assoc ((G.map1 p.1).app Z.2), (G.map1 p.1).nat1 q.2,
        B.comp1_assoc, ← B.comp1_assoc ((G.map1 q.1).app Z.2)]
  map2 := fun {X Y p p'} η => B.hcomp ((G.map2 η.1).comp Y.2) ((G.obj X.1).map2 η.2)
  map2_id := fun {X Y} p => by
    dsimp [Prod2Cat]
    rw [G.map2_id p.1, (G.obj X.1).map2_id p.2]
    exact B.hcomp_id2 _ _
  map2_vcomp := fun {X Y p q r} θ η => by
    dsimp [Prod2Cat]
    rw [G.map2_vcomp θ.1 η.1, (G.obj X.1).map2_vcomp θ.2 η.2]
    dsimp [Hom2Cat, modVComp]
    exact (B.interchange _ _ _ _).symm
  map2_hcomp := fun {X Y Z q q' p p'} θ η => by
    dsimp [Prod2Cat]
    have hG2 : HEq ((G.map2 (C.hcomp θ.1 η.1)).comp Z.2)
        (B.hcomp ((G.map2 θ.1).comp Z.2) ((G.map2 η.1).comp Z.2)) := by
      have hG := G.map2_hcomp θ.1 η.1
      have hcomp : ∀ {u1 u2 v1 v2 : Strict2NatTrans (G.obj X.1) (G.obj Z.1)}
          (hu : u1 = u2) (hv : v1 = v2) (m1 : Modification u1 v1) (m2 : Modification u2 v2),
          HEq m1 m2 → HEq (m1.comp Z.2) (m2.comp Z.2) := by
        intro u1 u2 v1 v2 hu hv m1 m2 hm; subst hu; subst hv; cases eq_of_heq hm; rfl
      exact hcomp (G.map1_comp q.1 p.1) (G.map1_comp q'.1 p'.1) _ _ hG
    have hA2 := (G.obj X.1).map2_hcomp θ.2 η.2
    have s1 : HEq (B.hcomp ((G.map2 (C.hcomp θ.1 η.1)).comp Z.2) ((G.obj X.1).map2 (A.hcomp θ.2 η.2)))
        (B.hcomp (B.hcomp ((G.map2 θ.1).comp Z.2) ((G.map2 η.1).comp Z.2))
                 (B.hcomp ((G.obj X.1).map2 θ.2) ((G.obj X.1).map2 η.2))) :=
      hcomp_heq (congrArg (fun t : Strict2NatTrans (G.obj X.1) (G.obj Z.1) => t.app Z.2) (G.map1_comp q.1 p.1))
        (congrArg (fun t : Strict2NatTrans (G.obj X.1) (G.obj Z.1) => t.app Z.2) (G.map1_comp q'.1 p'.1))
        ((G.obj X.1).map1_comp q.2 p.2) ((G.obj X.1).map1_comp q'.2 p'.2) hG2 hA2
    -- Commute middle terms: ((G.map2 η.1).comp Z.2) *_h ((G.obj X.1).map2 θ.2)
    --   ≍ ((G.obj Y.1).map2 θ.2) *_h ((G.map2 η.1).comp Y.2)
    have hswap : HEq (B.hcomp ((G.map2 η.1).comp Z.2) ((G.obj X.1).map2 θ.2))
        (B.hcomp ((G.obj Y.1).map2 θ.2) ((G.map2 η.1).comp Y.2)) := by
      have hL : B.hcomp ((G.map2 η.1).comp Z.2) ((G.obj X.1).map2 θ.2) =
          B.vcomp (B.hcomp (B.id2 ((G.map1 p'.1).app Z.2)) ((G.obj X.1).map2 θ.2))
                  (B.hcomp ((G.map2 η.1).comp Z.2) (B.id2 ((G.obj X.1).map1 q.2))) := by
        rw [B.interchange, B.id2_vcomp, B.vcomp_id2]
      have hR : B.hcomp ((G.obj Y.1).map2 θ.2) ((G.map2 η.1).comp Y.2) =
          B.vcomp (B.hcomp ((G.obj Y.1).map2 θ.2) (B.id2 ((G.map1 p'.1).app Y.2)))
                  (B.hcomp (B.id2 ((G.obj Y.1).map1 q.2)) ((G.map2 η.1).comp Y.2)) := by
        rw [B.interchange, B.vcomp_id2, B.id2_vcomp]
      have hm1 := (G.map1 p'.1).nat2 θ.2
      have hm2 := (G.map2 η.1).mod_nat q.2
      exact (heq_of_eq hL).trans
        ((vcomp_heq ((G.map1 p.1).nat1 q.2) ((G.map1 p'.1).nat1 q.2) ((G.map1 p'.1).nat1 q'.2) hm1 hm2).trans
          (heq_of_eq hR.symm))
    -- Reassociate 4-fold hcomp
    have s2 := B.hcomp_assoc ((G.map2 θ.1).comp Z.2) ((G.map2 η.1).comp Z.2)
      (B.hcomp ((G.obj X.1).map2 θ.2) ((G.obj X.1).map2 η.2))
    have s3 : HEq (B.hcomp ((G.map2 θ.1).comp Z.2)
        (B.hcomp ((G.map2 η.1).comp Z.2) (B.hcomp ((G.obj X.1).map2 θ.2) ((G.obj X.1).map2 η.2))))
        (B.hcomp ((G.map2 θ.1).comp Z.2)
          (B.hcomp (B.hcomp ((G.map2 η.1).comp Z.2) ((G.obj X.1).map2 θ.2)) ((G.obj X.1).map2 η.2))) :=
      hcomp_heq rfl rfl (B.comp1_assoc _ _ _).symm (B.comp1_assoc _ _ _).symm HEq.rfl
        (B.hcomp_assoc ((G.map2 η.1).comp Z.2) ((G.obj X.1).map2 θ.2) ((G.obj X.1).map2 η.2)).symm
    have s4 : HEq (B.hcomp ((G.map2 θ.1).comp Z.2)
        (B.hcomp (B.hcomp ((G.map2 η.1).comp Z.2) ((G.obj X.1).map2 θ.2)) ((G.obj X.1).map2 η.2)))
        (B.hcomp ((G.map2 θ.1).comp Z.2)
          (B.hcomp (B.hcomp ((G.obj Y.1).map2 θ.2) ((G.map2 η.1).comp Y.2)) ((G.obj X.1).map2 η.2))) :=
      hcomp_heq rfl rfl
        (congrArg (fun t => B.comp1 t _) ((G.map1 p.1).nat1 q.2))
        (congrArg (fun t => B.comp1 t _) ((G.map1 p'.1).nat1 q'.2))
        HEq.rfl
        (hcomp_heq ((G.map1 p.1).nat1 q.2) ((G.map1 p'.1).nat1 q'.2) rfl rfl hswap HEq.rfl)
    have s5 : HEq (B.hcomp ((G.map2 θ.1).comp Z.2)
        (B.hcomp (B.hcomp ((G.obj Y.1).map2 θ.2) ((G.map2 η.1).comp Y.2)) ((G.obj X.1).map2 η.2)))
        (B.hcomp ((G.map2 θ.1).comp Z.2)
          (B.hcomp ((G.obj Y.1).map2 θ.2) (B.hcomp ((G.map2 η.1).comp Y.2) ((G.obj X.1).map2 η.2)))) :=
      hcomp_heq rfl rfl (B.comp1_assoc _ _ _) (B.comp1_assoc _ _ _) HEq.rfl
        (B.hcomp_assoc ((G.obj Y.1).map2 θ.2) ((G.map2 η.1).comp Y.2) ((G.obj X.1).map2 η.2))
    have s6 := (B.hcomp_assoc ((G.map2 θ.1).comp Z.2) ((G.obj Y.1).map2 θ.2)
      (B.hcomp ((G.map2 η.1).comp Y.2) ((G.obj X.1).map2 η.2))).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

private theorem uncurry_curry {C A B : Strict2Cat.{u}} (F : Strict2Functor (Prod2Cat C A) B) :
    uncurryFun (curryFun F) = F := by
  apply strict2Functor_ext
  · rfl
  · intro X Y p
    dsimp [uncurryFun, curryFun, curryObj, curryMap1]
    have h := (F.map1_comp (X := X) (Y := (X.1, Y.2)) (Z := Y) (p.1, A.id1 Y.2) (C.id1 X.1, p.2)).symm
    dsimp [Prod2Cat] at h
    rw [C.comp1_id1, A.id1_comp1] at h
    exact heq_of_eq h
  · intro X Y p p' η
    dsimp [uncurryFun, curryFun, curryObj, curryMap1, curryMap2]
    have h := (F.map2_hcomp (X := X) (Y := (X.1, Y.2)) (Z := Y)
      (g := (p.1, A.id1 Y.2)) (g' := (p'.1, A.id1 Y.2)) (f := (C.id1 X.1, p.2)) (f' := (C.id1 X.1, p'.2))
      (η.1, A.id2 (A.id1 Y.2)) (C.id2 (C.id1 X.1), η.2)).symm
    have hcell : HEq ((Prod2Cat C A).hcomp (X := X) (Y := (X.1, Y.2)) (Z := Y) (g := (p.1, A.id1 Y.2)) (g' := (p'.1, A.id1 Y.2)) (f := (C.id1 X.1, p.2)) (f' := (C.id1 X.1, p'.2)) (η.1, A.id2 (A.id1 Y.2)) (C.id2 (C.id1 X.1), η.2)) η := by
      have hC := C.hcomp_id1 η.1
      have hA := A.id1_hcomp η.2
      have hprod : ∀ {X1 X2 Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
          (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
        intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy; subst hX; subst hY
        cases eq_of_heq hx; cases eq_of_heq hy; rfl
      exact hprod (congrArg₂ C.Cell (C.comp1_id1 p.1) (C.comp1_id1 p'.1))
        (congrArg₂ A.Cell (A.id1_comp1 p.2) (A.id1_comp1 p'.2)) _ _ _ _ hC hA
    exact h.trans (map2_heq F (Prod.ext (C.comp1_id1 p.1) (A.id1_comp1 p.2))
      (Prod.ext (C.comp1_id1 p'.1) (A.id1_comp1 p'.2)) hcell)

private theorem curry_uncurry {C A B : Strict2Cat.{u}} (G : Strict2Functor C (Hom2Cat A B)) :
    curryFun (uncurryFun G) = G := by
  have hobj : ∀ c : C.Obj, curryObj (uncurryFun G) c = G.obj c := fun c => by
    apply strict2Functor_ext
    · rfl
    · intro a a' u
      dsimp [curryObj, uncurryFun]
      rw [G.map1_id c]
      exact heq_of_eq (B.id1_comp1 _)
    · intro a a' u u' φ
      dsimp [curryObj, uncurryFun]
      have h1 : HEq (B.hcomp ((G.map2 (C.id2 (C.id1 c))).comp a') ((G.obj c).map2 φ))
          (B.hcomp (B.id2 (B.id1 ((G.obj c).obj a'))) ((G.obj c).map2 φ)) := by
        have hid := G.map2_id (C.id1 c)
        have hcomp : ∀ {t1 t2 : Strict2NatTrans (G.obj c) (G.obj c)} (ht : t1 = t2)
            (m1 : Modification t1 t1) (m2 : Modification t2 t2), HEq m1 m2 →
            HEq (m1.comp a') (m2.comp a') := by
          intro t1 t2 ht m1 m2 hm; subst ht; cases eq_of_heq hm; rfl
        have hm := hcomp (G.map1_id c) (G.map2 (C.id2 (C.id1 c))) (modId (natTransId (G.obj c)))
          ((heq_of_eq hid).trans (by
            have h0 := G.map1_id c
            exact (by
              have hidm : ∀ {t1 t2 : Strict2NatTrans (G.obj c) (G.obj c)} (ht : t1 = t2),
                  HEq (modId t1) (modId t2) := by intro t1 t2 ht; subst ht; rfl
              exact hidm h0)))
        exact hcomp_heq
          (congrArg (fun t : Strict2NatTrans (G.obj c) (G.obj c) => t.app a') (G.map1_id c))
          (congrArg (fun t : Strict2NatTrans (G.obj c) (G.obj c) => t.app a') (G.map1_id c))
          rfl rfl hm HEq.rfl
      exact h1.trans (B.id1_hcomp ((G.obj c).map2 φ))
  apply strict2Functor_ext
  · funext c; exact hobj c
  · intro c c' f
    exact strict2NatTrans_heq (hobj c) (hobj c') (fun a => by
      dsimp [curryFun, curryMap1, uncurryFun]
      rw [(G.obj c).map1_id a]
      exact heq_of_eq (B.comp1_id1 _))
  · intro c c' f f' γ
    exact modification_heq (hobj c) (hobj c')
      (strict2NatTrans_heq (hobj c) (hobj c') (fun a => by
        dsimp [curryFun, curryMap1, uncurryFun]; rw [(G.obj c).map1_id a]; exact heq_of_eq (B.comp1_id1 _)))
      (strict2NatTrans_heq (hobj c) (hobj c') (fun a => by
        dsimp [curryFun, curryMap1, uncurryFun]; rw [(G.obj c).map1_id a]; exact heq_of_eq (B.comp1_id1 _)))
      (fun a => by
        dsimp [curryFun, curryMap2, uncurryFun]
        have h1 : HEq (B.hcomp ((G.map2 γ).comp a) ((G.obj c).map2 (A.id2 (A.id1 a))))
            (B.hcomp ((G.map2 γ).comp a) (B.id2 (B.id1 ((G.obj c).obj a)))) :=
          hcomp_heq rfl rfl ((G.obj c).map1_id a) ((G.obj c).map1_id a) HEq.rfl
            ((heq_of_eq ((G.obj c).map2_id (A.id1 a))).trans (id2_heq ((G.obj c).map1_id a)))
        exact h1.trans (B.hcomp_id1 ((G.map2 γ).comp a)))

private def curryEquiv (C A B : Strict2Cat.{u}) :
    Strict2Functor (Prod2Cat C A) B ≃ Strict2Functor C (Hom2Cat A B) where
  toFun := curryFun
  invFun := uncurryFun
  left_inv := uncurry_curry
  right_inv := curry_uncurry

-- Enriched strict 2-isomorphism [C × A, B] ≅ [C, [A, B]]
private def curryNat {C A B : Strict2Cat.{u}} {F1 F2 : Strict2Functor (Prod2Cat C A) B}
    (α : Strict2NatTrans F1 F2) : Strict2NatTrans (curryFun F1) (curryFun F2) where
  app := fun c =>
    { app := fun a => α.app (c, a)
      nat1 := fun {a a'} u => α.nat1 (a := (c, a)) (a' := (c, a')) (C.id1 c, u)
      nat2 := fun {a a' u u'} φ => α.nat2 (a := (c, a)) (a' := (c, a')) (u := (C.id1 c, u)) (u' := (C.id1 c, u')) (C.id2 (C.id1 c), φ) }
  nat1 := fun {c c'} f => strict2NatTrans_ext (fun a => α.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))
  nat2 := fun {c c' f f'} γ =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => α.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))))
      (heq_of_eq (strict2NatTrans_ext (fun a => α.nat1 (a := (c, a)) (a' := (c', a)) (f', A.id1 a))))
      (fun a => α.nat2 (a := (c, a)) (a' := (c', a)) (u := (f, A.id1 a)) (u' := (f', A.id1 a)) (γ, A.id2 (A.id1 a)))

private def uncurryNat {C A B : Strict2Cat.{u}} {G1 G2 : Strict2Functor C (Hom2Cat A B)}
    (β : Strict2NatTrans G1 G2) : Strict2NatTrans (uncurryFun G1) (uncurryFun G2) where
  app := fun X => (β.app X.1).app X.2
  nat1 := fun {X Y} p => by
    dsimp [uncurryFun]
    have hC := congrArg (fun t : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1) => t.app Y.2) (β.nat1 p.1)
    dsimp [Hom2Cat, natTransComp] at hC
    rw [← B.comp1_assoc, hC, B.comp1_assoc, (β.app X.1).nat1 p.2, ← B.comp1_assoc]
  nat2 := fun {X Y p p'} η => by
    dsimp [uncurryFun]
    have hC : HEq (B.hcomp (B.id2 ((β.app Y.1).app Y.2)) ((G1.map2 η.1).comp Y.2))
        (B.hcomp ((G2.map2 η.1).comp Y.2) (B.id2 ((β.app X.1).app Y.2))) := by
      have h := β.nat2 η.1
      have hcomp : ∀ {u1 u2 v1 v2 : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1)}
          (hu : u1 = u2) (hv : v1 = v2) (m1 : Modification u1 v1) (m2 : Modification u2 v2),
          HEq m1 m2 → HEq (m1.comp Y.2) (m2.comp Y.2) := by
        intro u1 u2 v1 v2 hu hv m1 m2 hm; subst hu; subst hv; cases eq_of_heq hm; rfl
      exact hcomp (β.nat1 p.1) (β.nat1 p'.1) _ _ h
    have hC1 := congrArg (fun t : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1) => t.app Y.2) (β.nat1 p.1)
    have hC1' := congrArg (fun t : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1) => t.app Y.2) (β.nat1 p'.1)
    dsimp [Hom2Cat, natTransComp] at hC1 hC1'
    have s1 := (B.hcomp_assoc (B.id2 ((β.app Y.1).app Y.2)) ((G1.map2 η.1).comp Y.2) ((G1.obj X.1).map2 η.2)).symm
    have s2 : HEq (B.hcomp (B.hcomp (B.id2 ((β.app Y.1).app Y.2)) ((G1.map2 η.1).comp Y.2)) ((G1.obj X.1).map2 η.2))
        (B.hcomp (B.hcomp ((G2.map2 η.1).comp Y.2) (B.id2 ((β.app X.1).app Y.2))) ((G1.obj X.1).map2 η.2)) :=
      hcomp_heq hC1 hC1' rfl rfl hC HEq.rfl
    have s3 := B.hcomp_assoc ((G2.map2 η.1).comp Y.2) (B.id2 ((β.app X.1).app Y.2)) ((G1.obj X.1).map2 η.2)
    have s4 : HEq (B.hcomp ((G2.map2 η.1).comp Y.2) (B.hcomp (B.id2 ((β.app X.1).app Y.2)) ((G1.obj X.1).map2 η.2)))
        (B.hcomp ((G2.map2 η.1).comp Y.2) (B.hcomp ((G2.obj X.1).map2 η.2) (B.id2 ((β.app X.1).app X.2)))) :=
      hcomp_heq rfl rfl ((β.app X.1).nat1 p.2) ((β.app X.1).nat1 p'.2) HEq.rfl ((β.app X.1).nat2 η.2)
    have s5 := (B.hcomp_assoc ((G2.map2 η.1).comp Y.2) ((G2.obj X.1).map2 η.2) (B.id2 ((β.app X.1).app X.2))).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private def curryMod {C A B : Strict2Cat.{u}} {F1 F2 : Strict2Functor (Prod2Cat C A) B}
    {α1 α2 : Strict2NatTrans F1 F2} (Ξ : Modification α1 α2) :
    Modification (curryNat α1) (curryNat α2) where
  comp := fun c =>
    { comp := fun a => Ξ.comp (c, a)
      mod_nat := fun {a a'} u => Ξ.mod_nat (a := (c, a)) (a' := (c, a')) (C.id1 c, u) }
  mod_nat := fun {c c'} f =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => α1.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))))
      (heq_of_eq (strict2NatTrans_ext (fun a => α2.nat1 (a := (c, a)) (a' := (c', a)) (f, A.id1 a))))
      (fun a => Ξ.mod_nat (a := (c, a)) (a' := (c', a)) (f, A.id1 a))

private def uncurryMod {C A B : Strict2Cat.{u}} {G1 G2 : Strict2Functor C (Hom2Cat A B)}
    {β1 β2 : Strict2NatTrans G1 G2} (Θ : Modification β1 β2) :
    Modification (uncurryNat β1) (uncurryNat β2) where
  comp := fun X => (Θ.comp X.1).comp X.2
  mod_nat := fun {X Y} p => by
    dsimp [uncurryNat, uncurryFun]
    have hC : HEq (B.hcomp ((Θ.comp Y.1).comp Y.2) (B.id2 ((G1.map1 p.1).app Y.2)))
        (B.hcomp (B.id2 ((G2.map1 p.1).app Y.2)) ((Θ.comp X.1).comp Y.2)) := by
      have h := Θ.mod_nat p.1
      have hcomp : ∀ {u1 u2 v1 v2 : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1)}
          (hu : u1 = u2) (hv : v1 = v2) (m1 : Modification u1 v1) (m2 : Modification u2 v2),
          HEq m1 m2 → HEq (m1.comp Y.2) (m2.comp Y.2) := by
        intro u1 u2 v1 v2 hu hv m1 m2 hm; subst hu; subst hv; cases eq_of_heq hm; rfl
      exact hcomp (β1.nat1 p.1) (β2.nat1 p.1) _ _ h
    have hC1 := congrArg (fun t : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1) => t.app Y.2) (β1.nat1 p.1)
    have hC2 := congrArg (fun t : Strict2NatTrans (G1.obj X.1) (G2.obj Y.1) => t.app Y.2) (β2.nat1 p.1)
    dsimp [Hom2Cat, natTransComp] at hC1 hC2
    have s1 : HEq (B.hcomp ((Θ.comp Y.1).comp Y.2) (B.id2 (B.comp1 ((G1.map1 p.1).app Y.2) ((G1.obj X.1).map1 p.2))))
        (B.hcomp ((Θ.comp Y.1).comp Y.2) (B.hcomp (B.id2 ((G1.map1 p.1).app Y.2)) (B.id2 ((G1.obj X.1).map1 p.2)))) :=
      hcomp_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (B.hcomp_id2 _ _).symm)
    have s2 := (B.hcomp_assoc ((Θ.comp Y.1).comp Y.2) (B.id2 ((G1.map1 p.1).app Y.2)) (B.id2 ((G1.obj X.1).map1 p.2))).symm
    have s3 : HEq (B.hcomp (B.hcomp ((Θ.comp Y.1).comp Y.2) (B.id2 ((G1.map1 p.1).app Y.2))) (B.id2 ((G1.obj X.1).map1 p.2)))
        (B.hcomp (B.hcomp (B.id2 ((G2.map1 p.1).app Y.2)) ((Θ.comp X.1).comp Y.2)) (B.id2 ((G1.obj X.1).map1 p.2))) :=
      hcomp_heq hC1 hC2 rfl rfl hC HEq.rfl
    have s4 := B.hcomp_assoc (B.id2 ((G2.map1 p.1).app Y.2)) ((Θ.comp X.1).comp Y.2) (B.id2 ((G1.obj X.1).map1 p.2))
    have s5 : HEq (B.hcomp (B.id2 ((G2.map1 p.1).app Y.2)) (B.hcomp ((Θ.comp X.1).comp Y.2) (B.id2 ((G1.obj X.1).map1 p.2))))
        (B.hcomp (B.id2 ((G2.map1 p.1).app Y.2)) (B.hcomp (B.id2 ((G2.obj X.1).map1 p.2)) ((Θ.comp X.1).comp X.2))) :=
      hcomp_heq rfl rfl ((β1.app X.1).nat1 p.2) ((β2.app X.1).nat1 p.2) HEq.rfl ((Θ.comp X.1).mod_nat p.2)
    have s6 := (B.hcomp_assoc (B.id2 ((G2.map1 p.1).app Y.2)) (B.id2 ((G2.obj X.1).map1 p.2)) ((Θ.comp X.1).comp X.2)).symm
    have s7 : HEq (B.hcomp (B.hcomp (B.id2 ((G2.map1 p.1).app Y.2)) (B.id2 ((G2.obj X.1).map1 p.2))) ((Θ.comp X.1).comp X.2))
        (B.hcomp (B.id2 (B.comp1 ((G2.map1 p.1).app Y.2) ((G2.obj X.1).map1 p.2))) ((Θ.comp X.1).comp X.2)) :=
      hcomp_heq rfl rfl rfl rfl (heq_of_eq (B.hcomp_id2 _ _)) HEq.rfl
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

private def curry2CatIso (C A B : Strict2Cat.{u}) :
    Strict2CatIso (Hom2Cat (Prod2Cat C A) B) (Hom2Cat C (Hom2Cat A B)) where
  toFun :=
    { obj := curryFun
      map1 := curryNat
      map1_id := fun F => strict2NatTrans_ext (fun c => strict2NatTrans_ext (fun a => rfl))
      map1_comp := fun β α => strict2NatTrans_ext (fun c => strict2NatTrans_ext (fun a => rfl))
      map2 := curryMod
      map2_id := fun α => modification_ext (fun c => modification_ext (fun a => rfl))
      map2_vcomp := fun Θ Ξ => modification_ext (fun c => modification_ext (fun a => rfl))
      map2_hcomp := fun Θ Ξ => HEq.rfl }
  invFun :=
    { obj := uncurryFun
      map1 := uncurryNat
      map1_id := fun G => strict2NatTrans_ext (fun X => rfl)
      map1_comp := fun β α => strict2NatTrans_ext (fun X => rfl)
      map2 := uncurryMod
      map2_id := fun β => modification_ext (fun X => rfl)
      map2_vcomp := fun Θ₂ Θ₁ => modification_ext (fun X => rfl)
      map2_hcomp := fun Θ₂ Θ₁ => HEq.rfl }
  left_inv_obj := uncurry_curry
  right_inv_obj := curry_uncurry
  left_inv_map1 := fun {F1 F2} α =>
    strict2NatTrans_heq (uncurry_curry F1) (uncurry_curry F2) (fun X => HEq.rfl)
  right_inv_map1 := fun {G1 G2} β =>
    strict2NatTrans_heq (curry_uncurry G1) (curry_uncurry G2) (fun c =>
      strict2NatTrans_heq
        (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
        (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
        (fun a => HEq.rfl))
  left_inv_map2 := fun {F1 F2 α1 α2} Ξ =>
    modification_heq (uncurry_curry F1) (uncurry_curry F2)
      (strict2NatTrans_heq (uncurry_curry F1) (uncurry_curry F2) (fun _ => HEq.rfl))
      (strict2NatTrans_heq (uncurry_curry F1) (uncurry_curry F2) (fun _ => HEq.rfl))
      (fun X => HEq.rfl)
  right_inv_map2 := fun {G1 G2 β1 β2} Θ =>
    modification_heq (curry_uncurry G1) (curry_uncurry G2)
      (strict2NatTrans_heq (curry_uncurry G1) (curry_uncurry G2) (fun c =>
        strict2NatTrans_heq
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
          (fun _ => HEq.rfl)))
      (strict2NatTrans_heq (curry_uncurry G1) (curry_uncurry G2) (fun c =>
        strict2NatTrans_heq
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
          (fun _ => HEq.rfl)))
      (fun c =>
        modification_heq
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
          (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
          (strict2NatTrans_heq
            (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
            (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
            (fun _ => HEq.rfl))
          (strict2NatTrans_heq
            (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G1))
            (congrArg (fun T : Strict2Functor C (Hom2Cat A B) => T.obj c) (curry_uncurry G2))
            (fun _ => HEq.rfl))
          (fun a => HEq.rfl))

-- ============================================================================
-- Section 5: Universal Bilinear 2-Functor Equivalence (Pushout/Interchange)
-- ============================================================================

private theorem bilinear_ext {C A B : Strict2Cat.{u}} {K1 K2 : Bilinear2Functor C A B}
    (hobj : K1.obj = K2.obj)
    (hm1L : ∀ a {c c'} (f : C.Hom c c'), HEq (K1.map1L a f) (K2.map1L a f))
    (hm2L : ∀ a {c c'} {f f' : C.Hom c c'} (γ : C.Cell f f'), HEq (K1.map2L a γ) (K2.map2L a γ))
    (hm1R : ∀ c {a a'} (u : A.Hom a a'), HEq (K1.map1R c u) (K2.map1R c u))
    (hm2R : ∀ c {a a'} {u u' : A.Hom a a'} (φ : A.Cell u u'), HEq (K1.map2R c φ) (K2.map2R c φ)) :
    K1 = K2 := by
  cases K1 with
  | mk o1 m1L1 _ _ m2L1 _ _ _ m1R1 _ _ m2R1 _ _ _ _ _ _ =>
    cases K2 with
    | mk o2 m1L2 _ _ m2L2 _ _ _ m1R2 _ _ m2R2 _ _ _ _ _ _ =>
      dsimp at hobj hm1L hm2L hm1R hm2R
      subst hobj
      have h1L : @m1L1 = @m1L2 := by funext a c c' f; exact eq_of_heq (hm1L a f)
      subst h1L
      have h2L : @m2L1 = @m2L2 := by funext a c c' f f' γ; exact eq_of_heq (hm2L a γ)
      subst h2L
      have h1R : @m1R1 = @m1R2 := by funext c a a' u; exact eq_of_heq (hm1R c u)
      subst h1R
      have h2R : @m2R1 = @m2R2 := by funext c a a' u u' φ; exact eq_of_heq (hm2R c φ)
      subst h2R
      rfl

private def curryToBilinear {C A B : Strict2Cat.{u}} (G : Strict2Functor C (Hom2Cat A B)) :
    Bilinear2Functor C A B where
  obj := fun c a => (G.obj c).obj a
  map1L := fun a {_ _} f => (G.map1 f).app a
  map1L_id := fun a c => congrArg (fun t : Strict2NatTrans (G.obj c) (G.obj c) => t.app a) (G.map1_id c)
  map1L_comp := fun a {_ _ _} g f =>
    congrArg (fun t : Strict2NatTrans (G.obj _) (G.obj _) => t.app a) (G.map1_comp g f)
  map2L := fun a {_ _ _ _} γ => (G.map2 γ).comp a
  map2L_id := fun a {_ _} f =>
    congrArg (fun m : Modification (G.map1 f) (G.map1 f) => m.comp a) (G.map2_id f)
  map2L_vcomp := fun a {_ _ _ _ _} β α =>
    congrArg (fun m : Modification (G.map1 _) (G.map1 _) => m.comp a) (G.map2_vcomp β α)
  map2L_hcomp := fun a {c0 _ c2 _ _ _ _} β α => by
    have h := G.map2_hcomp β α
    have hcomp : ∀ {u1 u2 v1 v2 : Strict2NatTrans (G.obj c0) (G.obj c2)}
        (hu : u1 = u2) (hv : v1 = v2) (m1 : Modification u1 v1) (m2 : Modification u2 v2),
        HEq m1 m2 → HEq (m1.comp a) (m2.comp a) := by
      intro u1 u2 v1 v2 hu hv m1 m2 hm; subst hu; subst hv; cases eq_of_heq hm; rfl
    exact hcomp (G.map1_comp _ _) (G.map1_comp _ _) _ _ h
  map1R := fun c {_ _} u => (G.obj c).map1 u
  map1R_id := fun c a => (G.obj c).map1_id a
  map1R_comp := fun c {_ _ _} v u => (G.obj c).map1_comp v u
  map2R := fun c {_ _ _ _} φ => (G.obj c).map2 φ
  map2R_id := fun c {_ _} u => (G.obj c).map2_id u
  map2R_vcomp := fun c {_ _ _ _ _} ψ φ => (G.obj c).map2_vcomp ψ φ
  map2R_hcomp := fun c {_ _ _ _ _ _ _} ψ φ => (G.obj c).map2_hcomp ψ φ
  interchange1 := fun {_ _ _ _} f u => (G.map1 f).nat1 u
  interchange12 := fun {_ _ _ _} f {_ _} φ => (G.map1 f).nat2 φ
  interchange21 := fun {_ _ _ _ _ _} γ u => (G.map2 γ).mod_nat u

private def bilinearToCurry {C A B : Strict2Cat.{u}} (K : Bilinear2Functor C A B) :
    Strict2Functor C (Hom2Cat A B) where
  obj := fun c =>
    { obj := K.obj c
      map1 := K.map1R c
      map1_id := K.map1R_id c
      map1_comp := K.map1R_comp c
      map2 := K.map2R c
      map2_id := K.map2R_id c
      map2_vcomp := K.map2R_vcomp c
      map2_hcomp := K.map2R_hcomp c }
  map1 := fun f =>
    { app := fun a => K.map1L a f
      nat1 := fun u => K.interchange1 f u
      nat2 := fun φ => K.interchange12 f φ }
  map1_id := fun c => strict2NatTrans_ext (fun a => K.map1L_id a c)
  map1_comp := fun g f => strict2NatTrans_ext (fun a => K.map1L_comp a g f)
  map2 := fun γ =>
    { comp := fun a => K.map2L a γ
      mod_nat := fun u => K.interchange21 γ u }
  map2_id := fun f => modification_ext (fun a => K.map2L_id a f)
  map2_vcomp := fun β α => modification_ext (fun a => K.map2L_vcomp a β α)
  map2_hcomp := fun g f =>
    modification_heq rfl rfl
      (heq_of_eq (strict2NatTrans_ext (fun a => K.map1L_comp a _ _)))
      (heq_of_eq (strict2NatTrans_ext (fun a => K.map1L_comp a _ _)))
      (fun a => K.map2L_hcomp a g f)

private def curryBilinearEquiv (C A B : Strict2Cat.{u}) :
    Strict2Functor C (Hom2Cat A B) ≃ Bilinear2Functor C A B where
  toFun := curryToBilinear
  invFun := bilinearToCurry
  left_inv := fun _ => strict2Functor_ext
    (funext fun _ => strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
    (fun _ => strict2NatTrans_heq
      (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
      (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
      (fun _ => HEq.rfl))
    (fun _ => modification_heq
      (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
      (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
      (strict2NatTrans_heq
        (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (fun _ => HEq.rfl))
      (strict2NatTrans_heq
        (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (strict2Functor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl))
        (fun _ => HEq.rfl))
      (fun _ => HEq.rfl))
  right_inv := fun _ => bilinear_ext rfl (fun _ {_ _} _ => HEq.rfl) (fun _ {_ _ _ _} _ => HEq.rfl)
    (fun _ {_ _} _ => HEq.rfl) (fun _ {_ _ _ _} _ => HEq.rfl)

-- ============================================================================
-- Section 6: Strict 2-Groupoids Hom2Gpd A B
-- ============================================================================

private def natTransInv {A B : Strict2Gpd.{u}} {F G : Strict2Functor A.to2Cat B.to2Cat}
    (α : Strict2NatTrans F G) : Strict2NatTrans G F where
  app := fun a => B.inv1 (α.app a)
  nat1 := fun {a a'} u => by
    have h := α.nat1 u
    calc B.to2Cat.comp1 (B.inv1 (α.app a')) (G.map1 u)
        = B.to2Cat.comp1 (B.to2Cat.comp1 (B.inv1 (α.app a')) (G.map1 u))
            (B.to2Cat.comp1 (α.app a) (B.inv1 (α.app a))) := by
            rw [B.comp1_inv1, B.to2Cat.comp1_id1]
      _ = B.to2Cat.comp1 (B.to2Cat.comp1 (B.inv1 (α.app a'))
            (B.to2Cat.comp1 (G.map1 u) (α.app a))) (B.inv1 (α.app a)) := by
            rw [← B.to2Cat.comp1_assoc, B.to2Cat.comp1_assoc (B.inv1 (α.app a'))]
      _ = B.to2Cat.comp1 (B.to2Cat.comp1 (B.inv1 (α.app a'))
            (B.to2Cat.comp1 (α.app a') (F.map1 u))) (B.inv1 (α.app a)) := by
            rw [← h]
      _ = B.to2Cat.comp1 (F.map1 u) (B.inv1 (α.app a)) := by
            rw [← B.to2Cat.comp1_assoc (B.inv1 (α.app a')), B.inv1_comp1, B.to2Cat.id1_comp1]
  nat2 := fun {a a' u u'} φ => by
    let C := B.to2Cat
    have hL1 : HEq (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ))
        (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ)) (C.id2 (C.id1 (G.obj a)))) :=
      (C.hcomp_id1 _).symm
    have hL2 : HEq (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ)) (C.id2 (C.id1 (G.obj a))))
        (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ))
          (C.hcomp (C.id2 (α.app a)) (C.id2 (B.inv1 (α.app a))))) :=
      hcomp_heq rfl rfl (B.comp1_inv1 (α.app a)).symm (B.comp1_inv1 (α.app a)).symm HEq.rfl
        ((id2_heq (B.comp1_inv1 (α.app a)).symm).trans (heq_of_eq (C.hcomp_id2 _ _).symm))
    have hL3 := (C.hcomp_assoc (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ))
      (C.id2 (α.app a)) (C.id2 (B.inv1 (α.app a)))).symm
    have hL4 : HEq (C.hcomp (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (G.map2 φ)) (C.id2 (α.app a)))
          (C.id2 (B.inv1 (α.app a))))
        (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.hcomp (G.map2 φ) (C.id2 (α.app a))))
          (C.id2 (B.inv1 (α.app a)))) :=
      hcomp_heq (C.comp1_assoc _ _ _) (C.comp1_assoc _ _ _) rfl rfl
        (C.hcomp_assoc (C.id2 (B.inv1 (α.app a'))) (G.map2 φ) (C.id2 (α.app a))) HEq.rfl
    have hL5 : HEq (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.hcomp (G.map2 φ) (C.id2 (α.app a))))
          (C.id2 (B.inv1 (α.app a))))
        (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.hcomp (C.id2 (α.app a')) (F.map2 φ)))
          (C.id2 (B.inv1 (α.app a)))) :=
      hcomp_heq (congrArg (C.comp1 _) (α.nat1 u).symm) (congrArg (C.comp1 _) (α.nat1 u').symm) rfl rfl
        (hcomp_heq rfl rfl (α.nat1 u).symm (α.nat1 u').symm HEq.rfl (α.nat2 φ).symm) HEq.rfl
    have hL6 : HEq (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.hcomp (C.id2 (α.app a')) (F.map2 φ)))
          (C.id2 (B.inv1 (α.app a))))
        (C.hcomp (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.id2 (α.app a'))) (F.map2 φ))
          (C.id2 (B.inv1 (α.app a)))) :=
      hcomp_heq (C.comp1_assoc _ _ _).symm (C.comp1_assoc _ _ _).symm rfl rfl
        (C.hcomp_assoc (C.id2 (B.inv1 (α.app a'))) (C.id2 (α.app a')) (F.map2 φ)).symm HEq.rfl
    have hL7 : HEq (C.hcomp (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.id2 (α.app a'))) (F.map2 φ))
          (C.id2 (B.inv1 (α.app a))))
        (C.hcomp (F.map2 φ) (C.id2 (B.inv1 (α.app a)))) := by
      have hid : HEq (C.hcomp (C.hcomp (C.id2 (B.inv1 (α.app a'))) (C.id2 (α.app a'))) (F.map2 φ))
          (F.map2 φ) :=
        (hcomp_heq (B.inv1_comp1 (α.app a')) (B.inv1_comp1 (α.app a')) rfl rfl
          ((heq_of_eq (C.hcomp_id2 _ _)).trans (id2_heq (B.inv1_comp1 (α.app a')))) HEq.rfl).trans
          (C.id1_hcomp (F.map2 φ))
      have heq1 : C.comp1 (C.comp1 (B.inv1 (α.app a')) (α.app a')) (F.map1 u) = F.map1 u := by
        rw [B.inv1_comp1, C.id1_comp1]
      have heq2 : C.comp1 (C.comp1 (B.inv1 (α.app a')) (α.app a')) (F.map1 u') = F.map1 u' := by
        rw [B.inv1_comp1, C.id1_comp1]
      exact hcomp_heq heq1 heq2 rfl rfl hid HEq.rfl
    exact hL1.trans (hL2.trans (hL3.trans (hL4.trans (hL5.trans (hL6.trans hL7)))))

private theorem inv2_heq {B : Strict2Gpd.{u}} {X Y : B.to2Cat.Obj}
    {f1 f2 g1 g2 : B.to2Cat.Hom X Y} (hf : f1 = f2) (hg : g1 = g2)
    {α1 : B.to2Cat.Cell f1 g1} {α2 : B.to2Cat.Cell f2 g2} (hα : HEq α1 α2) :
    HEq (B.inv2 α1) (B.inv2 α2) := by
  subst hf; subst hg; cases eq_of_heq hα; rfl

private theorem inv2_unique {B : Strict2Gpd.{u}} {X Y : B.to2Cat.Obj}
    {f g : B.to2Cat.Hom X Y} (α : B.to2Cat.Cell f g) (β : B.to2Cat.Cell g f)
    (h : B.to2Cat.vcomp β α = B.to2Cat.id2 f) : β = B.inv2 α := by
  calc β = B.to2Cat.vcomp β (B.to2Cat.id2 g) := (B.to2Cat.vcomp_id2 β).symm
    _ = B.to2Cat.vcomp β (B.to2Cat.vcomp α (B.inv2 α)) := by rw [B.vcomp_inv2]
    _ = B.to2Cat.vcomp (B.to2Cat.vcomp β α) (B.inv2 α) := (B.to2Cat.vcomp_assoc _ _ _).symm
    _ = B.inv2 α := by rw [h, B.to2Cat.id2_vcomp]

private def modInv {A B : Strict2Gpd.{u}} {F G : Strict2Functor A.to2Cat B.to2Cat}
    {α β : Strict2NatTrans F G} (Ξ : Modification α β) : Modification β α where
  comp := fun a => B.inv2 (Ξ.comp a)
  mod_nat := fun {a a'} u => by
    have hL : B.to2Cat.hcomp (B.inv2 (Ξ.comp a')) (B.to2Cat.id2 (F.map1 u)) =
        B.inv2 (B.to2Cat.hcomp (Ξ.comp a') (B.to2Cat.id2 (F.map1 u))) := by
      apply inv2_unique
      rw [B.to2Cat.interchange, B.inv2_vcomp, B.to2Cat.id2_vcomp, B.to2Cat.hcomp_id2]
    have hR : B.to2Cat.hcomp (B.to2Cat.id2 (G.map1 u)) (B.inv2 (Ξ.comp a)) =
        B.inv2 (B.to2Cat.hcomp (B.to2Cat.id2 (G.map1 u)) (Ξ.comp a)) := by
      apply inv2_unique
      rw [B.to2Cat.interchange, B.to2Cat.id2_vcomp, B.inv2_vcomp, B.to2Cat.hcomp_id2]
    exact (heq_of_eq hL).trans
      ((inv2_heq (α.nat1 u) (β.nat1 u) (Ξ.mod_nat u)).trans (heq_of_eq hR.symm))

private def Hom2Gpd (A B : Strict2Gpd.{u}) : Strict2Gpd.{u} where
  to2Cat := Hom2Cat A.to2Cat B.to2Cat
  inv1 := natTransInv
  inv1_comp1 := fun α => strict2NatTrans_ext (fun a => B.inv1_comp1 (α.app a))
  comp1_inv1 := fun α => strict2NatTrans_ext (fun a => B.comp1_inv1 (α.app a))
  inv2 := modInv
  inv2_vcomp := fun Ξ => modification_ext (fun a => B.inv2_vcomp (Ξ.comp a))
  vcomp_inv2 := fun Ξ => modification_ext (fun a => B.vcomp_inv2 (Ξ.comp a))

-- ============================================================================
-- Section 7: Non-Degenerate Positive & Negative Witnesses
-- ============================================================================

private def constW2 (b : Bool) : Strict2Functor Walking2Cell Walking2Cell where
  obj := fun _ => b
  map1 := fun _ => W2Hom.id b
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun _ => PUnit.unit
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => HEq.rfl

private def constW2Nat (b : Bool) : Strict2NatTrans (constW2 false) (constW2 true) where
  app := fun _ => W2Hom.arr b
  nat1 := fun _ => rfl
  nat2 := fun _ => HEq.rfl

private def constW2Mod : Modification (constW2Nat false) (constW2Nat true) where
  comp := fun _ => ⟨Or.inr ⟨rfl, rfl⟩⟩
  mod_nat := fun _ => HEq.rfl

private theorem walking2Cell_witness :
    ∃ (H : Strict2Cat.{0}), Nonempty (IsInternalHom2Cat Walking2Cell Walking2Cell H) ∧
      (∃ x y : H.Obj, x ≠ y) ∧
      (∃ (x y : H.Obj) (p q : H.Hom x y), p ≠ q ∧ Nonempty (H.Cell p q)) := by
  refine ⟨Hom2Cat Walking2Cell Walking2Cell, ⟨canonicalIsInternalHom _ _⟩, ?_, ?_⟩
  · refine ⟨constW2 false, constW2 true, fun h => ?_⟩
    have h0 := congrArg (fun F : Strict2Functor Walking2Cell Walking2Cell => F.obj false) h
    exact Bool.noConfusion h0
  · refine ⟨constW2 false, constW2 true, constW2Nat false, constW2Nat true, ?_, ⟨constW2Mod⟩⟩
    intro h
    have h0 := congrArg (fun α : Strict2NatTrans (constW2 false) (constW2 true) => α.app false) h
    cases h0

private def idBool2GpdFun : Strict2Functor Bool2Gpd.to2Cat Bool2Gpd.to2Cat where
  obj := fun x => x
  map1 := fun f => f
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun α => α
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => HEq.rfl

private def flipNatBool2Gpd : Strict2NatTrans idBool2GpdFun idBool2GpdFun where
  app := fun _ => true
  nat1 := fun u => by cases u <;> rfl
  nat2 := fun {_ _ u _} φ => by rcases φ with ⟨⟨h⟩, b⟩; subst h; cases u <;> cases b <;> rfl

private def flipModBool2Gpd :
    Modification (natTransId idBool2GpdFun) (natTransId idBool2GpdFun) where
  comp := fun _ => (⟨rfl⟩, true)
  mod_nat := fun u => by cases u <;> rfl

private theorem bool2Gpd_witness :
    ∃ (H : Strict2Gpd.{0}), Nonempty (IsInternalHom2Cat Bool2Gpd.to2Cat Bool2Gpd.to2Cat H.to2Cat) ∧
      (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x), p ≠ H.to2Cat.id1 x) ∧
      (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x) (ξ : H.to2Cat.Cell p p), ξ ≠ H.to2Cat.id2 p) := by
  refine ⟨Hom2Gpd Bool2Gpd Bool2Gpd, ⟨canonicalIsInternalHom _ _⟩, ?_, ?_⟩
  · refine ⟨idBool2GpdFun, flipNatBool2Gpd, fun h => ?_⟩
    have h0 := congrArg (fun α : Strict2NatTrans idBool2GpdFun idBool2GpdFun => α.app PUnit.unit) h
    exact Bool.noConfusion h0
  · refine ⟨idBool2GpdFun, natTransId idBool2GpdFun, flipModBool2Gpd, fun h => ?_⟩
    have h0 := congrArg (fun Ξ : Modification (natTransId idBool2GpdFun) (natTransId idBool2GpdFun) =>
      (Ξ.comp PUnit.unit).2) h
    exact Bool.noConfusion h0

private def sqObjOf (c a : Bool) : SqObj :=
  match c, a with
  | false, false => .s00
  | false, true => .s01
  | true, false => .s10
  | true, true => .s11

private def sqLeftFun (a : Bool) : Strict2Functor WalkingArrow NonCommSquare2Cat where
  obj := fun c => sqObjOf c a
  map1 := fun {c c'} f =>
    match a, c, c', f with
    | false, false, false, _ => .id .s00
    | false, true, true, _ => .id .s10
    | false, false, true, _ => .left
    | false, true, false, ⟨h⟩ => False.elim (by rcases h with h1 | ⟨h1, _⟩ <;> cases h1)
    | true, false, false, _ => .id .s01
    | true, true, true, _ => .id .s11
    | true, false, true, _ => .right
    | true, true, false, ⟨h⟩ => False.elim (by rcases h with h1 | ⟨h1, _⟩ <;> cases h1)
  map1_id := fun c => by cases a <;> cases c <;> rfl
  map1_comp := fun {c0 c1 c2} g f => by
    cases a <;> cases c0 <;> cases c1 <;> cases c2 <;>
      solve | rfl | (rcases f.down with h | ⟨h, _⟩ <;> cases h) | (rcases g.down with h | ⟨h, _⟩ <;> cases h)
  map2 := fun α => ⟨⟨by cases α.down.down; rfl⟩⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun {c0 c1 c2 g g' f f'} β α => by
    rcases β with ⟨⟨hβ⟩⟩; rcases α with ⟨⟨hα⟩⟩; subst hβ; subst hα
    cases a <;> cases c0 <;> cases c1 <;> cases c2 <;>
      solve | rfl | (rcases f.down with h | ⟨h, _⟩ <;> cases h) | (rcases g.down with h | ⟨h, _⟩ <;> cases h)

private def sqRightFun (c : Bool) : Strict2Functor WalkingArrow NonCommSquare2Cat where
  obj := fun a => sqObjOf c a
  map1 := fun {a a'} u =>
    match c, a, a', u with
    | false, false, false, _ => .id .s00
    | false, true, true, _ => .id .s01
    | false, false, true, _ => .top
    | false, true, false, ⟨h⟩ => False.elim (by rcases h with h1 | ⟨h1, _⟩ <;> cases h1)
    | true, false, false, _ => .id .s10
    | true, true, true, _ => .id .s11
    | true, false, true, _ => .bot
    | true, true, false, ⟨h⟩ => False.elim (by rcases h with h1 | ⟨h1, _⟩ <;> cases h1)
  map1_id := fun a => by cases c <;> cases a <;> rfl
  map1_comp := fun {a0 a1 a2} v u => by
    cases c <;> cases a0 <;> cases a1 <;> cases a2 <;>
      solve | rfl | (rcases u.down with h | ⟨h, _⟩ <;> cases h) | (rcases v.down with h | ⟨h, _⟩ <;> cases h)
  map2 := fun α => ⟨⟨by cases α.down.down; rfl⟩⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun {a0 a1 a2 v v' u u'} β α => by
    rcases β with ⟨⟨hβ⟩⟩; rcases α with ⟨⟨hα⟩⟩; subst hβ; subst hα
    cases c <;> cases a0 <;> cases a1 <;> cases a2 <;>
      solve | rfl | (rcases u.down with h | ⟨h, _⟩ <;> cases h) | (rcases v.down with h | ⟨h, _⟩ <;> cases h)

private theorem nonCommSquare_witness :
    ∃ (left : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat)
      (right : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat),
      (∀ c a : WalkingArrow.Obj, (left a).obj c = (right c).obj a) ∧
      ¬ ∃ (F : Strict2Functor (Prod2Cat WalkingArrow WalkingArrow) NonCommSquare2Cat),
          (∀ c a : WalkingArrow.Obj, F.obj (c, a) = (left a).obj c) ∧
          (∀ (a c c' : WalkingArrow.Obj) (f : WalkingArrow.Hom c c'),
            HEq (F.map1 (X := (c, a)) (Y := (c', a)) (f, WalkingArrow.id1 a)) ((left a).map1 f)) ∧
          (∀ (c a a' : WalkingArrow.Obj) (u : WalkingArrow.Hom a a'),
            HEq (F.map1 (X := (c, a)) (Y := (c, a')) (WalkingArrow.id1 c, u)) ((right c).map1 u)) := by
  refine ⟨sqLeftFun, sqRightFun, fun _ _ => rfl, ?_⟩
  rintro ⟨F, hobj, hL, hR⟩
  let arr : WalkingArrow.Hom false true := ⟨Or.inr ⟨rfl, rfl⟩⟩
  have h1 := (F.map1_comp (X := (false, false)) (Y := (false, true)) (Z := (true, true))
    (arr, WalkingArrow.id1 true) (WalkingArrow.id1 false, arr)).symm
  have h2 := F.map1_comp (X := (false, false)) (Y := (true, false)) (Z := (true, true))
    (WalkingArrow.id1 true, arr) (arr, WalkingArrow.id1 false)
  have hcomm : NonCommSquare2Cat.comp1
      (F.map1 (X := (false, true)) (Y := (true, true)) (arr, WalkingArrow.id1 true))
      (F.map1 (X := (false, false)) (Y := (false, true)) (WalkingArrow.id1 false, arr)) =
      NonCommSquare2Cat.comp1
      (F.map1 (X := (true, false)) (Y := (true, true)) (WalkingArrow.id1 true, arr))
      (F.map1 (X := (false, false)) (Y := (true, false)) (arr, WalkingArrow.id1 false)) :=
    h1.trans h2
  have hLHS : HEq (NonCommSquare2Cat.comp1
      (F.map1 (X := (false, true)) (Y := (true, true)) (arr, WalkingArrow.id1 true))
      (F.map1 (X := (false, false)) (Y := (false, true)) (WalkingArrow.id1 false, arr)))
      SqHom.diagTop :=
    comp1_heq (hobj false false) (hobj false true) (hobj true true)
      (hL true false true arr) (hR false false true arr)
  have hRHS : HEq (NonCommSquare2Cat.comp1
      (F.map1 (X := (true, false)) (Y := (true, true)) (WalkingArrow.id1 true, arr))
      (F.map1 (X := (false, false)) (Y := (true, false)) (arr, WalkingArrow.id1 false)))
      SqHom.diagBot :=
    comp1_heq (hobj false false) (hobj true false) (hobj true true)
      (hR true false true arr) (hL false false true arr)
  have hneq : SqHom.diagTop = SqHom.diagBot :=
    eq_of_heq (hLHS.symm.trans ((heq_of_eq hcomm).trans hRHS))
  cases hneq

end OMA_mo_474549_Proof

theorem OMA.solution : type_of% @OMA.S_mo_474549.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B
    refine ⟨OMA_mo_474549_Proof.Hom2Cat A B,
      OMA_mo_474549_Proof.canonicalIsInternalHom A B, ?_, ?_⟩
    · refine ⟨fun C => OMA_mo_474549_Proof.curryEquiv C A B,
        fun _ _ _ _ => rfl, fun _ _ _ _ => by rfl⟩
    · intro C HCA HCH ihCA ihCH
      exact ⟨OMA_mo_474549_Proof.isoTrans
        (OMA_mo_474549_Proof.isoOfIsInternalHom ihCA)
        (OMA_mo_474549_Proof.isoTrans
          (OMA_mo_474549_Proof.curry2CatIso C A B)
          (OMA_mo_474549_Proof.isoSymm (OMA_mo_474549_Proof.isoOfIsInternalHom ihCH)))⟩
  · intro C A B
    exact ⟨(OMA_mo_474549_Proof.curryEquiv C A B).trans
      (OMA_mo_474549_Proof.curryBilinearEquiv C A B), fun _ _ _ => by rfl⟩
  · intro A B
    refine ⟨OMA_mo_474549_Proof.Hom2Gpd A B,
      OMA_mo_474549_Proof.canonicalIsInternalHom A.to2Cat B.to2Cat, ?_⟩
    intro C
    exact ⟨OMA_mo_474549_Proof.curryEquiv C.to2Cat A.to2Cat B.to2Cat, fun _ _ _ => by rfl⟩
  · exact ⟨OMA_mo_474549_Proof.walking2Cell_witness,
      OMA_mo_474549_Proof.bool2Gpd_witness,
      OMA_mo_474549_Proof.nonCommSquare_witness⟩
