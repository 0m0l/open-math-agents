import OMAStatements.S_mo_389710

/-!
# Proof of OMA.S_mo_389710.main (Strictifying Monoidal 2-Functors, Target Unchanged)

Purely constructive proof (zero `Classical.choice`):
1. Given any strong monoidal 2-functor `F : C -> D` between strict monoidal 2-categories,
   construct the list-replacement strict monoidal 2-category `listRep C` (objects `List C.Obj`,
   tensor `List.append`, unit `[]`, 1-cells and 2-cells pulled back along `evalObj : List C.Obj -> C.Obj`).
2. Prove `evalFunctor C : listRep C -> C` is a strict monoidal 2-equivalence.
3. Construct the coherence isomorphism `phi L : evalD F L -> F(evalObj C L)` by recursion on `L`
   and prove `phi (L₁ ++ L₂) = mu (evalObj C L₁) (evalObj C L₂) ∘ (phi L₁ ⊗ phi L₂)` by induction
   on `L₁`, deducing `phiInv (L₁ ++ L₂)` by uniqueness of inverses.
4. Conjugate `F` on 1-cells and 2-cells by `phi` / `phiInv` to obtain a **strict** monoidal
   2-functor `strictF : listRep C -> D` into the **same** unchanged target `D` with `strictF ≅ F ∘ E`.
5. Exhibit a concrete non-strict strong monoidal 2-functor `unitMonTwoCat -> boolChaosMonTwoCat`.
-/

open OMA.S_mo_389710

namespace OMA.P_mo_389710

private lemma comp1_congr {C : StrictMonTwoCat} {g₁ g₂ f₁ f₂ : C.One}
    {h₁ : C.dom1 g₁ = C.cod1 f₁} {h₂ : C.dom1 g₂ = C.cod1 f₂}
    (hg : g₁ = g₂) (hf : f₁ = f₂) : C.comp1 g₁ f₁ h₁ = C.comp1 g₂ f₂ h₂ := by
  subst hg; subst hf; rfl

private lemma vcomp_congr {C : StrictMonTwoCat} {β₁ β₂ α₁ α₂ : C.Two}
    {h₁ : C.dom2 β₁ = C.cod2 α₁} {h₂ : C.dom2 β₂ = C.cod2 α₂}
    (hβ : β₁ = β₂) (hα : α₁ = α₂) : C.vcomp β₁ α₁ h₁ = C.vcomp β₂ α₂ h₂ := by
  subst hβ; subst hα; rfl

private lemma hcomp_congr {C : StrictMonTwoCat} {β₁ β₂ α₁ α₂ : C.Two}
    {h₁ : C.dom1 (C.dom2 β₁) = C.cod1 (C.dom2 α₁)}
    {h₂ : C.dom1 (C.dom2 β₂) = C.cod1 (C.dom2 α₂)}
    (hβ : β₁ = β₂) (hα : α₁ = α₂) : C.hcomp β₁ α₁ h₁ = C.hcomp β₂ α₂ h₂ := by
  subst hβ; subst hα; rfl

/-! ### 1. List-replacement strict monoidal 2-category `listRep C` -/

private def evalObj (C : StrictMonTwoCat) : List C.Obj → C.Obj
  | [] => C.unit
  | x :: xs => C.tensorObj x (evalObj C xs)

private theorem evalObj_append (C : StrictMonTwoCat) (L₁ L₂ : List C.Obj) :
    evalObj C (L₁ ++ L₂) = C.tensorObj (evalObj C L₁) (evalObj C L₂) := by
  induction L₁ with
  | nil => exact (C.unit_tensorObj (evalObj C L₂)).symm
  | cons x xs ih =>
    change C.tensorObj x (evalObj C (xs ++ L₂)) = C.tensorObj (C.tensorObj x (evalObj C xs)) (evalObj C L₂)
    rw [ih, C.tensorObj_assoc]

private structure LOne (C : StrictMonTwoCat) where
  dom : List C.Obj
  cod : List C.Obj
  val : C.One
  hdom : C.dom1 val = evalObj C dom
  hcod : C.cod1 val = evalObj C cod

private theorem LOne.ext {C : StrictMonTwoCat} {f g : LOne C}
    (hd : f.dom = g.dom) (hc : f.cod = g.cod) (hv : f.val = g.val) : f = g := by
  cases f; cases g; simp only [LOne.mk.injEq]; exact ⟨hd, hc, hv⟩

private structure LTwo (C : StrictMonTwoCat) where
  dom : LOne C
  cod : LOne C
  val : C.Two
  hdom : C.dom2 val = dom.val
  hcod : C.cod2 val = cod.val
  hdom_eq : dom.dom = cod.dom
  hcod_eq : dom.cod = cod.cod

private theorem LTwo.ext {C : StrictMonTwoCat} {α β : LTwo C}
    (hd : α.dom = β.dom) (hc : α.cod = β.cod) (hv : α.val = β.val) : α = β := by
  cases α; cases β; simp only [LTwo.mk.injEq]; exact ⟨hd, hc, hv⟩

private def listRep (C : StrictMonTwoCat) : StrictMonTwoCat where
  Obj := List C.Obj
  One := LOne C
  Two := LTwo C
  dom1 f := f.dom
  cod1 f := f.cod
  id1 L := ⟨L, L, C.id1 (evalObj C L), C.dom1_id1 _, C.cod1_id1 _⟩
  comp1 g f h :=
    ⟨f.dom, g.cod, C.comp1 g.val f.val (g.hdom.trans ((congrArg (evalObj C) h).trans f.hcod.symm)),
     (C.dom1_comp1 _ _ _).trans f.hdom, (C.cod1_comp1 _ _ _).trans g.hcod⟩
  dom1_id1 _ := rfl
  cod1_id1 _ := rfl
  dom1_comp1 _ _ _ := rfl
  cod1_comp1 _ _ _ := rfl
  id1_comp1 f _ := LOne.ext rfl rfl (comp1_congr (congrArg C.id1 f.hcod.symm) rfl |>.trans (C.id1_comp1 f.val (C.dom1_id1 _)))
  comp1_id1 f _ := LOne.ext rfl rfl (comp1_congr rfl (congrArg C.id1 f.hdom.symm) |>.trans (C.comp1_id1 f.val (C.cod1_id1 _).symm))
  assoc1 _ _ _ _ _ _ _ := LOne.ext rfl rfl (C.assoc1 _ _ _ _ _ _ _)
  dom2 α := α.dom
  cod2 α := α.cod
  dom2_dom1 α := α.hdom_eq
  dom2_cod1 α := α.hcod_eq
  id2 f := ⟨f, f, C.id2 f.val, C.dom2_id2 _, C.cod2_id2 _, rfl, rfl⟩
  vcomp β α h :=
    ⟨α.dom, β.cod, C.vcomp β.val α.val (β.hdom.trans ((congrArg LOne.val h).trans α.hcod.symm)),
     (C.dom2_vcomp _ _ _).trans α.hdom, (C.cod2_vcomp _ _ _).trans β.hcod,
     α.hdom_eq.trans ((congrArg LOne.dom h.symm).trans β.hdom_eq),
     α.hcod_eq.trans ((congrArg LOne.cod h.symm).trans β.hcod_eq)⟩
  hcomp β α h :=
    have h1 : C.dom1 β.dom.val = C.cod1 α.dom.val :=
      β.dom.hdom.trans ((congrArg (evalObj C) h).trans α.dom.hcod.symm)
    have h2 : C.dom1 β.cod.val = C.cod1 α.cod.val :=
      β.cod.hdom.trans ((congrArg (evalObj C) (β.hdom_eq.symm.trans (h.trans α.hcod_eq))).trans α.cod.hcod.symm)
    have h12 : C.dom1 (C.dom2 β.val) = C.cod1 (C.dom2 α.val) :=
      (congrArg C.dom1 β.hdom).trans (h1.trans (congrArg C.cod1 α.hdom).symm)
    ⟨⟨α.dom.dom, β.dom.cod, C.comp1 β.dom.val α.dom.val h1,
      (C.dom1_comp1 _ _ _).trans α.dom.hdom, (C.cod1_comp1 _ _ _).trans β.dom.hcod⟩,
     ⟨α.cod.dom, β.cod.cod, C.comp1 β.cod.val α.cod.val h2,
      (C.dom1_comp1 _ _ _).trans α.cod.hdom, (C.cod1_comp1 _ _ _).trans β.cod.hcod⟩,
     C.hcomp β.val α.val h12,
     (C.dom2_hcomp _ _ _).trans (comp1_congr β.hdom α.hdom),
     (C.cod2_hcomp _ _ _ ((congrArg C.dom1 β.hcod).trans (h2.trans (congrArg C.cod1 α.hcod).symm))).trans
       (comp1_congr β.hcod α.hcod),
     α.hdom_eq, β.hcod_eq⟩
  dom2_id2 _ := rfl
  cod2_id2 _ := rfl
  dom2_vcomp _ _ _ := rfl
  cod2_vcomp _ _ _ := rfl
  id2_vcomp α _ := LTwo.ext rfl rfl (vcomp_congr (congrArg C.id2 α.hcod.symm) rfl |>.trans (C.id2_vcomp α.val (C.dom2_id2 _)))
  vcomp_id2 α _ := LTwo.ext rfl rfl (vcomp_congr rfl (congrArg C.id2 α.hdom.symm) |>.trans (C.vcomp_id2 α.val (C.cod2_id2 _).symm))
  vcomp_assoc _ _ _ _ _ _ _ := LTwo.ext rfl rfl (C.vcomp_assoc _ _ _ _ _ _ _)
  dom2_hcomp _ _ _ := LOne.ext rfl rfl rfl
  cod2_hcomp _ _ _ _ := LOne.ext rfl rfl rfl
  id2_hcomp_left α _ := LTwo.ext
    (LOne.ext rfl rfl (comp1_congr (congrArg C.id1 α.dom.hcod.symm) rfl |>.trans (C.id1_comp1 α.dom.val (C.dom1_id1 _))))
    (LOne.ext rfl α.hcod_eq (comp1_congr (congrArg C.id1 (α.cod.hcod.trans (congrArg (evalObj C) α.hcod_eq.symm)).symm) rfl |>.trans (C.id1_comp1 α.cod.val (C.dom1_id1 _))))
    (hcomp_congr (congrArg C.id2 (congrArg C.id1 (α.dom.hcod.symm.trans (congrArg C.cod1 α.hdom.symm)))) rfl |>.trans (C.id2_hcomp_left α.val (by rw [C.dom2_id2, C.dom1_id1])))
  id2_hcomp_right α _ := LTwo.ext
    (LOne.ext rfl rfl (comp1_congr rfl (congrArg C.id1 α.dom.hdom.symm) |>.trans (C.comp1_id1 α.dom.val (C.cod1_id1 _).symm)))
    (LOne.ext α.hdom_eq rfl (comp1_congr rfl (congrArg C.id1 (α.cod.hdom.trans (congrArg (evalObj C) α.hdom_eq.symm)).symm) |>.trans (C.comp1_id1 α.cod.val (C.cod1_id1 _).symm)))
    (hcomp_congr rfl (congrArg C.id2 (congrArg C.id1 (α.dom.hdom.symm.trans (congrArg C.dom1 α.hdom.symm)))) |>.trans (C.id2_hcomp_right α.val (by rw [C.dom2_id2, C.cod1_id1])))
  hcomp_assoc _ _ _ _ _ _ _ := LTwo.ext
    (LOne.ext rfl rfl (C.assoc1 _ _ _ _ _ _ _))
    (LOne.ext rfl rfl (C.assoc1 _ _ _ _ _ _ _))
    (C.hcomp_assoc _ _ _ _ _ _ _)
  hcomp_id2 _ _ _ _ := LTwo.ext (LOne.ext rfl rfl rfl) (LOne.ext rfl rfl rfl) (C.hcomp_id2 _ _ _ _)
  interchange _ _ _ _ _ _ _ _ _ _ := LTwo.ext (LOne.ext rfl rfl rfl) (LOne.ext rfl rfl rfl) (C.interchange _ _ _ _ _ _ _ _ _ _)
  unit := []
  tensorObj := List.append
  unit_tensorObj := List.nil_append
  tensorObj_unit := List.append_nil
  tensorObj_assoc := List.append_assoc
  tensorOne f g :=
    ⟨f.dom ++ g.dom, f.cod ++ g.cod, C.tensorOne f.val g.val,
     (C.dom1_tensorOne _ _).trans ((congrArg₂ C.tensorObj f.hdom g.hdom).trans (evalObj_append C _ _).symm),
     (C.cod1_tensorOne _ _).trans ((congrArg₂ C.tensorObj f.hcod g.hcod).trans (evalObj_append C _ _).symm)⟩
  dom1_tensorOne _ _ := rfl
  cod1_tensorOne _ _ := rfl
  tensorOne_id1 x y := LOne.ext rfl rfl ((C.tensorOne_id1 _ _).trans (congrArg C.id1 (evalObj_append C x y).symm))
  tensorOne_comp1 _ _ _ _ _ _ _ := LOne.ext rfl rfl (C.tensorOne_comp1 _ _ _ _ _ _ _)
  unit_tensorOne f := LOne.ext (List.nil_append _) (List.nil_append _) (C.unit_tensorOne f.val)
  tensorOne_unit f := LOne.ext (List.append_nil _) (List.append_nil _) (C.tensorOne_unit f.val)
  tensorOne_assoc f g h := LOne.ext (List.append_assoc _ _ _) (List.append_assoc _ _ _) (C.tensorOne_assoc f.val g.val h.val)
  tensorTwo α β :=
    ⟨⟨α.dom.dom ++ β.dom.dom, α.dom.cod ++ β.dom.cod, C.tensorOne α.dom.val β.dom.val,
      (C.dom1_tensorOne _ _).trans ((congrArg₂ C.tensorObj α.dom.hdom β.dom.hdom).trans (evalObj_append C _ _).symm),
      (C.cod1_tensorOne _ _).trans ((congrArg₂ C.tensorObj α.dom.hcod β.dom.hcod).trans (evalObj_append C _ _).symm)⟩,
     ⟨α.cod.dom ++ β.cod.dom, α.cod.cod ++ β.cod.cod, C.tensorOne α.cod.val β.cod.val,
      (C.dom1_tensorOne _ _).trans ((congrArg₂ C.tensorObj α.cod.hdom β.cod.hdom).trans (evalObj_append C _ _).symm),
      (C.cod1_tensorOne _ _).trans ((congrArg₂ C.tensorObj α.cod.hcod β.cod.hcod).trans (evalObj_append C _ _).symm)⟩,
     C.tensorTwo α.val β.val,
     (C.dom2_tensorTwo _ _).trans (congrArg₂ C.tensorOne α.hdom β.hdom),
     (C.cod2_tensorTwo _ _).trans (congrArg₂ C.tensorOne α.hcod β.hcod),
     congrArg₂ List.append α.hdom_eq β.hdom_eq,
     congrArg₂ List.append α.hcod_eq β.hcod_eq⟩
  dom2_tensorTwo _ _ := LOne.ext rfl rfl rfl
  cod2_tensorTwo _ _ := LOne.ext rfl rfl rfl
  tensorTwo_id2 _ _ := LTwo.ext (LOne.ext rfl rfl rfl) (LOne.ext rfl rfl rfl) (C.tensorTwo_id2 _ _)
  tensorTwo_vcomp _ _ _ _ _ _ _ := LTwo.ext (LOne.ext rfl rfl rfl) (LOne.ext rfl rfl rfl) (C.tensorTwo_vcomp _ _ _ _ _ _ _)
  tensorTwo_hcomp _ _ _ _ _ _ _ := LTwo.ext
    (LOne.ext rfl rfl (C.tensorOne_comp1 _ _ _ _ _ _ _))
    (LOne.ext rfl rfl (C.tensorOne_comp1 _ _ _ _ _ _ _))
    (C.tensorTwo_hcomp _ _ _ _ _ _ _)
  unit_tensorTwo α := LTwo.ext
    (LOne.ext (List.nil_append _) (List.nil_append _) (C.unit_tensorOne α.dom.val))
    (LOne.ext (List.nil_append _) (List.nil_append _) (C.unit_tensorOne α.cod.val))
    (C.unit_tensorTwo α.val)
  tensorTwo_unit α := LTwo.ext
    (LOne.ext (List.append_nil _) (List.append_nil _) (C.tensorOne_unit α.dom.val))
    (LOne.ext (List.append_nil _) (List.append_nil _) (C.tensorOne_unit α.cod.val))
    (C.tensorTwo_unit α.val)
  tensorTwo_assoc α β γ := LTwo.ext
    (LOne.ext (List.append_assoc _ _ _) (List.append_assoc _ _ _) (C.tensorOne_assoc _ _ _))
    (LOne.ext (List.append_assoc _ _ _) (List.append_assoc _ _ _) (C.tensorOne_assoc _ _ _))
    (C.tensorTwo_assoc α.val β.val γ.val)

private def evalFunctor (C : StrictMonTwoCat) : StrictMonTwoFunctor (listRep C) C where
  mapObj := evalObj C
  mapOne (f : LOne C) := f.val
  mapTwo (α : LTwo C) := α.val
  map_dom1 (f : LOne C) := f.hdom
  map_cod1 (f : LOne C) := f.hcod
  map_id1 _ := rfl
  map_comp1 _ _ _ _ := comp1_congr rfl rfl
  map_dom2 (α : LTwo C) := α.hdom
  map_cod2 (α : LTwo C) := α.hcod
  map_id2 _ := rfl
  map_vcomp _ _ _ _ := vcomp_congr rfl rfl
  map_hcomp _ _ _ _ := hcomp_congr rfl rfl
  map_unit := rfl
  map_tensorObj := evalObj_append C
  map_tensorOne _ _ := rfl
  map_tensorTwo _ _ := rfl

private theorem isEquiv_evalFunctor (C : StrictMonTwoCat) :
    IsStrictMonTwoEquiv (evalFunctor C) where
  surjObj x := ⟨[x], C.tensorObj_unit x⟩
  homOneEquiv (L M : List C.Obj) := ⟨{
    toFun := fun (f : { f : LOne C // f.dom = L ∧ f.cod = M }) => ⟨f.1.val, f.1.hdom.trans (congrArg (evalObj C) f.2.1), f.1.hcod.trans (congrArg (evalObj C) f.2.2)⟩
    invFun := fun g => ⟨⟨L, M, g.1, g.2.1, g.2.2⟩, rfl, rfl⟩
    left_inv := fun f => Subtype.ext (LOne.ext f.2.1.symm f.2.2.symm rfl)
    right_inv := fun _ => Subtype.ext rfl }⟩
  homTwoEquiv (f g : LOne C) hdom hcod := ⟨{
    toFun := fun (α : { α : LTwo C // α.dom = f ∧ α.cod = g }) => ⟨α.1.val, α.1.hdom.trans (congrArg LOne.val α.2.1), α.1.hcod.trans (congrArg LOne.val α.2.2)⟩
    invFun := fun β => ⟨⟨f, g, β.1, β.2.1, β.2.2, hdom, hcod⟩, rfl, rfl⟩
    left_inv := fun α => Subtype.ext (LTwo.ext α.2.1.symm α.2.2.symm rfl)
    right_inv := fun _ => Subtype.ext rfl }⟩

/-! ### 2. Coherence isomorphism `phi` and strictified 2-functor `strictF : listRep C -> D` -/

private lemma comp1_id_l {D : StrictMonTwoCat} {f e : D.One} {h : D.dom1 e = D.cod1 f}
    (he : e = D.id1 (D.cod1 f)) : D.comp1 e f h = f :=
  (comp1_congr he rfl).trans (D.id1_comp1 f (D.dom1_id1 _))

private lemma comp1_id_r {D : StrictMonTwoCat} {f e : D.One} {h : D.dom1 f = D.cod1 e}
    (he : e = D.id1 (D.dom1 f)) : D.comp1 f e h = f :=
  (comp1_congr rfl he).trans (D.comp1_id1 f (D.cod1_id1 _).symm)

private lemma comp1_mid_cancel {D : StrictMonTwoCat} {a b c d : D.One}
    {hab : D.dom1 a = D.cod1 b} {hcd : D.dom1 c = D.cod1 d}
    {h1 : D.dom1 (D.comp1 a b hab) = D.cod1 (D.comp1 c d hcd)}
    {hbc : D.dom1 b = D.cod1 c} {had : D.dom1 a = D.cod1 d}
    (hcancel : D.comp1 b c hbc = D.id1 (D.dom1 a)) :
    D.comp1 (D.comp1 a b hab) (D.comp1 c d hcd) h1 = D.comp1 a d had := by
  have h1' : D.dom1 (D.comp1 a b hab) = D.cod1 c := (D.dom1_comp1 a b hab).trans hbc
  have h2' : D.dom1 (D.comp1 (D.comp1 a b hab) c h1') = D.cod1 d := (D.dom1_comp1 _ c h1').trans hcd
  have h3' : D.dom1 a = D.cod1 (D.comp1 b c hbc) := hab.trans (D.cod1_comp1 b c hbc).symm
  have h4' : D.dom1 (D.comp1 a (D.comp1 b c hbc) h3') = D.cod1 d :=
    (D.dom1_comp1 a _ h3').trans ((D.dom1_comp1 b c hbc).trans hcd)
  calc D.comp1 (D.comp1 a b hab) (D.comp1 c d hcd) h1
      = D.comp1 (D.comp1 (D.comp1 a b hab) c h1') d h2' := (D.assoc1 _ c d h1' hcd h2' h1).symm
    _ = D.comp1 (D.comp1 a (D.comp1 b c hbc) h3') d h4' :=
        comp1_congr (D.assoc1 a b c hab hbc h1' h3') rfl
    _ = D.comp1 a d had := comp1_congr (comp1_id_r hcancel) rfl

private lemma comp1_insert_mid {D : StrictMonTwoCat} {a b c d : D.One}
    {h1 : D.dom1 a = D.cod1 d} {hbc : D.dom1 b = D.cod1 c}
    {hab : D.dom1 a = D.cod1 b} {hcd : D.dom1 c = D.cod1 d}
    {h2 : D.dom1 (D.comp1 a b hab) = D.cod1 (D.comp1 c d hcd)}
    (hcancel : D.comp1 b c hbc = D.id1 (D.dom1 a)) :
    D.comp1 a d h1 = D.comp1 (D.comp1 a b hab) (D.comp1 c d hcd) h2 :=
  (comp1_mid_cancel hcancel).symm

private lemma hcomp_id_l {D : StrictMonTwoCat} {α e : D.Two} {h : D.dom1 (D.dom2 e) = D.cod1 (D.dom2 α)}
    (he : e = D.id2 (D.id1 (D.cod1 (D.dom2 α)))) : D.hcomp e α h = α :=
  (hcomp_congr he rfl).trans (D.id2_hcomp_left α (by rw [D.dom2_id2, D.dom1_id1]))

private lemma hcomp_id_r {D : StrictMonTwoCat} {α e : D.Two} {h : D.dom1 (D.dom2 α) = D.cod1 (D.dom2 e)}
    (he : e = D.id2 (D.id1 (D.dom1 (D.dom2 α)))) : D.hcomp α e h = α :=
  (hcomp_congr rfl he).trans (D.id2_hcomp_right α (by rw [D.dom2_id2, D.cod1_id1]))

private lemma hcomp_mid_cancel {D : StrictMonTwoCat} {a b c d : D.Two}
    {hab : D.dom1 (D.dom2 a) = D.cod1 (D.dom2 b)}
    {hcd : D.dom1 (D.dom2 c) = D.cod1 (D.dom2 d)}
    {h1 : D.dom1 (D.dom2 (D.hcomp a b hab)) = D.cod1 (D.dom2 (D.hcomp c d hcd))}
    {hbc : D.dom1 (D.dom2 b) = D.cod1 (D.dom2 c)}
    {had : D.dom1 (D.dom2 a) = D.cod1 (D.dom2 d)}
    (hcancel : D.hcomp b c hbc = D.id2 (D.id1 (D.dom1 (D.dom2 a)))) :
    D.hcomp (D.hcomp a b hab) (D.hcomp c d hcd) h1 = D.hcomp a d had := by
  have h1' : D.dom1 (D.dom2 (D.hcomp a b hab)) = D.cod1 (D.dom2 c) := by
    rw [D.dom2_hcomp, D.dom1_comp1]; exact hbc
  have h2' : D.dom1 (D.dom2 (D.hcomp (D.hcomp a b hab) c h1')) = D.cod1 (D.dom2 d) := by
    rw [D.dom2_hcomp, D.dom1_comp1]; exact hcd
  have h3' : D.dom1 (D.dom2 a) = D.cod1 (D.dom2 (D.hcomp b c hbc)) := by
    rw [D.dom2_hcomp, D.cod1_comp1]; exact hab
  have h4' : D.dom1 (D.dom2 (D.hcomp a (D.hcomp b c hbc) h3')) = D.cod1 (D.dom2 d) := by
    rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.dom1_comp1]; exact hcd
  calc D.hcomp (D.hcomp a b hab) (D.hcomp c d hcd) h1
      = D.hcomp (D.hcomp (D.hcomp a b hab) c h1') d h2' := (D.hcomp_assoc _ c d h1' hcd h2' h1).symm
    _ = D.hcomp (D.hcomp a (D.hcomp b c hbc) h3') d h4' :=
        hcomp_congr (D.hcomp_assoc a b c hab hbc h1' h3') rfl
    _ = D.hcomp a d had := hcomp_congr (hcomp_id_r hcancel) rfl

private def evalD {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) : List C.Obj → D.Obj
  | [] => D.unit
  | x :: xs => D.tensorObj (F.mapObj x) (evalD F xs)

private theorem evalD_append {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) (L₁ L₂ : List C.Obj) :
    evalD F (L₁ ++ L₂) = D.tensorObj (evalD F L₁) (evalD F L₂) := by
  induction L₁ with
  | nil => exact (D.unit_tensorObj (evalD F L₂)).symm
  | cons x xs ih =>
    change D.tensorObj (F.mapObj x) (evalD F (xs ++ L₂)) =
      D.tensorObj (D.tensorObj (F.mapObj x) (evalD F xs)) (evalD F L₂)
    rw [ih, D.tensorObj_assoc]

private def phiPack {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) :
    (L : List C.Obj) →
    { p : D.One × D.One //
      D.dom1 p.1 = evalD F L ∧ D.cod1 p.1 = F.mapObj (evalObj C L) ∧
      D.dom1 p.2 = F.mapObj (evalObj C L) ∧ D.cod1 p.2 = evalD F L ∧
      (∀ h, D.comp1 p.2 p.1 h = D.id1 (evalD F L)) ∧
      (∀ h, D.comp1 p.1 p.2 h = D.id1 (F.mapObj (evalObj C L))) }
  | [] => ⟨(F.eps, F.epsInv), F.dom1_eps, F.cod1_eps, F.dom1_epsInv, F.cod1_epsInv, F.epsInv_eps, F.eps_epsInv⟩
  | x :: xs =>
    let r := phiPack F xs
    have h1 : D.dom1 (F.mu x (evalObj C xs)) = D.cod1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) := by
      rw [F.dom1_mu, D.cod1_tensorOne, D.cod1_id1, r.2.2.1]
    have h2 : D.dom1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) = D.cod1 (F.muInv x (evalObj C xs)) := by
      rw [D.dom1_tensorOne, D.dom1_id1, r.2.2.2.1, F.cod1_muInv]
    ⟨(D.comp1 (F.mu x (evalObj C xs)) (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) h1,
      D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) (F.muInv x (evalObj C xs)) h2),
     by rw [D.dom1_comp1, D.dom1_tensorOne, D.dom1_id1, r.2.1]; rfl,
     by rw [D.cod1_comp1, F.cod1_mu]; rfl,
     by rw [D.dom1_comp1, F.dom1_muInv]; rfl,
     by rw [D.cod1_comp1, D.cod1_tensorOne, D.cod1_id1, r.2.2.2.2.1]; rfl,
     fun h => by
       have hm : D.dom1 (F.muInv x (evalObj C xs)) = D.cod1 (F.mu x (evalObj C xs)) := by
         rw [F.dom1_muInv, F.cod1_mu]
       have ht : D.dom1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) =
           D.cod1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) := by
         rw [D.dom1_tensorOne, D.cod1_tensorOne, D.dom1_id1, D.cod1_id1, r.2.2.1, r.2.2.2.1]
       have hc : D.comp1 (F.muInv x (evalObj C xs)) (F.mu x (evalObj C xs)) hm =
           D.id1 (D.dom1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2)) := by
         rw [F.muInv_mu, D.dom1_tensorOne, D.dom1_id1, r.2.2.2.1]
       calc D.comp1 (D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) (F.muInv x (evalObj C xs)) h2)
              (D.comp1 (F.mu x (evalObj C xs)) (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) h1) h
           = D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2)
               (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) ht := comp1_mid_cancel hc
         _ = D.tensorOne (D.comp1 (D.id1 (F.mapObj x)) (D.id1 (F.mapObj x)) (by rw [D.dom1_id1, D.cod1_id1]))
               (D.comp1 r.1.2 r.1.1 (by rw [r.2.2.1, r.2.2.2.1])) := (D.tensorOne_comp1 _ _ _ _ _ _ ht).symm
         _ = D.id1 (evalD F (x :: xs)) := by
             rw [comp1_id_l (congrArg D.id1 (D.cod1_id1 _).symm), r.2.2.2.2.2.1, D.tensorOne_id1]; rfl,
     fun h => by
       have ht : D.dom1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) =
           D.cod1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) := by
         rw [D.dom1_tensorOne, D.cod1_tensorOne, D.dom1_id1, D.cod1_id1, r.2.1, r.2.2.2.2.1]
       have hc : D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) r.1.1) (D.tensorOne (D.id1 (F.mapObj x)) r.1.2) ht =
           D.id1 (D.dom1 (F.mu x (evalObj C xs))) := by
         rw [← D.tensorOne_comp1 (D.id1 (F.mapObj x)) (D.id1 (F.mapObj x)) r.1.1 r.1.2
           (by rw [D.dom1_id1, D.cod1_id1]) (by rw [r.2.1, r.2.2.2.2.1]) ht]
         rw [comp1_id_l (congrArg D.id1 (D.cod1_id1 _).symm), r.2.2.2.2.2.2, D.tensorOne_id1, F.dom1_mu]
       have hm : D.dom1 (F.mu x (evalObj C xs)) = D.cod1 (F.muInv x (evalObj C xs)) := by
         rw [F.dom1_mu, F.cod1_muInv]
       exact (comp1_mid_cancel (had := hm) hc).trans (F.mu_muInv x (evalObj C xs) hm)⟩

private abbrev phi {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) (L : List C.Obj) : D.One :=
  (phiPack F L).1.1

private abbrev phiInv {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) (L : List C.Obj) : D.One :=
  (phiPack F L).1.2

private theorem phi_append {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D)
    (L₁ L₂ : List C.Obj) (h) :
    phi F (L₁ ++ L₂) = D.comp1 (F.mu (evalObj C L₁) (evalObj C L₂)) (D.tensorOne (phi F L₁) (phi F L₂)) h := by
  induction L₁ with
  | nil =>
    have hsplit : D.tensorOne F.eps (phi F L₂) =
        D.comp1 (D.tensorOne F.eps (D.id1 (F.mapObj (evalObj C L₂)))) (D.tensorOne (D.id1 D.unit) (phi F L₂))
          (by rw [D.dom1_tensorOne, D.cod1_tensorOne, F.dom1_eps, D.cod1_id1, D.dom1_id1, (phiPack F L₂).2.2.1]) := by
      rw [← D.tensorOne_comp1 F.eps (D.id1 D.unit) (D.id1 (F.mapObj (evalObj C L₂))) (phi F L₂)
        (by rw [F.dom1_eps, D.cod1_id1]) (by rw [D.dom1_id1, (phiPack F L₂).2.2.1])]
      congr 1
      · exact (comp1_id_r (congrArg D.id1 F.dom1_eps.symm)).symm
      · exact (comp1_id_l (congrArg D.id1 (phiPack F L₂).2.2.1.symm)).symm
    have hlu : D.dom1 (F.mu C.unit (evalObj C L₂)) =
        D.cod1 (D.tensorOne F.eps (D.id1 (F.mapObj (evalObj C L₂)))) := by
      rw [F.dom1_mu, D.cod1_tensorOne, F.cod1_eps, D.cod1_id1]
    have h3 : D.dom1 (D.comp1 (F.mu C.unit (evalObj C L₂)) (D.tensorOne F.eps (D.id1 (F.mapObj (evalObj C L₂)))) hlu) =
        D.cod1 (D.tensorOne (D.id1 D.unit) (phi F L₂)) := by
      rw [D.dom1_comp1, D.dom1_tensorOne, D.cod1_tensorOne, F.dom1_eps, D.dom1_id1, D.cod1_id1, (phiPack F L₂).2.2.1]
    calc phi F L₂
        = D.comp1 (D.id1 (F.mapObj (C.tensorObj C.unit (evalObj C L₂)))) (phi F L₂)
            (by rw [D.dom1_id1, C.unit_tensorObj, (phiPack F L₂).2.2.1]) :=
          (comp1_id_l (congrArg D.id1 ((congrArg F.mapObj (C.unit_tensorObj _)).trans (phiPack F L₂).2.2.1.symm))).symm
      _ = D.comp1 (D.comp1 (F.mu C.unit (evalObj C L₂)) (D.tensorOne F.eps (D.id1 (F.mapObj (evalObj C L₂)))) hlu)
            (D.tensorOne (D.id1 D.unit) (phi F L₂)) h3 :=
          comp1_congr (F.left_unit (evalObj C L₂) hlu).symm (D.unit_tensorOne (phi F L₂)).symm
      _ = D.comp1 (F.mu C.unit (evalObj C L₂))
            (D.comp1 (D.tensorOne F.eps (D.id1 (F.mapObj (evalObj C L₂)))) (D.tensorOne (D.id1 D.unit) (phi F L₂))
              (by rw [D.dom1_tensorOne, D.cod1_tensorOne, F.dom1_eps, D.cod1_id1, D.dom1_id1, (phiPack F L₂).2.2.1]))
            (by rw [D.cod1_comp1, F.dom1_mu, D.cod1_tensorOne, F.cod1_eps, D.cod1_id1]) :=
          D.assoc1 _ _ _ hlu _ h3 _
      _ = D.comp1 (F.mu C.unit (evalObj C L₂)) (D.tensorOne F.eps (phi F L₂)) h :=
          comp1_congr rfl hsplit.symm
  | cons x xs ih =>
    have hih := ih (by rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1])
    have heq : evalObj C (xs ++ L₂) = C.tensorObj (evalObj C xs) (evalObj C L₂) := evalObj_append C xs L₂
    have hmu : F.mu x (evalObj C (xs ++ L₂)) = F.mu x (C.tensorObj (evalObj C xs) (evalObj C L₂)) :=
      congrArg (F.mu x) heq
    have hstep1 : D.tensorOne (D.id1 (F.mapObj x)) (phi F (xs ++ L₂)) =
        D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) (F.mu (evalObj C xs) (evalObj C L₂)))
          (D.tensorOne (D.id1 (F.mapObj x)) (D.tensorOne (phi F xs) (phi F L₂)))
          (by rw [D.dom1_tensorOne, D.cod1_tensorOne, D.dom1_id1, D.cod1_id1, F.dom1_mu, D.cod1_tensorOne, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1]) := by
      rw [hih, ← D.tensorOne_comp1 (D.id1 (F.mapObj x)) (D.id1 (F.mapObj x)) _ _ (by rw [D.dom1_id1, D.cod1_id1]) (by rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1])]
      congr 1; exact (comp1_id_l (congrArg D.id1 (D.cod1_id1 _).symm)).symm
    have hstep2 : D.tensorOne (phi F (x :: xs)) (phi F L₂) =
        D.comp1 (D.tensorOne (F.mu x (evalObj C xs)) (D.id1 (F.mapObj (evalObj C L₂))))
          (D.tensorOne (D.tensorOne (D.id1 (F.mapObj x)) (phi F xs)) (phi F L₂))
          (by rw [D.dom1_tensorOne, D.cod1_tensorOne, F.dom1_mu, D.dom1_id1, D.cod1_tensorOne, D.cod1_id1, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1]) := by
      rw [← D.tensorOne_comp1 (F.mu x (evalObj C xs)) (D.tensorOne (D.id1 (F.mapObj x)) (phi F xs))
        (D.id1 (F.mapObj (evalObj C L₂))) (phi F L₂)
        (by rw [F.dom1_mu, D.cod1_tensorOne, D.cod1_id1, (phiPack F xs).2.2.1])
        (by rw [D.dom1_id1, (phiPack F L₂).2.2.1])]
      congr 1
      exact (comp1_id_l (congrArg D.id1 (phiPack F L₂).2.2.1.symm)).symm
    have ha1 : D.dom1 (F.mu x (C.tensorObj (evalObj C xs) (evalObj C L₂))) =
        D.cod1 (D.tensorOne (D.id1 (F.mapObj x)) (F.mu (evalObj C xs) (evalObj C L₂))) := by
      rw [F.dom1_mu, D.cod1_tensorOne, D.cod1_id1, F.cod1_mu]
    have ha2 : D.dom1 (F.mu (C.tensorObj x (evalObj C xs)) (evalObj C L₂)) =
        D.cod1 (D.tensorOne (F.mu x (evalObj C xs)) (D.id1 (F.mapObj (evalObj C L₂)))) := by
      rw [F.dom1_mu, D.cod1_tensorOne, F.cod1_mu, D.cod1_id1]
    have hb1 : D.dom1 (D.comp1 (F.mu x (C.tensorObj (evalObj C xs) (evalObj C L₂)))
        (D.tensorOne (D.id1 (F.mapObj x)) (F.mu (evalObj C xs) (evalObj C L₂))) ha1) =
        D.cod1 (D.tensorOne (D.id1 (F.mapObj x)) (D.tensorOne (phi F xs) (phi F L₂))) := by
      rw [D.dom1_comp1, D.dom1_tensorOne, D.cod1_tensorOne, D.dom1_id1, D.cod1_id1, F.dom1_mu, D.cod1_tensorOne, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1]
    have hb2 : D.dom1 (D.comp1 (F.mu (C.tensorObj x (evalObj C xs)) (evalObj C L₂))
        (D.tensorOne (F.mu x (evalObj C xs)) (D.id1 (F.mapObj (evalObj C L₂)))) ha2) =
        D.cod1 (D.tensorOne (D.tensorOne (D.id1 (F.mapObj x)) (phi F xs)) (phi F L₂)) := by
      rw [D.dom1_comp1, D.dom1_tensorOne, D.cod1_tensorOne, F.dom1_mu, D.dom1_id1, D.cod1_tensorOne, D.cod1_id1, (phiPack F xs).2.2.1, (phiPack F L₂).2.2.1]
    change D.comp1 (F.mu x (evalObj C (xs ++ L₂))) (D.tensorOne (D.id1 (F.mapObj x)) (phi F (xs ++ L₂))) _ = _
    calc D.comp1 (F.mu x (evalObj C (xs ++ L₂))) (D.tensorOne (D.id1 (F.mapObj x)) (phi F (xs ++ L₂))) _
        = D.comp1 (F.mu x (C.tensorObj (evalObj C xs) (evalObj C L₂)))
            (D.comp1 (D.tensorOne (D.id1 (F.mapObj x)) (F.mu (evalObj C xs) (evalObj C L₂)))
              (D.tensorOne (D.id1 (F.mapObj x)) (D.tensorOne (phi F xs) (phi F L₂))) _)
            (by rw [D.cod1_comp1]; exact ha1) := comp1_congr hmu hstep1
      _ = D.comp1 (D.comp1 (F.mu x (C.tensorObj (evalObj C xs) (evalObj C L₂)))
            (D.tensorOne (D.id1 (F.mapObj x)) (F.mu (evalObj C xs) (evalObj C L₂))) ha1)
            (D.tensorOne (D.id1 (F.mapObj x)) (D.tensorOne (phi F xs) (phi F L₂))) hb1 :=
          (D.assoc1 _ _ _ ha1 _ hb1 _).symm
      _ = D.comp1 (D.comp1 (F.mu (C.tensorObj x (evalObj C xs)) (evalObj C L₂))
            (D.tensorOne (F.mu x (evalObj C xs)) (D.id1 (F.mapObj (evalObj C L₂)))) ha2)
            (D.tensorOne (D.tensorOne (D.id1 (F.mapObj x)) (phi F xs)) (phi F L₂)) hb2 :=
          comp1_congr (F.assoc_coh x (evalObj C xs) (evalObj C L₂) ha2 ha1).symm (D.tensorOne_assoc _ _ _).symm
      _ = D.comp1 (F.mu (C.tensorObj x (evalObj C xs)) (evalObj C L₂))
            (D.comp1 (D.tensorOne (F.mu x (evalObj C xs)) (D.id1 (F.mapObj (evalObj C L₂))))
              (D.tensorOne (D.tensorOne (D.id1 (F.mapObj x)) (phi F xs)) (phi F L₂)) _)
            (by rw [D.cod1_comp1]; exact ha2) :=
          D.assoc1 _ _ _ ha2 _ hb2 _
      _ = D.comp1 (F.mu (evalObj C (x :: xs)) (evalObj C L₂)) (D.tensorOne (phi F (x :: xs)) (phi F L₂)) h :=
          comp1_congr rfl hstep2.symm

private theorem phiInv_append {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D)
    (L₁ L₂ : List C.Obj) (h) :
    phiInv F (L₁ ++ L₂) = D.comp1 (D.tensorOne (phiInv F L₁) (phiInv F L₂)) (F.muInv (evalObj C L₁) (evalObj C L₂)) h := by
  let a := phi F (L₁ ++ L₂)
  let aInv := phiInv F (L₁ ++ L₂)
  let bInv := D.comp1 (D.tensorOne (phiInv F L₁) (phiInv F L₂)) (F.muInv (evalObj C L₁) (evalObj C L₂)) h
  have hba_ok : D.dom1 bInv = D.cod1 a := by
    rw [D.dom1_comp1, F.dom1_muInv, (phiPack F (L₁ ++ L₂)).2.2.1, evalObj_append]
  have hba : D.comp1 bInv a hba_ok = D.id1 (evalD F (L₁ ++ L₂)) := by
    have ha := phi_append F L₁ L₂ (by rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F L₁).2.2.1, (phiPack F L₂).2.2.1])
    have hm : D.dom1 (F.muInv (evalObj C L₁) (evalObj C L₂)) = D.cod1 (F.mu (evalObj C L₁) (evalObj C L₂)) := by
      rw [F.dom1_muInv, F.cod1_mu]
    have ht : D.dom1 (D.tensorOne (phiInv F L₁) (phiInv F L₂)) = D.cod1 (D.tensorOne (phi F L₁) (phi F L₂)) := by
      rw [D.dom1_tensorOne, D.cod1_tensorOne, (phiPack F L₁).2.2.1, (phiPack F L₁).2.2.2.1, (phiPack F L₂).2.2.1, (phiPack F L₂).2.2.2.1]
    have hc : D.comp1 (F.muInv (evalObj C L₁) (evalObj C L₂)) (F.mu (evalObj C L₁) (evalObj C L₂)) hm =
        D.id1 (D.dom1 (D.tensorOne (phiInv F L₁) (phiInv F L₂))) := by
      rw [F.muInv_mu, D.dom1_tensorOne, (phiPack F L₁).2.2.2.1, (phiPack F L₂).2.2.2.1]
    calc D.comp1 bInv a hba_ok
        = D.comp1 bInv (D.comp1 (F.mu (evalObj C L₁) (evalObj C L₂)) (D.tensorOne (phi F L₁) (phi F L₂)) _)
            (by rw [D.dom1_comp1, D.cod1_comp1, F.dom1_muInv, F.cod1_mu]) := comp1_congr rfl ha
      _ = D.comp1 (D.tensorOne (phiInv F L₁) (phiInv F L₂)) (D.tensorOne (phi F L₁) (phi F L₂)) ht :=
          comp1_mid_cancel hc
      _ = D.tensorOne (D.comp1 (phiInv F L₁) (phi F L₁) (by rw [(phiPack F L₁).2.2.1, (phiPack F L₁).2.2.2.1]))
            (D.comp1 (phiInv F L₂) (phi F L₂) (by rw [(phiPack F L₂).2.2.1, (phiPack F L₂).2.2.2.1])) :=
          (D.tensorOne_comp1 _ _ _ _ _ _ ht).symm
      _ = D.id1 (evalD F (L₁ ++ L₂)) := by
          rw [(phiPack F L₁).2.2.2.2.2.1, (phiPack F L₂).2.2.2.2.2.1, D.tensorOne_id1, evalD_append]
  have haa : D.dom1 a = D.cod1 aInv := by
    rw [(phiPack F (L₁ ++ L₂)).2.1, (phiPack F (L₁ ++ L₂)).2.2.2.2.1]
  have h1 : D.dom1 (D.comp1 bInv a hba_ok) = D.cod1 aInv := by
    rw [D.dom1_comp1, (phiPack F (L₁ ++ L₂)).2.1, (phiPack F (L₁ ++ L₂)).2.2.2.2.1]
  have h2 : D.dom1 bInv = D.cod1 (D.comp1 a aInv haa) := by
    rw [D.cod1_comp1]; exact hba_ok
  calc aInv
      = D.comp1 (D.id1 (evalD F (L₁ ++ L₂))) aInv (by rw [D.dom1_id1, (phiPack F (L₁ ++ L₂)).2.2.2.2.1]) :=
        (comp1_id_l (congrArg D.id1 (phiPack F (L₁ ++ L₂)).2.2.2.2.1.symm)).symm
    _ = D.comp1 (D.comp1 bInv a hba_ok) aInv h1 := comp1_congr hba.symm rfl
    _ = D.comp1 bInv (D.comp1 a aInv haa) h2 := D.assoc1 bInv a aInv hba_ok haa h1 h2
    _ = bInv := by
        have hd : D.dom1 bInv = F.mapObj (evalObj C (L₁ ++ L₂)) := by
          rw [D.dom1_comp1, F.dom1_muInv, evalObj_append]
        exact comp1_id_r (((phiPack F (L₁ ++ L₂)).2.2.2.2.2.2 haa).trans (congrArg D.id1 hd.symm))

private def strictF {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) :
    StrictMonTwoFunctor (listRep C) D where
  mapObj := evalD F
  mapOne (f : LOne C) :=
    D.comp1 (phiInv F f.cod)
      (D.comp1 (F.mapOne f.val) (phi F f.dom) (by rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1]))
      (by rw [D.cod1_comp1, F.map_cod1, f.hcod, (phiPack F f.cod).2.2.2.1])
  mapTwo (α : LTwo C) :=
    D.hcomp (D.id2 (phiInv F α.dom.cod))
      (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom))
        (by rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]))
      (by rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod, D.dom2_id2, (phiPack F α.dom.cod).2.2.2.1])
  map_dom1 (f : LOne C) := by rw [D.dom1_comp1, D.dom1_comp1, (phiPack F f.dom).2.1]; rfl
  map_cod1 (f : LOne C) := by rw [D.cod1_comp1, (phiPack F f.cod).2.2.2.2.1]; rfl
  map_id1 (L : List C.Obj) := by
    dsimp [listRep]
    have h1 : D.comp1 (F.mapOne (C.id1 (evalObj C L))) (phi F L)
        (by rw [F.map_dom1, C.dom1_id1, (phiPack F L).2.2.1]) = phi F L :=
      comp1_id_l ((F.map_id1 _).trans (congrArg D.id1 (phiPack F L).2.2.1.symm))
    exact (comp1_congr rfl h1).trans ((phiPack F L).2.2.2.2.2.1 (by rw [(phiPack F L).2.2.2.1, (phiPack F L).2.2.1]))
  map_comp1 (g f : LOne C) h _ := by
    change g.dom = f.cod at h
    dsimp [listRep]
    have hgf : D.dom1 (F.mapOne g.val) = D.cod1 (F.mapOne f.val) := by
      rw [F.map_dom1, F.map_cod1, g.hdom, f.hcod, h]
    have hmid_ok : D.dom1 (phi F g.dom) = D.cod1 (phiInv F f.cod) := by
      rw [(phiPack F g.dom).2.1, (phiPack F f.cod).2.2.2.2.1, h]
    have hmid : D.comp1 (phi F g.dom) (phiInv F f.cod) hmid_ok =
        D.id1 (D.dom1 (D.comp1 (phiInv F g.cod) (F.mapOne g.val)
          (by rw [(phiPack F g.cod).2.2.2.1, F.map_cod1, g.hcod]))) := by
      rw [D.dom1_comp1, F.map_dom1, g.hdom]
      have : phiInv F f.cod = phiInv F g.dom := congrArg (phiInv F) h.symm
      exact (comp1_congr rfl this).trans ((phiPack F g.dom).2.2.2.2.2.2 (by rw [(phiPack F g.dom).2.1, (phiPack F g.dom).2.2.2.2.1]))
    have hL1 : D.dom1 (phiInv F g.cod) = D.cod1 (F.mapOne g.val) := by
      rw [(phiPack F g.cod).2.2.2.1, F.map_cod1, g.hcod]
    have hR1 : D.dom1 (F.mapOne f.val) = D.cod1 (phi F f.dom) := by
      rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1]
    calc D.comp1 (phiInv F g.cod) (D.comp1 (F.mapOne (C.comp1 g.val f.val _)) (phi F f.dom) _) _
        = D.comp1 (phiInv F g.cod) (D.comp1 (D.comp1 (F.mapOne g.val) (F.mapOne f.val) hgf) (phi F f.dom)
            (by rw [D.dom1_comp1]; exact hR1))
            (by rw [D.cod1_comp1, D.cod1_comp1]; exact hL1) :=
          comp1_congr rfl (comp1_congr (F.map_comp1 _ _ _ hgf) rfl)
      _ = D.comp1 (phiInv F g.cod) (D.comp1 (F.mapOne g.val) (D.comp1 (F.mapOne f.val) (phi F f.dom) hR1)
            (by rw [D.cod1_comp1]; exact hgf))
            (by rw [D.cod1_comp1]; exact hL1) :=
          comp1_congr rfl (D.assoc1 _ _ _ hgf hR1 _ _)
      _ = D.comp1 (D.comp1 (phiInv F g.cod) (F.mapOne g.val) hL1)
            (D.comp1 (F.mapOne f.val) (phi F f.dom) hR1)
            (by rw [D.dom1_comp1, D.cod1_comp1]; exact hgf) :=
          (D.assoc1 _ _ _ hL1 _ _ _).symm
      _ = D.comp1 (D.comp1 (D.comp1 (phiInv F g.cod) (F.mapOne g.val) hL1) (phi F g.dom)
            (by rw [D.dom1_comp1, F.map_dom1, g.hdom, (phiPack F g.dom).2.2.1]))
            (D.comp1 (phiInv F f.cod) (D.comp1 (F.mapOne f.val) (phi F f.dom) hR1)
              (by rw [D.cod1_comp1, F.map_cod1, f.hcod, (phiPack F f.cod).2.2.2.1]))
            (by rw [D.dom1_comp1, D.cod1_comp1, (phiPack F g.dom).2.1, (phiPack F f.cod).2.2.2.2.1, h]) :=
          comp1_insert_mid hmid
      _ = D.comp1 (D.comp1 (phiInv F g.cod) (D.comp1 (F.mapOne g.val) (phi F g.dom)
            (by rw [F.map_dom1, g.hdom, (phiPack F g.dom).2.2.1])) _)
            (D.comp1 (phiInv F f.cod) (D.comp1 (F.mapOne f.val) (phi F f.dom) hR1) _) _ :=
          comp1_congr (D.assoc1 _ _ _ hL1 _ _ _) rfl
  map_dom2 (α : LTwo C) := by
    dsimp [listRep]
    exact (D.dom2_hcomp _ _ _).trans (comp1_congr (D.dom2_id2 _) ((D.dom2_hcomp _ _ _).trans (comp1_congr ((F.map_dom2 _).trans (congrArg F.mapOne α.hdom)) (D.dom2_id2 _))))
  map_cod2 (α : LTwo C) := by
    dsimp [listRep]
    have hdom_in : D.dom1 (D.dom2 (F.mapTwo α.val)) = D.cod1 (D.dom2 (D.id2 (phi F α.dom.dom))) := by
      rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]
    have hinner : D.dom1 (D.cod2 (F.mapTwo α.val)) = D.cod1 (D.cod2 (D.id2 (phi F α.dom.dom))) := by
      rw [F.map_cod2, D.cod2_id2, F.map_dom1, α.hcod, α.cod.hdom, (phiPack F α.dom.dom).2.2.1, α.hdom_eq]
    have houter : D.dom1 (D.cod2 (D.id2 (phiInv F α.dom.cod))) =
        D.cod1 (D.cod2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hdom_in)) := by
      rw [D.cod2_hcomp _ _ hdom_in hinner, D.cod1_comp1, F.map_cod2, F.map_cod1, α.hcod, α.cod.hcod,
        D.cod2_id2, (phiPack F α.dom.cod).2.2.2.1, α.hcod_eq]
    refine (D.cod2_hcomp _ _ _ houter).trans ?_
    refine comp1_congr ((D.cod2_id2 _).trans (congrArg (phiInv F) α.hcod_eq)) ?_
    exact (D.cod2_hcomp _ _ hdom_in hinner).trans
      (comp1_congr ((F.map_cod2 _).trans (congrArg F.mapOne α.hcod))
        ((D.cod2_id2 _).trans (congrArg (phi F) α.hdom_eq)))
  map_id2 (f : LOne C) := by
    dsimp [listRep]
    have hf1 : D.dom1 (F.mapOne f.val) = D.cod1 (phi F f.dom) := by rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1]
    have hf2 : D.dom1 (phiInv F f.cod) = D.cod1 (D.comp1 (F.mapOne f.val) (phi F f.dom) hf1) := by
      rw [D.cod1_comp1, F.map_cod1, f.hcod, (phiPack F f.cod).2.2.2.1]
    have h1 : D.hcomp (F.mapTwo (C.id2 f.val)) (D.id2 (phi F f.dom))
        (by rw [F.map_dom2, F.map_dom1, C.dom2_id2, f.hdom, D.dom2_id2, (phiPack F f.dom).2.2.1]) =
        D.id2 (D.comp1 (F.mapOne f.val) (phi F f.dom) hf1) :=
      (hcomp_congr (F.map_id2 f.val) rfl).trans (D.hcomp_id2 (F.mapOne f.val) (phi F f.dom) hf1 (by rw [D.dom2_id2, D.dom2_id2]; exact hf1))
    exact (hcomp_congr rfl h1).trans (D.hcomp_id2 (phiInv F f.cod) _ hf2 (by rw [D.dom2_id2, D.dom2_id2]; exact hf2))
  map_vcomp (β α : LTwo C) h h' := by
    change β.dom = α.cod at h
    dsimp [listRep]
    have hα : α.dom.dom = β.dom.dom := α.hdom_eq.trans (congrArg LOne.dom h.symm)
    have hβ : α.dom.cod = β.dom.cod := α.hcod_eq.trans (congrArg LOne.cod h.symm)
    have hba : D.dom2 (F.mapTwo β.val) = D.cod2 (F.mapTwo α.val) := by
      rw [F.map_dom2, F.map_cod2, β.hdom, α.hcod, h]
    have hαd : D.dom1 (D.dom2 (F.mapTwo α.val)) = D.cod1 (D.dom2 (D.id2 (phi F α.dom.dom))) := by
      rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]
    have hβd : D.dom1 (D.dom2 (F.mapTwo β.val)) = D.cod1 (D.dom2 (D.id2 (phi F β.dom.dom))) := by
      rw [F.map_dom2, F.map_dom1, β.hdom, β.dom.hdom, D.dom2_id2, (phiPack F β.dom.dom).2.2.1]
    have hc1 : D.dom1 (D.cod2 (F.mapTwo α.val)) = D.cod1 (D.cod2 (D.id2 (phi F α.dom.dom))) := by
      rw [F.map_cod2, D.cod2_id2, F.map_dom1, α.hcod, α.cod.hdom, (phiPack F α.dom.dom).2.2.1, α.hdom_eq]
    have hvc1 : D.dom2 (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd) =
        D.cod2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) :=
      (D.dom2_hcomp _ _ hβd).trans
        ((comp1_congr hba ((D.dom2_id2 _).trans ((congrArg (phi F) hα.symm).trans (D.cod2_id2 _).symm))).trans
          (D.cod2_hcomp _ _ hαd hc1).symm)
    have h1 : D.hcomp (D.vcomp (F.mapTwo β.val) (F.mapTwo α.val) hba) (D.id2 (phi F α.dom.dom))
        (by rw [D.dom2_vcomp]; exact hαd) =
        D.vcomp (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd)
          (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) hvc1 := by
      have hid := D.id2_vcomp (D.id2 (phi F α.dom.dom)) (by rw [D.dom2_id2, D.cod2_id2])
      have hβd' : D.dom1 (D.dom2 (F.mapTwo β.val)) = D.cod1 (D.dom2 (D.id2 (D.cod2 (D.id2 (phi F α.dom.dom))))) := by
        rw [D.dom2_id2, D.cod2_id2, F.map_dom2, F.map_dom1, β.hdom, β.dom.hdom, (phiPack F α.dom.dom).2.2.1, hα]
      have hvc' : D.dom2 (D.hcomp (F.mapTwo β.val) (D.id2 (D.cod2 (D.id2 (phi F α.dom.dom)))) hβd') =
          D.cod2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) :=
        (D.dom2_hcomp _ _ hβd').trans ((comp1_congr hba (D.dom2_id2 _)).trans (D.cod2_hcomp _ _ hαd hc1).symm)
      refine (hcomp_congr (h₂ := by rw [D.dom2_vcomp, D.dom2_vcomp]; exact hαd) rfl hid.symm).trans ?_
      refine (D.interchange (F.mapTwo β.val) (F.mapTwo α.val) _ _ hba (by rw [D.dom2_id2, D.cod2_id2]) (by rw [D.dom2_vcomp, D.dom2_vcomp]; exact hαd) hβd' hαd hvc').trans ?_
      exact vcomp_congr (hcomp_congr rfl (by rw [D.cod2_id2, hα])) rfl
    have hαc : D.dom1 (D.dom2 (D.id2 (phiInv F α.dom.cod))) =
        D.cod1 (D.dom2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd)) := by
      rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod, D.dom2_id2, (phiPack F α.dom.cod).2.2.2.1]
    have hβc : D.dom1 (D.dom2 (D.id2 (phiInv F β.dom.cod))) =
        D.cod1 (D.dom2 (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd)) := by
      rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, β.hdom, β.dom.hcod, D.dom2_id2, (phiPack F β.dom.cod).2.2.2.1]
    have h2 : D.hcomp (D.id2 (phiInv F α.dom.cod))
        (D.vcomp (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd)
          (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) hvc1)
        (by rw [D.dom2_vcomp]; exact hαc) =
        D.vcomp (D.hcomp (D.id2 (phiInv F β.dom.cod)) (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd) hβc)
          (D.hcomp (D.id2 (phiInv F α.dom.cod)) (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) hαc) h' := by
      have hid := D.id2_vcomp (D.id2 (phiInv F α.dom.cod)) (by rw [D.dom2_id2, D.cod2_id2])
      have hβc' : D.dom1 (D.dom2 (D.id2 (D.cod2 (D.id2 (phiInv F α.dom.cod))))) =
          D.cod1 (D.dom2 (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd)) := by
        rw [D.dom2_id2, D.cod2_id2, D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, β.hdom, β.dom.hcod, (phiPack F α.dom.cod).2.2.2.1, hβ]
      have hco2 : D.dom1 (D.cod2 (D.id2 (phiInv F α.dom.cod))) =
          D.cod1 (D.cod2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd)) := by
        rw [D.cod2_id2, D.cod2_hcomp _ _ hαd hc1, D.cod1_comp1, F.map_cod2, F.map_cod1, α.hcod, α.cod.hcod, (phiPack F α.dom.cod).2.2.2.1, α.hcod_eq]
      have hvc2' : D.dom2 (D.hcomp (D.id2 (D.cod2 (D.id2 (phiInv F α.dom.cod)))) (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβd) hβc') =
          D.cod2 (D.hcomp (D.id2 (phiInv F α.dom.cod)) (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hαd) hαc) :=
        (D.dom2_hcomp _ _ hβc').trans ((comp1_congr (D.dom2_id2 _) hvc1).trans (D.cod2_hcomp _ _ hαc hco2).symm)
      refine (hcomp_congr (h₂ := by rw [D.dom2_vcomp, D.dom2_vcomp]; exact hαc) hid.symm rfl).trans ?_
      refine (D.interchange _ _ _ _ (by rw [D.dom2_id2, D.cod2_id2]) hvc1 (by rw [D.dom2_vcomp, D.dom2_vcomp]; exact hαc) hβc' hαc hvc2').trans ?_
      exact vcomp_congr (hcomp_congr (by rw [D.cod2_id2, hβ]) rfl) rfl
    exact (hcomp_congr rfl ((hcomp_congr (F.map_vcomp β.val α.val _ hba) rfl).trans h1)).trans h2
  map_hcomp (β α : LTwo C) h _ := by
    change β.dom.dom = α.dom.cod at h
    dsimp [listRep]
    have hba : D.dom1 (D.dom2 (F.mapTwo β.val)) = D.cod1 (D.dom2 (F.mapTwo α.val)) := by
      rw [F.map_dom2, F.map_dom2, F.map_dom1, F.map_cod1, β.hdom, α.hdom, β.dom.hdom, α.dom.hcod, h]
    have hmid_ok : D.dom1 (D.dom2 (D.id2 (phi F β.dom.dom))) = D.cod1 (D.dom2 (D.id2 (phiInv F α.dom.cod))) := by
      rw [D.dom2_id2, D.dom2_id2, (phiPack F β.dom.dom).2.1, (phiPack F α.dom.cod).2.2.2.2.1, h]
    have hmid : D.hcomp (D.id2 (phi F β.dom.dom)) (D.id2 (phiInv F α.dom.cod)) hmid_ok =
        D.id2 (D.id1 (D.dom1 (D.dom2 (D.hcomp (D.id2 (phiInv F β.dom.cod)) (F.mapTwo β.val)
          (by rw [D.dom2_id2, (phiPack F β.dom.cod).2.2.2.1, F.map_dom2, F.map_cod1, β.hdom, β.dom.hcod]))))) := by
      rw [D.dom2_hcomp, D.dom1_comp1, F.map_dom2, F.map_dom1, β.hdom, β.dom.hdom]
      have : phiInv F α.dom.cod = phiInv F β.dom.dom := congrArg (phiInv F) h.symm
      refine (hcomp_congr (h₂ := by rw [D.dom2_id2, D.dom2_id2, (phiPack F β.dom.dom).2.1, (phiPack F β.dom.dom).2.2.2.2.1]) rfl (congrArg D.id2 this)).trans ?_
      exact (D.hcomp_id2 (phi F β.dom.dom) (phiInv F β.dom.dom) (by rw [(phiPack F β.dom.dom).2.1, (phiPack F β.dom.dom).2.2.2.2.1]) _).trans (congrArg D.id2 ((phiPack F β.dom.dom).2.2.2.2.2.2 (by rw [(phiPack F β.dom.dom).2.1, (phiPack F β.dom.dom).2.2.2.2.1])))
    have hL1 : D.dom1 (D.dom2 (D.id2 (phiInv F β.dom.cod))) = D.cod1 (D.dom2 (F.mapTwo β.val)) := by
      rw [D.dom2_id2, (phiPack F β.dom.cod).2.2.2.1, F.map_dom2, F.map_cod1, β.hdom, β.dom.hcod]
    have hR1 : D.dom1 (D.dom2 (F.mapTwo α.val)) = D.cod1 (D.dom2 (D.id2 (phi F α.dom.dom))) := by
      rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]
    calc D.hcomp (D.id2 (phiInv F β.dom.cod)) (D.hcomp (F.mapTwo (C.hcomp β.val α.val _)) (D.id2 (phi F α.dom.dom)) _) _
        = D.hcomp (D.id2 (phiInv F β.dom.cod))
            (D.hcomp (D.hcomp (F.mapTwo β.val) (F.mapTwo α.val) hba) (D.id2 (phi F α.dom.dom))
              (by rw [D.dom2_hcomp, D.dom1_comp1]; exact hR1))
            (by rw [D.dom2_hcomp, D.cod1_comp1, D.dom2_hcomp, D.cod1_comp1]; exact hL1) :=
          hcomp_congr rfl (hcomp_congr (F.map_hcomp β.val α.val _ hba) rfl)
      _ = D.hcomp (D.id2 (phiInv F β.dom.cod))
            (D.hcomp (F.mapTwo β.val) (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hR1)
              (by rw [D.dom2_hcomp, D.cod1_comp1]; exact hba))
            (by rw [D.dom2_hcomp, D.cod1_comp1]; exact hL1) :=
          hcomp_congr rfl (D.hcomp_assoc _ _ _ hba hR1 _ _)
      _ = D.hcomp (D.hcomp (D.id2 (phiInv F β.dom.cod)) (F.mapTwo β.val) hL1)
            (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hR1)
            (by rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.cod1_comp1]; exact hba) :=
          (D.hcomp_assoc _ _ _ hL1 _ _ _).symm
      _ = D.hcomp (D.hcomp (D.hcomp (D.id2 (phiInv F β.dom.cod)) (F.mapTwo β.val) hL1) (D.id2 (phi F β.dom.dom))
            (by rw [D.dom2_hcomp, D.dom1_comp1, F.map_dom2, F.map_dom1, β.hdom, β.dom.hdom, D.dom2_id2, (phiPack F β.dom.dom).2.2.1]))
            (D.hcomp (D.id2 (phiInv F α.dom.cod)) (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hR1)
              (by rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod, D.dom2_id2, (phiPack F α.dom.cod).2.2.2.1]))
            (by rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.cod1_comp1]; exact hmid_ok) :=
          (hcomp_mid_cancel hmid).symm
      _ = D.hcomp (D.hcomp (D.id2 (phiInv F β.dom.cod)) (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) _) _)
            (D.hcomp (D.id2 (phiInv F α.dom.cod)) (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hR1) _) _ :=
          hcomp_congr (D.hcomp_assoc _ _ _ hL1 _ _ _) rfl
  map_unit := rfl
  map_tensorObj := evalD_append F
  map_tensorOne (f g : LOne C) := by
    dsimp [listRep]
    have hphi := phi_append F f.dom g.dom (by rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F f.dom).2.2.1, (phiPack F g.dom).2.2.1])
    have hphiInv := phiInv_append F f.cod g.cod (by rw [D.dom1_tensorOne, (phiPack F f.cod).2.2.2.1, (phiPack F g.cod).2.2.2.1, F.cod1_muInv])
    have hnat : D.comp1 (F.mapOne (C.tensorOne f.val g.val)) (F.mu (evalObj C f.dom) (evalObj C g.dom))
        (by rw [F.map_dom1, C.dom1_tensorOne, f.hdom, g.hdom, F.cod1_mu]) =
        D.comp1 (F.mu (evalObj C f.cod) (evalObj C g.cod)) (D.tensorOne (F.mapOne f.val) (F.mapOne g.val))
        (by rw [F.dom1_mu, D.cod1_tensorOne, F.map_cod1, F.map_cod1, f.hcod, g.hcod]) := by
      have hn := F.mu_nat1 f.val g.val
        (by rw [F.map_dom1, C.dom1_tensorOne, F.cod1_mu])
        (by rw [F.dom1_mu, D.cod1_tensorOne, F.map_cod1, F.map_cod1])
      exact (comp1_congr rfl (congrArg₂ F.mu f.hdom.symm g.hdom.symm)).trans
        (hn.trans (comp1_congr (congrArg₂ F.mu f.hcod g.hcod) rfl))
    have hc : D.comp1 (F.muInv (evalObj C f.cod) (evalObj C g.cod)) (F.mu (evalObj C f.cod) (evalObj C g.cod))
        (by rw [F.dom1_muInv, F.cod1_mu]) =
        D.id1 (D.dom1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod))) := by
      rw [F.muInv_mu, D.dom1_tensorOne, (phiPack F f.cod).2.2.2.1, (phiPack F g.cod).2.2.2.1]
    have ht1 : D.dom1 (D.tensorOne (F.mapOne f.val) (F.mapOne g.val)) =
        D.cod1 (D.tensorOne (phi F f.dom) (phi F g.dom)) := by
      rw [D.dom1_tensorOne, D.cod1_tensorOne, F.map_dom1, F.map_dom1, f.hdom, g.hdom, (phiPack F f.dom).2.2.1, (phiPack F g.dom).2.2.1]
    have ht2 : D.dom1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) =
        D.cod1 (D.comp1 (D.tensorOne (F.mapOne f.val) (F.mapOne g.val)) (D.tensorOne (phi F f.dom) (phi F g.dom)) ht1) := by
      rw [D.cod1_comp1, D.dom1_tensorOne, D.cod1_tensorOne, F.map_cod1, F.map_cod1, f.hcod, g.hcod, (phiPack F f.cod).2.2.2.1, (phiPack F g.cod).2.2.2.1]
    have hmi : D.dom1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) = D.cod1 (F.muInv (evalObj C f.cod) (evalObj C g.cod)) := by
      rw [D.dom1_tensorOne, (phiPack F f.cod).2.2.2.1, (phiPack F g.cod).2.2.2.1, F.cod1_muInv]
    have hmp : D.dom1 (F.mu (evalObj C f.dom) (evalObj C g.dom)) = D.cod1 (D.tensorOne (phi F f.dom) (phi F g.dom)) := by
      rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F f.dom).2.2.1, (phiPack F g.dom).2.2.1]
    have hm1 : D.dom1 (F.mapOne (C.tensorOne f.val g.val)) = D.cod1 (F.mu (evalObj C f.dom) (evalObj C g.dom)) := by
      rw [F.map_dom1, C.dom1_tensorOne, f.hdom, g.hdom, F.cod1_mu]
    have hm2 : D.dom1 (D.comp1 (F.mapOne (C.tensorOne f.val g.val)) (F.mu (evalObj C f.dom) (evalObj C g.dom)) hm1) =
        D.cod1 (D.tensorOne (phi F f.dom) (phi F g.dom)) := by
      rw [D.dom1_comp1]; exact hmp
    have hm3 : D.dom1 (D.comp1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) (F.muInv (evalObj C f.cod) (evalObj C g.cod)) hmi) =
        D.cod1 (D.comp1 (D.comp1 (F.mapOne (C.tensorOne f.val g.val)) (F.mu (evalObj C f.dom) (evalObj C g.dom)) hm1)
          (D.tensorOne (phi F f.dom) (phi F g.dom)) hm2) := by
      rw [D.dom1_comp1, D.cod1_comp1, D.cod1_comp1, F.dom1_muInv, F.map_cod1, C.cod1_tensorOne, f.hcod, g.hcod]
    calc D.comp1 (phiInv F (f.cod ++ g.cod)) (D.comp1 (F.mapOne (C.tensorOne f.val g.val)) (phi F (f.dom ++ g.dom)) _) _
        = D.comp1 (D.comp1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) (F.muInv (evalObj C f.cod) (evalObj C g.cod)) hmi)
            (D.comp1 (D.comp1 (F.mapOne (C.tensorOne f.val g.val)) (F.mu (evalObj C f.dom) (evalObj C g.dom)) hm1)
              (D.tensorOne (phi F f.dom) (phi F g.dom)) hm2) hm3 :=
          comp1_congr hphiInv ((comp1_congr rfl hphi).trans (D.assoc1 _ _ _ hm1 hmp hm2 (by rw [D.cod1_comp1]; exact hm1)).symm)
      _ = D.comp1 (D.comp1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) (F.muInv (evalObj C f.cod) (evalObj C g.cod)) hmi)
            (D.comp1 (F.mu (evalObj C f.cod) (evalObj C g.cod))
              (D.comp1 (D.tensorOne (F.mapOne f.val) (F.mapOne g.val)) (D.tensorOne (phi F f.dom) (phi F g.dom)) ht1)
              (by rw [D.cod1_comp1, F.dom1_mu, D.cod1_tensorOne, F.map_cod1, F.map_cod1, f.hcod, g.hcod]))
            (by rw [D.dom1_comp1, D.cod1_comp1, F.dom1_muInv, F.cod1_mu]) :=
          comp1_congr rfl ((comp1_congr hnat rfl).trans (D.assoc1 _ _ _
            (by rw [F.dom1_mu, D.cod1_tensorOne, F.map_cod1, F.map_cod1, f.hcod, g.hcod]) ht1
            (by rw [D.dom1_comp1]; exact ht1)
            (by rw [D.cod1_comp1, F.dom1_mu, D.cod1_tensorOne, F.map_cod1, F.map_cod1, f.hcod, g.hcod])))
      _ = D.comp1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod))
            (D.comp1 (D.tensorOne (F.mapOne f.val) (F.mapOne g.val)) (D.tensorOne (phi F f.dom) (phi F g.dom)) ht1) ht2 :=
          comp1_mid_cancel hc
      _ = D.tensorOne _ _ := by
          have hf1 : D.dom1 (F.mapOne f.val) = D.cod1 (phi F f.dom) := by rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1]
          have hg1 : D.dom1 (F.mapOne g.val) = D.cod1 (phi F g.dom) := by rw [F.map_dom1, g.hdom, (phiPack F g.dom).2.2.1]
          have hf2 : D.dom1 (phiInv F f.cod) = D.cod1 (D.comp1 (F.mapOne f.val) (phi F f.dom) hf1) := by rw [D.cod1_comp1, F.map_cod1, f.hcod, (phiPack F f.cod).2.2.2.1]
          have hg2 : D.dom1 (phiInv F g.cod) = D.cod1 (D.comp1 (F.mapOne g.val) (phi F g.dom) hg1) := by rw [D.cod1_comp1, F.map_cod1, g.hcod, (phiPack F g.cod).2.2.2.1]
          have ht2' : D.dom1 (D.tensorOne (phiInv F f.cod) (phiInv F g.cod)) = D.cod1 (D.tensorOne (D.comp1 (F.mapOne f.val) (phi F f.dom) hf1) (D.comp1 (F.mapOne g.val) (phi F g.dom) hg1)) := by
            rw [D.dom1_tensorOne, D.cod1_tensorOne, D.cod1_comp1, D.cod1_comp1, F.map_cod1, F.map_cod1, f.hcod, g.hcod, (phiPack F f.cod).2.2.2.1, (phiPack F g.cod).2.2.2.1]
          exact (comp1_congr rfl (D.tensorOne_comp1 (F.mapOne f.val) (phi F f.dom) (F.mapOne g.val) (phi F g.dom) hf1 hg1 ht1).symm).trans (D.tensorOne_comp1 _ _ _ _ hf2 hg2 ht2').symm
  map_tensorTwo (α β : LTwo C) := by
    dsimp [listRep]
    have hphi := phi_append F α.dom.dom β.dom.dom (by rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F α.dom.dom).2.2.1, (phiPack F β.dom.dom).2.2.1])
    have hphiInv := phiInv_append F α.dom.cod β.dom.cod (by rw [D.dom1_tensorOne, (phiPack F α.dom.cod).2.2.2.1, (phiPack F β.dom.cod).2.2.2.1, F.cod1_muInv])
    have hnat2 : D.hcomp (F.mapTwo (C.tensorTwo α.val β.val)) (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom)))
        (by rw [F.map_dom2, F.map_dom1, C.dom2_tensorTwo, C.dom1_tensorOne, α.hdom, β.hdom, α.dom.hdom, β.dom.hdom, D.dom2_id2, F.cod1_mu]) =
        D.hcomp (D.id2 (F.mu (evalObj C α.dom.cod) (evalObj C β.dom.cod))) (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))
        (by rw [D.dom2_id2, F.dom1_mu, D.dom2_tensorTwo, D.cod1_tensorOne, F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod]) := by
      have hn := F.mu_nat2 α.val β.val
        (by rw [F.map_dom2, F.map_dom1, C.dom2_tensorTwo, C.dom1_tensorOne, D.dom2_id2, F.cod1_mu])
        (by rw [D.dom2_id2, F.dom1_mu, D.dom2_tensorTwo, D.cod1_tensorOne, F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1])
      exact (hcomp_congr rfl (congrArg D.id2 (congrArg₂ F.mu ((congrArg C.dom1 α.hdom).trans α.dom.hdom).symm ((congrArg C.dom1 β.hdom).trans β.dom.hdom).symm))).trans
        (hn.trans (hcomp_congr (congrArg D.id2 (congrArg₂ F.mu ((congrArg C.cod1 α.hdom).trans α.dom.hcod) ((congrArg C.cod1 β.hdom).trans β.dom.hcod))) rfl))
    have hc : D.hcomp (D.id2 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod)))
        (D.id2 (F.mu (evalObj C α.dom.cod) (evalObj C β.dom.cod)))
        (by rw [D.dom2_id2, D.dom2_id2, F.dom1_muInv, F.cod1_mu]) =
        D.id2 (D.id1 (D.dom1 (D.dom2 (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))))) := by
      rw [D.hcomp_id2 _ _ (by rw [F.dom1_muInv, F.cod1_mu]), F.muInv_mu, D.dom2_id2, D.dom1_tensorOne,
        (phiPack F α.dom.cod).2.2.2.1, (phiPack F β.dom.cod).2.2.2.1]
    have ht1 : D.dom1 (D.dom2 (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))) =
        D.cod1 (D.dom2 (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom)))) := by
      rw [D.dom2_tensorTwo, D.dom1_tensorOne, F.map_dom2, F.map_dom2, F.map_dom1, F.map_dom1,
        α.hdom, β.hdom, α.dom.hdom, β.dom.hdom, D.dom2_id2, D.cod1_tensorOne, (phiPack F α.dom.dom).2.2.1, (phiPack F β.dom.dom).2.2.1]
    have ht2 : D.dom1 (D.dom2 (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))) =
        D.cod1 (D.dom2 (D.hcomp (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val)) (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) ht1)) := by
      rw [D.dom2_id2, D.dom1_tensorOne, D.dom2_hcomp, D.cod1_comp1, D.dom2_tensorTwo, D.cod1_tensorOne,
        F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod,
        (phiPack F α.dom.cod).2.2.2.1, (phiPack F β.dom.cod).2.2.2.1]
    have hhi : D.dom1 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)) = D.cod1 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod)) := by
      rw [D.dom1_tensorOne, (phiPack F α.dom.cod).2.2.2.1, (phiPack F β.dom.cod).2.2.2.1, F.cod1_muInv]
    have hhi2 : D.dom1 (D.dom2 (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))) =
        D.cod1 (D.dom2 (D.id2 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod)))) := by
      rw [D.dom2_id2, D.dom2_id2]; exact hhi
    have hhp : D.dom1 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom)) = D.cod1 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom)) := by
      rw [F.dom1_mu, D.cod1_tensorOne, (phiPack F α.dom.dom).2.2.1, (phiPack F β.dom.dom).2.2.1]
    have hhp2 : D.dom1 (D.dom2 (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom)))) =
        D.cod1 (D.dom2 (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom)))) := by
      rw [D.dom2_id2, D.dom2_id2]; exact hhp
    have hm1 : D.dom1 (D.dom2 (F.mapTwo (C.tensorTwo α.val β.val))) =
        D.cod1 (D.dom2 (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom)))) := by
      rw [F.map_dom2, F.map_dom1, C.dom2_tensorTwo, C.dom1_tensorOne, α.hdom, β.hdom, α.dom.hdom, β.dom.hdom, D.dom2_id2, F.cod1_mu]
    have hm2 : D.dom1 (D.dom2 (D.hcomp (F.mapTwo (C.tensorTwo α.val β.val)) (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom))) hm1)) =
        D.cod1 (D.dom2 (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom)))) := by
      rw [D.dom2_hcomp, D.dom1_comp1]; exact hhp2
    have hm3 : D.dom1 (D.dom2 (D.hcomp (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))
          (D.id2 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod))) hhi2)) =
        D.cod1 (D.dom2 (D.hcomp (D.hcomp (F.mapTwo (C.tensorTwo α.val β.val)) (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom))) hm1)
          (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) hm2)) := by
      rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.cod1_comp1, D.dom2_hcomp, D.cod1_comp1,
        D.dom2_id2, F.dom1_muInv, F.map_dom2, F.map_cod1, C.dom2_tensorTwo, C.cod1_tensorOne, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod]
    calc D.hcomp (D.id2 (phiInv F (α.dom.cod ++ β.dom.cod)))
          (D.hcomp (F.mapTwo (C.tensorTwo α.val β.val)) (D.id2 (phi F (α.dom.dom ++ β.dom.dom))) _) _
        = D.hcomp (D.hcomp (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))
            (D.id2 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod))) hhi2)
            (D.hcomp (D.hcomp (F.mapTwo (C.tensorTwo α.val β.val)) (D.id2 (F.mu (evalObj C α.dom.dom) (evalObj C β.dom.dom))) hm1)
              (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) hm2) hm3 := by
          refine hcomp_congr ((congrArg D.id2 hphiInv).trans (D.hcomp_id2 _ _ hhi hhi2).symm) ?_
          exact (hcomp_congr rfl ((congrArg D.id2 hphi).trans (D.hcomp_id2 _ _ hhp hhp2).symm)).trans
            (D.hcomp_assoc _ _ _ hm1 hhp2 hm2 (by rw [D.dom2_hcomp, D.cod1_comp1]; exact hm1)).symm
      _ = D.hcomp (D.hcomp (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))
            (D.id2 (F.muInv (evalObj C α.dom.cod) (evalObj C β.dom.cod))) hhi2)
            (D.hcomp (D.id2 (F.mu (evalObj C α.dom.cod) (evalObj C β.dom.cod)))
              (D.hcomp (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))
                (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) ht1)
              (by rw [D.dom2_hcomp, D.cod1_comp1, D.dom2_id2, F.dom1_mu, D.dom2_tensorTwo, D.cod1_tensorOne, F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod]))
            (by rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.cod1_comp1, D.dom2_id2, D.dom2_id2, F.dom1_muInv, F.cod1_mu]) :=
          hcomp_congr rfl ((hcomp_congr hnat2 rfl).trans (D.hcomp_assoc (D.id2 (F.mu (evalObj C α.dom.cod) (evalObj C β.dom.cod))) (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val)) (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) (by rw [D.dom2_id2, F.dom1_mu, D.dom2_tensorTwo, D.cod1_tensorOne, F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod]) ht1 (by rw [D.dom2_hcomp, D.dom1_comp1]; exact ht1) (by rw [D.dom2_hcomp, D.cod1_comp1, D.dom2_id2, F.dom1_mu, D.dom2_tensorTwo, D.cod1_tensorOne, F.map_dom2, F.map_dom2, F.map_cod1, F.map_cod1, α.hdom, β.hdom, α.dom.hcod, β.dom.hcod])))
      _ = D.hcomp (D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)))
            (D.hcomp (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))
              (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) ht1) ht2 :=
          hcomp_mid_cancel hc
      _ = D.tensorTwo _ _ := by
          have hi1 : D.id2 (D.tensorOne (phiInv F α.dom.cod) (phiInv F β.dom.cod)) =
              D.tensorTwo (D.id2 (phiInv F α.dom.cod)) (D.id2 (phiInv F β.dom.cod)) := (D.tensorTwo_id2 _ _).symm
          have hα1 : D.dom1 (D.dom2 (F.mapTwo α.val)) = D.cod1 (D.dom2 (D.id2 (phi F α.dom.dom))) := by rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]
          have hβ1 : D.dom1 (D.dom2 (F.mapTwo β.val)) = D.cod1 (D.dom2 (D.id2 (phi F β.dom.dom))) := by rw [F.map_dom2, F.map_dom1, β.hdom, β.dom.hdom, D.dom2_id2, (phiPack F β.dom.dom).2.2.1]
          have hα2 : D.dom1 (D.dom2 (D.id2 (phiInv F α.dom.cod))) = D.cod1 (D.dom2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hα1)) := by rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod, D.dom2_id2, (phiPack F α.dom.cod).2.2.2.1]
          have hβ2 : D.dom1 (D.dom2 (D.id2 (phiInv F β.dom.cod))) = D.cod1 (D.dom2 (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβ1)) := by rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, β.hdom, β.dom.hcod, D.dom2_id2, (phiPack F β.dom.cod).2.2.2.1]
          have ht1' : D.dom1 (D.dom2 (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))) =
              D.cod1 (D.dom2 (D.tensorTwo (D.id2 (phi F α.dom.dom)) (D.id2 (phi F β.dom.dom)))) := by
            rw [D.tensorTwo_id2]; exact ht1
          have hi2 : D.hcomp (D.tensorTwo (F.mapTwo α.val) (F.mapTwo β.val))
              (D.id2 (D.tensorOne (phi F α.dom.dom) (phi F β.dom.dom))) ht1 =
              D.tensorTwo (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hα1)
                (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβ1) :=
            (hcomp_congr rfl (D.tensorTwo_id2 _ _).symm).trans (D.tensorTwo_hcomp _ _ _ _ hα1 hβ1 ht1').symm
          have ht2' : D.dom1 (D.dom2 (D.tensorTwo (D.id2 (phiInv F α.dom.cod)) (D.id2 (phiInv F β.dom.cod)))) =
              D.cod1 (D.dom2 (D.tensorTwo (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) hα1)
                (D.hcomp (F.mapTwo β.val) (D.id2 (phi F β.dom.dom)) hβ1))) := by
            rw [← hi1, ← hi2]; exact ht2
          exact (hcomp_congr hi1 hi2).trans (D.tensorTwo_hcomp _ _ _ _ hα2 hβ2 ht2').symm

private def strictNatIso {C D : StrictMonTwoCat} (F : StrongMonTwoFunctor C D) :
    TwoNatIso (strictF F).toTwoFunctor F.toTwoFunctor (evalFunctor C).toTwoFunctor where
  comp := phi F
  inv := phiInv F
  dom1_comp L := (phiPack F L).2.1
  cod1_comp L := (phiPack F L).2.2.1
  dom1_inv L := (phiPack F L).2.2.2.1
  cod1_inv L := (phiPack F L).2.2.2.2.1
  inv_comp L h := (phiPack F L).2.2.2.2.2.1 h
  comp_inv L h := (phiPack F L).2.2.2.2.2.2 h
  nat1 (f : LOne C) _ _ := by
    dsimp [strictF, evalFunctor, listRep]
    have h1 : D.dom1 (phi F f.cod) = D.cod1 (phiInv F f.cod) := by
      rw [(phiPack F f.cod).2.1, (phiPack F f.cod).2.2.2.2.1]
    have h2 : D.dom1 (D.comp1 (phi F f.cod) (phiInv F f.cod) h1) =
        D.cod1 (D.comp1 (F.mapOne f.val) (phi F f.dom) (by rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1])) := by
      rw [D.dom1_comp1, D.cod1_comp1, (phiPack F f.cod).2.2.2.1, F.map_cod1, f.hcod]
    refine ((D.assoc1 (phi F f.cod) (phiInv F f.cod) _ h1 _ h2 _).symm.trans ?_).symm
    have hc : D.cod1 (D.comp1 (F.mapOne f.val) (phi F f.dom) (by rw [F.map_dom1, f.hdom, (phiPack F f.dom).2.2.1])) = F.mapObj (evalObj C f.cod) := by
      rw [D.cod1_comp1, F.map_cod1, f.hcod]
    exact comp1_id_l (((phiPack F f.cod).2.2.2.2.2.2 h1).trans (congrArg D.id1 hc.symm))
  nat2 (α : LTwo C) _ _ := by
    dsimp [strictF, evalFunctor, listRep]
    have h1 : D.dom1 (D.dom2 (D.id2 (phi F α.dom.cod))) = D.cod1 (D.dom2 (D.id2 (phiInv F α.dom.cod))) := by
      rw [D.dom2_id2, D.dom2_id2, (phiPack F α.dom.cod).2.1, (phiPack F α.dom.cod).2.2.2.2.1]
    have h2 : D.dom1 (D.dom2 (D.hcomp (D.id2 (phi F α.dom.cod)) (D.id2 (phiInv F α.dom.cod)) h1)) =
        D.cod1 (D.dom2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom))
          (by rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]))) := by
      rw [D.dom2_hcomp, D.dom1_comp1, D.dom2_hcomp, D.cod1_comp1, D.dom2_id2, (phiPack F α.dom.cod).2.2.2.1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod]
    refine ((D.hcomp_assoc (D.id2 (phi F α.dom.cod)) (D.id2 (phiInv F α.dom.cod)) _ h1 _ h2 _).symm.trans ?_).symm
    have hc : D.cod1 (D.dom2 (D.hcomp (F.mapTwo α.val) (D.id2 (phi F α.dom.dom)) (by rw [F.map_dom2, F.map_dom1, α.hdom, α.dom.hdom, D.dom2_id2, (phiPack F α.dom.dom).2.2.1]))) = F.mapObj (evalObj C α.dom.cod) := by
      rw [D.dom2_hcomp, D.cod1_comp1, F.map_dom2, F.map_cod1, α.hdom, α.dom.hcod]
    exact hcomp_id_l ((D.hcomp_id2 _ _ (by rw [(phiPack F α.dom.cod).2.1, (phiPack F α.dom.cod).2.2.2.2.1]) h1).trans
      (congrArg D.id2 (((phiPack F α.dom.cod).2.2.2.2.2.2 (by rw [(phiPack F α.dom.cod).2.1, (phiPack F α.dom.cod).2.2.2.2.1])).trans (congrArg D.id1 hc.symm))))

/-! ### 3. Non-vacuity witness: genuinely non-strict strong monoidal 2-functor -/

private def unitMonTwoCat : StrictMonTwoCat where
  Obj := Unit; One := Unit; Two := Unit
  dom1 _ := (); cod1 _ := (); id1 _ := (); comp1 _ _ _ := ()
  dom1_id1 _ := rfl; cod1_id1 _ := rfl; dom1_comp1 _ _ _ := rfl; cod1_comp1 _ _ _ := rfl
  id1_comp1 _ _ := rfl; comp1_id1 _ _ := rfl; assoc1 _ _ _ _ _ _ _ := rfl
  dom2 _ := (); cod2 _ := (); dom2_dom1 _ := rfl; dom2_cod1 _ := rfl
  id2 _ := (); vcomp _ _ _ := (); hcomp _ _ _ := ()
  dom2_id2 _ := rfl; cod2_id2 _ := rfl; dom2_vcomp _ _ _ := rfl; cod2_vcomp _ _ _ := rfl
  id2_vcomp _ _ := rfl; vcomp_id2 _ _ := rfl; vcomp_assoc _ _ _ _ _ _ _ := rfl
  dom2_hcomp _ _ _ := rfl; cod2_hcomp _ _ _ _ := rfl
  id2_hcomp_left _ _ := rfl; id2_hcomp_right _ _ := rfl
  hcomp_assoc _ _ _ _ _ _ _ := rfl; hcomp_id2 _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ := rfl
  unit := (); tensorObj _ _ := ()
  unit_tensorObj _ := rfl; tensorObj_unit _ := rfl; tensorObj_assoc _ _ _ := rfl
  tensorOne _ _ := (); dom1_tensorOne _ _ := rfl; cod1_tensorOne _ _ := rfl
  tensorOne_id1 _ _ := rfl; tensorOne_comp1 _ _ _ _ _ _ _ := rfl
  unit_tensorOne _ := rfl; tensorOne_unit _ := rfl; tensorOne_assoc _ _ _ := rfl
  tensorTwo _ _ := (); dom2_tensorTwo _ _ := rfl; cod2_tensorTwo _ _ := rfl
  tensorTwo_id2 _ _ := rfl; tensorTwo_vcomp _ _ _ _ _ _ _ := rfl
  tensorTwo_hcomp _ _ _ _ _ _ _ := rfl
  unit_tensorTwo _ := rfl; tensorTwo_unit _ := rfl; tensorTwo_assoc _ _ _ := rfl

private def boolChaosMonTwoCat : StrictMonTwoCat where
  Obj := Bool; One := Bool × Bool; Two := Bool × Bool
  dom1 f := f.1; cod1 f := f.2; id1 b := (b, b); comp1 g f _ := (f.1, g.2)
  dom1_id1 _ := rfl; cod1_id1 _ := rfl; dom1_comp1 _ _ _ := rfl; cod1_comp1 _ _ _ := rfl
  id1_comp1 _ _ := rfl; comp1_id1 _ _ := rfl; assoc1 _ _ _ _ _ _ _ := rfl
  dom2 α := α; cod2 α := α; dom2_dom1 _ := rfl; dom2_cod1 _ := rfl
  id2 f := f; vcomp _ α _ := α; hcomp β α _ := (α.1, β.2)
  dom2_id2 _ := rfl; cod2_id2 _ := rfl; dom2_vcomp _ _ _ := rfl; cod2_vcomp _ _ h := h.symm
  id2_vcomp _ _ := rfl; vcomp_id2 _ _ := rfl; vcomp_assoc _ _ _ _ _ _ _ := rfl
  dom2_hcomp _ _ _ := rfl; cod2_hcomp _ _ _ _ := rfl
  id2_hcomp_left _ _ := rfl; id2_hcomp_right _ _ := rfl
  hcomp_assoc _ _ _ _ _ _ _ := rfl; hcomp_id2 _ _ _ _ := rfl
  interchange _ _ _ _ _ _ _ _ _ _ := rfl
  unit := false; tensorObj a b := a || b
  unit_tensorObj a := by cases a <;> rfl
  tensorObj_unit a := by cases a <;> rfl
  tensorObj_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  tensorOne f g := (f.1 || g.1, f.2 || g.2)
  dom1_tensorOne _ _ := rfl; cod1_tensorOne _ _ := rfl
  tensorOne_id1 _ _ := rfl; tensorOne_comp1 _ _ _ _ _ _ _ := rfl
  unit_tensorOne f := Prod.ext (by cases f.1 <;> rfl) (by cases f.2 <;> rfl)
  tensorOne_unit f := Prod.ext (by cases f.1 <;> rfl) (by cases f.2 <;> rfl)
  tensorOne_assoc f g h := Prod.ext (by cases f.1 <;> cases g.1 <;> cases h.1 <;> rfl)
    (by cases f.2 <;> cases g.2 <;> cases h.2 <;> rfl)
  tensorTwo α β := (α.1 || β.1, α.2 || β.2)
  dom2_tensorTwo _ _ := rfl; cod2_tensorTwo _ _ := rfl
  tensorTwo_id2 _ _ := rfl; tensorTwo_vcomp _ _ _ _ _ _ _ := rfl
  tensorTwo_hcomp _ _ _ _ _ _ _ := rfl
  unit_tensorTwo α := Prod.ext (by cases α.1 <;> rfl) (by cases α.2 <;> rfl)
  tensorTwo_unit α := Prod.ext (by cases α.1 <;> rfl) (by cases α.2 <;> rfl)
  tensorTwo_assoc α β γ := Prod.ext (by cases α.1 <;> cases β.1 <;> cases γ.1 <;> rfl)
    (by cases α.2 <;> cases β.2 <;> cases γ.2 <;> rfl)

private def nonStrictF : StrongMonTwoFunctor unitMonTwoCat boolChaosMonTwoCat where
  mapObj _ := true; mapOne _ := (true, true); mapTwo _ := (true, true)
  map_dom1 _ := rfl; map_cod1 _ := rfl; map_id1 _ := rfl; map_comp1 _ _ _ _ := rfl
  map_dom2 _ := rfl; map_cod2 _ := rfl; map_id2 _ := rfl
  map_vcomp _ _ _ _ := rfl; map_hcomp _ _ _ _ := rfl
  eps := (false, true); epsInv := (true, false)
  dom1_eps := rfl; cod1_eps := rfl; dom1_epsInv := rfl; cod1_epsInv := rfl
  epsInv_eps _ := rfl; eps_epsInv _ := rfl
  mu _ _ := (true, true); muInv _ _ := (true, true)
  dom1_mu _ _ := rfl; cod1_mu _ _ := rfl; dom1_muInv _ _ := rfl; cod1_muInv _ _ := rfl
  muInv_mu _ _ _ := rfl; mu_muInv _ _ _ := rfl
  mu_nat1 _ _ _ _ := rfl; mu_nat2 _ _ _ _ := rfl
  left_unit _ _ := rfl; right_unit _ _ := rfl; assoc_coh _ _ _ _ _ := rfl

end OMA.P_mo_389710

theorem OMA.solution : type_of% @OMA.S_mo_389710.main :=
  ⟨fun C _ F => ⟨OMA.P_mo_389710.listRep C, OMA.P_mo_389710.evalFunctor C,
                 OMA.P_mo_389710.strictF F, OMA.P_mo_389710.isEquiv_evalFunctor C,
                 ⟨OMA.P_mo_389710.strictNatIso F⟩⟩,
   ⟨OMA.P_mo_389710.unitMonTwoCat, OMA.P_mo_389710.boolChaosMonTwoCat,
    OMA.P_mo_389710.nonStrictF, fun h => Bool.noConfusion h⟩⟩
