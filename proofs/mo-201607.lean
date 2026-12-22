import OMAStatements.S_mo_201607

open OMA.S_mo_201607

universe u u₁ u₂

/-! ## Section 1: Basic Categorical and Homotopy Category Infrastructure -/

private theorem natTrans_ext {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Ftr C D}
    {α β : NatTrans F G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr
  funext X
  exact h X

private theorem isIso_comp {C : Cat.{u}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp f g) := by
  rcases hf with ⟨f', hf1, hf2⟩
  rcases hg with ⟨g', hg1, hg2⟩
  refine ⟨C.comp g' f', ?_, ?_⟩
  · rw [C.assoc, ← C.assoc g g' f', hg1, C.id_comp, hf1]
  · rw [C.assoc, ← C.assoc f' f g, hf2, C.id_comp, hg2]

private theorem isIso_symm {C : Cat.{u}} {X Y : C.Obj} {f : C.Hom X Y} {g : C.Hom Y X}
    (h1 : C.comp f g = C.id X) (h2 : C.comp g f = C.id Y) : IsIso C g :=
  ⟨f, h2, h1⟩

private theorem isIso_left_cancel_iff {C : Cat.{u}} {X Y Z : C.Obj}
    {α : C.Hom X Y} (hα : IsIso C α) (g : C.Hom Y Z) :
    IsIso C (C.comp α g) ↔ IsIso C g := by
  constructor
  · intro hαg
    rcases hα with ⟨α', hα1, hα2⟩
    have hinv : IsIso C α' := isIso_symm hα1 hα2
    have hcomp := isIso_comp hinv hαg
    rw [← C.assoc, hα2, C.id_comp] at hcomp
    exact hcomp
  · exact isIso_comp hα

private theorem isIso_cancel_left {C : Cat.{u}} {X Y Z : C.Obj}
    {e : C.Hom X Y} (he : IsIso C e) {f g : C.Hom Y Z}
    (h : C.comp e f = C.comp e g) : f = g := by
  rcases he with ⟨e', _, he2⟩
  have h1 := congrArg (C.comp e') h
  rw [← C.assoc, ← C.assoc, he2, C.id_comp, C.id_comp] at h1
  exact h1

private theorem isIso_cancel_right {C : Cat.{u}} {X Y Z : C.Obj}
    {e : C.Hom Y Z} (he : IsIso C e) {f g : C.Hom X Y}
    (h : C.comp f e = C.comp g e) : f = g := by
  rcases he with ⟨e', he1, _⟩
  have h1 := congrArg (fun k => C.comp k e') h
  rw [C.assoc, C.assoc, he1, C.comp_id, C.comp_id] at h1
  exact h1

private theorem ftr_preserves_isIso {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Ftr C D)
    {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso C f) : IsIso D (F.map f) := by
  rcases hf with ⟨g, h1, h2⟩
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, h1, F.map_id]
  · rw [← F.map_comp, h2, F.map_id]

private theorem hoInv_right {M : HomotopicalCat.{u}} {X Y : M.Obj}
    (w : M.Hom X Y) (hw : M.W w) :
    (Ho M).comp ((locFtr M).map w) (hoInv M w hw) = (Ho M).id X :=
  Quot.sound (HoRel.fwd_bwd w hw (.nil X))

private theorem hoInv_left {M : HomotopicalCat.{u}} {X Y : M.Obj}
    (w : M.Hom X Y) (hw : M.W w) :
    (Ho M).comp (hoInv M w hw) ((locFtr M).map w) = (Ho M).id Y :=
  Quot.sound (HoRel.bwd_fwd w hw (.nil Y))

private theorem locFtr_isIso_of_W {M : HomotopicalCat.{u}} {X Y : M.Obj}
    (w : M.Hom X Y) (hw : M.W w) : IsIso (Ho M) ((locFtr M).map w) :=
  ⟨hoInv M w hw, hoInv_right w hw, hoInv_left w hw⟩

private def zigzagMap {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (H : Ftr M.toCat N.toCat) (hH : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.W f → N.W (H.map f))
    {X Y : M.Obj} : ZigZag M X Y → ZigZag N (H.obj X) (H.obj Y)
  | .nil X => .nil (H.obj X)
  | .fwd f p => .fwd (H.map f) (zigzagMap H hH p)
  | .bwd w hw p => .bwd (H.map w) (hH w hw) (zigzagMap H hH p)

private theorem zigzagMap_append {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (H : Ftr M.toCat N.toCat) (hH : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.W f → N.W (H.map f))
    {X Y Z : M.Obj} (p : ZigZag M X Y) (q : ZigZag M Y Z) :
    zigzagMap H hH (p.append q) = (zigzagMap H hH p).append (zigzagMap H hH q) := by
  induction p with
  | nil _ => rfl
  | fwd f _ ih => exact congrArg (ZigZag.fwd (H.map f)) (ih q)
  | bwd w hw _ ih => exact congrArg (ZigZag.bwd (H.map w) (hH w hw)) (ih q)

private theorem zigzagMap_rel {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (H : Ftr M.toCat N.toCat) (hH : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.W f → N.W (H.map f))
    {X Y : M.Obj} {p q : ZigZag M X Y} (h : HoRel M p q) :
    Quot.mk (HoRel N) (zigzagMap H hH p) = Quot.mk (HoRel N) (zigzagMap H hH q) := by
  induction h with
  | id_fwd p =>
    dsimp only [zigzagMap]
    rw [H.map_id]
    exact Quot.sound (HoRel.id_fwd _)
  | comp_fwd f g p =>
    dsimp only [zigzagMap]
    rw [H.map_comp]
    exact Quot.sound (HoRel.comp_fwd (H.map f) (H.map g) _)
  | bwd_fwd w hw p =>
    exact Quot.sound (HoRel.bwd_fwd (H.map w) (hH w hw) _)
  | fwd_bwd w hw p =>
    exact Quot.sound (HoRel.fwd_bwd (H.map w) (hH w hw) _)
  | cong_fwd f _ ih =>
    have h1 : ∀ {A B C : N.Obj} (a : N.Hom A B) {r₁ r₂ : ZigZag N B C},
        Quot.mk (HoRel N) r₁ = Quot.mk (HoRel N) r₂ →
        Quot.mk (HoRel N) (.fwd a r₁) = Quot.mk (HoRel N) (.fwd a r₂) := by
      intro A B C a r₁ r₂ hr
      exact congrArg (hoComp (Quot.mk (HoRel N) (.fwd a (.nil B)))) hr
    exact h1 (H.map f) ih
  | cong_bwd w hw _ ih =>
    have h1 : ∀ {A B C : N.Obj} (a : N.Hom B A) (ha : N.W a) {r₁ r₂ : ZigZag N B C},
        Quot.mk (HoRel N) r₁ = Quot.mk (HoRel N) r₂ →
        Quot.mk (HoRel N) (.bwd a ha r₁) = Quot.mk (HoRel N) (.bwd a ha r₂) := by
      intro A B C a ha r₁ r₂ hr
      exact congrArg (hoComp (Quot.mk (HoRel N) (.bwd a ha (.nil B)))) hr
    exact h1 (H.map w) (hH w hw) ih

private def hoLiftFtr {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (H : Ftr M.toCat N.toCat)
    (hH : ∀ {X Y : M.Obj} (f : M.Hom X Y), M.W f → N.W (H.map f)) :
    Ftr (Ho M) (Ho N) where
  obj X := H.obj X
  map := Quot.lift (fun p => Quot.mk (HoRel N) (zigzagMap H hH p)) (fun _ _ h => zigzagMap_rel H hH h)
  map_id _ := rfl
  map_comp f g := by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        exact congrArg (Quot.mk (HoRel N)) (zigzagMap_append H hH p q)

private theorem hoNatTrans_naturality {M : HomotopicalCat.{u₁}} {E : Cat.{u₂}}
    {F G : Ftr (Ho M) E}
    (app : ∀ X : M.Obj, E.Hom (F.obj X) (G.obj X))
    (hnat : ∀ {X Y : M.Obj} (f : M.Hom X Y),
      E.comp (F.map ((locFtr M).map f)) (app Y) = E.comp (app X) (G.map ((locFtr M).map f)))
    {X Y : M.Obj} (z : (Ho M).Hom X Y) :
    E.comp (F.map z) (app Y) = E.comp (app X) (G.map z) := by
  induction z using Quot.ind with
  | _ p =>
    induction p with
    | nil X =>
      change E.comp (F.map ((Ho M).id X)) (app X) = E.comp (app X) (G.map ((Ho M).id X))
      erw [F.map_id, G.map_id, E.id_comp, E.comp_id]
    | fwd f r ih =>
      have hsplit : Quot.mk (HoRel M) (ZigZag.fwd f r) =
          (Ho M).comp ((locFtr M).map f) (Quot.mk (HoRel M) r) := rfl
      erw [hsplit, F.map_comp, G.map_comp, E.assoc, ih, ← E.assoc, hnat f, E.assoc]; rfl
    | bwd w hw r ih =>
      have hsplit : Quot.mk (HoRel M) (ZigZag.bwd w hw r) =
          (Ho M).comp (hoInv M w hw) (Quot.mk (HoRel M) r) := rfl
      have hnat_inv : E.comp (F.map (hoInv M w hw)) (app _) =
          E.comp (app _) (G.map (hoInv M w hw)) := by
        have hFw : IsIso E (F.map ((locFtr M).map w)) :=
          ftr_preserves_isIso F (locFtr_isIso_of_W w hw)
        apply isIso_cancel_left hFw
        erw [← E.assoc, ← F.map_comp, hoInv_right, F.map_id, E.id_comp]
        erw [← E.assoc, hnat w, E.assoc, ← G.map_comp, hoInv_right, G.map_id, E.comp_id]
      erw [hsplit, F.map_comp, G.map_comp, E.assoc, ih, ← E.assoc, hnat_inv, E.assoc]

/-! ## Section 2: Part 1a & 1b — DHKS Universal Property and Choice-Independence -/

private theorem leftDef_Q_weq {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat} (dQ : LeftDeformation M N F)
    {X Y : M.Obj} (f : M.Hom X Y) (hf : M.W f) : M.W (dQ.Q.map f) := by
  have hnat := dQ.q.naturality f
  have hrhs : M.W (M.comp (dQ.q.app X) f) := M.W_comp (dQ.q_weq X) hf
  change M.comp (dQ.Q.map f) (dQ.q.app Y) = M.comp (dQ.q.app X) f at hnat
  rw [← hnat] at hrhs
  exact M.W_right_cancel (dQ.q_weq Y) hrhs

private theorem leftDef_FQ_weq {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat} (dQ : LeftDeformation M N F)
    {X Y : M.Obj} (f : M.Hom X Y) (hf : M.W f) : N.W (F.map (dQ.Q.map f)) :=
  dQ.F_homotopical_on_Sub (dQ.Q.map f) (dQ.Q_mem X) (dQ.Q_mem Y) (leftDef_Q_weq dQ f hf)

private def totalLeftDerived {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat} (dQ : LeftDeformation M N F) : Ftr (Ho M) (Ho N) :=
  hoLiftFtr (compFtr dQ.Q F) (fun f hf => leftDef_FQ_weq dQ f hf)

private def totalLeftDerivedEps {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat} (dQ : LeftDeformation M N F) :
    NatTrans (compFtr (locFtr M) (totalLeftDerived dQ)) (compFtr F (locFtr N)) where
  app X := (locFtr N).map (F.map (dQ.q.app X))
  naturality f := by
    change (Ho N).comp ((locFtr N).map (F.map (dQ.Q.map f))) ((locFtr N).map (F.map (dQ.q.app _))) =
      (Ho N).comp ((locFtr N).map (F.map (dQ.q.app _))) ((locFtr N).map (F.map f))
    erw [← (locFtr N).map_comp, ← (locFtr N).map_comp, ← F.map_comp, ← F.map_comp]
    have hnat : M.comp (dQ.Q.map f) (dQ.q.app _) = M.comp (dQ.q.app _) f := dQ.q.naturality f
    rw [hnat]; rfl

private theorem totalLeftDerived_universal {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat} (dQ : LeftDeformation M N F) :
    IsTotalLeftDerived F (totalLeftDerived dQ) (totalLeftDerivedEps dQ) := by
  intro G α
  constructor
  · let βapp : ∀ X : M.Obj, (Ho N).Hom (G.obj X) ((totalLeftDerived dQ).obj X) :=
      fun X => (Ho N).comp (G.map (hoInv M (dQ.q.app X) (dQ.q_weq X))) (α.app (dQ.Q.obj X))
    have hβnat : ∀ {X Y : M.Obj} (f : M.Hom X Y),
        (Ho N).comp (G.map ((locFtr M).map f)) (βapp Y) =
          (Ho N).comp (βapp X) ((totalLeftDerived dQ).map ((locFtr M).map f)) := by
      intro X Y f
      dsimp only [βapp]
      have hcomm : (Ho M).comp ((locFtr M).map f) (hoInv M (dQ.q.app Y) (dQ.q_weq Y)) =
          (Ho M).comp (hoInv M (dQ.q.app X) (dQ.q_weq X)) ((locFtr M).map (dQ.Q.map f)) := by
        apply isIso_cancel_right (locFtr_isIso_of_W (dQ.q.app Y) (dQ.q_weq Y))
        erw [(Ho M).assoc, hoInv_left, (Ho M).comp_id]
        apply isIso_cancel_left (locFtr_isIso_of_W (dQ.q.app X) (dQ.q_weq X))
        erw [← (Ho M).assoc, ← (Ho M).assoc, hoInv_right, (Ho M).id_comp]
        erw [← (locFtr M).map_comp, ← (locFtr M).map_comp]
        exact congrArg (locFtr M).map (dQ.q.naturality f).symm
      erw [← (Ho N).assoc, ← G.map_comp, hcomm, G.map_comp, (Ho N).assoc]
      have hα := α.naturality (dQ.Q.map f)
      change (Ho N).comp (G.map ((locFtr M).map (dQ.Q.map f))) (α.app (dQ.Q.obj Y)) =
        (Ho N).comp (α.app (dQ.Q.obj X)) ((locFtr N).map (F.map (dQ.Q.map f))) at hα
      erw [hα, ← (Ho N).assoc]
      rfl
    let β : NatTrans G (totalLeftDerived dQ) :=
      { app := βapp
        naturality := fun z => hoNatTrans_naturality βapp hβnat z }
    refine ⟨β, natTrans_ext (fun X => ?_)⟩
    change (Ho N).comp
      ((Ho N).comp (G.map (hoInv M (dQ.q.app X) (dQ.q_weq X))) (α.app (dQ.Q.obj X)))
      ((locFtr N).map (F.map (dQ.q.app X))) = α.app X
    have hα := α.naturality (dQ.q.app X)
    change (Ho N).comp (G.map ((locFtr M).map (dQ.q.app X))) (α.app X) =
      (Ho N).comp (α.app (dQ.Q.obj X)) ((locFtr N).map (F.map (dQ.q.app X))) at hα
    erw [(Ho N).assoc, ← hα, ← (Ho N).assoc, ← G.map_comp, hoInv_left, G.map_id, (Ho N).id_comp]
  · intro β₁ β₂ h₁ h₂
    apply natTrans_ext
    intro X
    have hQ : β₁.app (dQ.Q.obj X) = β₂.app (dQ.Q.obj X) := by
      have h1X := congrArg (fun γ => γ.app (dQ.Q.obj X)) h₁
      have h2X := congrArg (fun γ => γ.app (dQ.Q.obj X)) h₂
      have heq : (Ho N).comp (β₁.app (dQ.Q.obj X)) ((totalLeftDerivedEps dQ).app (dQ.Q.obj X)) =
          (Ho N).comp (β₂.app (dQ.Q.obj X)) ((totalLeftDerivedEps dQ).app (dQ.Q.obj X)) :=
        h1X.trans h2X.symm
      have hIso : IsIso (Ho N) ((totalLeftDerivedEps dQ).app (dQ.Q.obj X)) :=
        locFtr_isIso_of_W _ (dQ.F_homotopical_on_Sub _ (dQ.Q_mem _) (dQ.Q_mem _) (dQ.q_weq _))
      exact isIso_cancel_right hIso heq
    have hnat1 := β₁.naturality ((locFtr M).map (dQ.q.app X))
    have hnat2 := β₂.naturality ((locFtr M).map (dQ.q.app X))
    have hGq : IsIso (Ho N) (G.map ((locFtr M).map (dQ.q.app X))) :=
      ftr_preserves_isIso G (locFtr_isIso_of_W _ (dQ.q_weq X))
    apply isIso_cancel_left hGq
    erw [hnat1, hnat2, hQ]; rfl

private theorem totalLeftDerived_unique_iso {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {F : Ftr M.toCat N.toCat}
    {LF LF' : Ftr (Ho M) (Ho N)}
    {ε : NatTrans (compFtr (locFtr M) LF) (compFtr F (locFtr N))}
    {ε' : NatTrans (compFtr (locFtr M) LF') (compFtr F (locFtr N))}
    (h1 : IsTotalLeftDerived F LF ε) (h2 : IsTotalLeftDerived F LF' ε') :
    ∃ (α : NatTrans LF LF'),
      IsNatIso α ∧ vcomp (whiskerLeft (locFtr M) α) ε' = ε ∧
      ∀ (α' : NatTrans LF LF'), vcomp (whiskerLeft (locFtr M) α') ε' = ε → α' = α := by
  rcases (h2 LF ε).1 with ⟨α, hα⟩
  rcases (h1 LF' ε').1 with ⟨β, hβ⟩
  have hαβ : vcomp α β = idNat LF := by
    refine (h1 LF ε).2 (vcomp α β) (idNat LF) ?_ ?_
    · apply natTrans_ext; intro X
      change (Ho N).comp ((Ho N).comp (α.app X) (β.app X)) (ε.app X) = ε.app X
      erw [(Ho N).assoc]
      have hbX := congrArg (fun γ => γ.app X) hβ
      change (Ho N).comp (β.app X) (ε.app X) = ε'.app X at hbX
      rw [hbX]
      exact congrArg (fun γ => γ.app X) hα
    · apply natTrans_ext; intro X; exact (Ho N).id_comp _
  have hβα : vcomp β α = idNat LF' := by
    refine (h2 LF' ε').2 (vcomp β α) (idNat LF') ?_ ?_
    · apply natTrans_ext; intro X
      change (Ho N).comp ((Ho N).comp (β.app X) (α.app X)) (ε'.app X) = ε'.app X
      erw [(Ho N).assoc]
      have haX := congrArg (fun γ => γ.app X) hα
      change (Ho N).comp (α.app X) (ε'.app X) = ε.app X at haX
      rw [haX]
      exact congrArg (fun γ => γ.app X) hβ
    · apply natTrans_ext; intro X; exact (Ho N).id_comp _
  refine ⟨α, fun X => ⟨β.app X, congrArg (fun γ => γ.app X) hαβ, congrArg (fun γ => γ.app X) hβα⟩,
    hα, fun α' hα' => (h2 LF ε).2 α' α hα' hα⟩

private theorem rightDef_R_weq {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat} (dR : RightDeformation M N G)
    {X Y : M.Obj} (f : M.Hom X Y) (hf : M.W f) : M.W (dR.R.map f) := by
  have hnat := dR.r.naturality f
  have hlhs : M.W (M.comp f (dR.r.app Y)) := M.W_comp hf (dR.r_weq Y)
  change M.comp f (dR.r.app Y) = M.comp (dR.r.app X) (dR.R.map f) at hnat
  rw [hnat] at hlhs
  exact M.W_left_cancel (dR.r_weq X) hlhs

private theorem rightDef_GR_weq {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat} (dR : RightDeformation M N G)
    {X Y : M.Obj} (f : M.Hom X Y) (hf : M.W f) : N.W (G.map (dR.R.map f)) :=
  dR.G_homotopical_on_Sub (dR.R.map f) (dR.R_mem X) (dR.R_mem Y) (rightDef_R_weq dR f hf)

private def totalRightDerived {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat} (dR : RightDeformation M N G) : Ftr (Ho M) (Ho N) :=
  hoLiftFtr (compFtr dR.R G) (fun f hf => rightDef_GR_weq dR f hf)

private def totalRightDerivedEta {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat} (dR : RightDeformation M N G) :
    NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) (totalRightDerived dR)) where
  app X := (locFtr N).map (G.map (dR.r.app X))
  naturality f := by
    change (Ho N).comp ((locFtr N).map (G.map f)) ((locFtr N).map (G.map (dR.r.app _))) =
      (Ho N).comp ((locFtr N).map (G.map (dR.r.app _))) ((locFtr N).map (G.map (dR.R.map f)))
    erw [← (locFtr N).map_comp, ← (locFtr N).map_comp, ← G.map_comp, ← G.map_comp]
    have hnat : M.comp f (dR.r.app _) = M.comp (dR.r.app _) (dR.R.map f) := dR.r.naturality f
    rw [hnat]; rfl

private theorem totalRightDerived_universal {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat} (dR : RightDeformation M N G) :
    IsTotalRightDerived G (totalRightDerived dR) (totalRightDerivedEta dR) := by
  intro H α
  constructor
  · let βapp : ∀ X : M.Obj, (Ho N).Hom ((totalRightDerived dR).obj X) (H.obj X) :=
      fun X => (Ho N).comp (α.app (dR.R.obj X)) (H.map (hoInv M (dR.r.app X) (dR.r_weq X)))
    have hβnat : ∀ {X Y : M.Obj} (f : M.Hom X Y),
        (Ho N).comp ((totalRightDerived dR).map ((locFtr M).map f)) (βapp Y) =
          (Ho N).comp (βapp X) (H.map ((locFtr M).map f)) := by
      intro X Y f
      dsimp only [βapp]
      have hcomm : (Ho M).comp ((locFtr M).map (dR.R.map f)) (hoInv M (dR.r.app Y) (dR.r_weq Y)) =
          (Ho M).comp (hoInv M (dR.r.app X) (dR.r_weq X)) ((locFtr M).map f) := by
        apply isIso_cancel_right (locFtr_isIso_of_W (dR.r.app Y) (dR.r_weq Y))
        erw [(Ho M).assoc, hoInv_left, (Ho M).comp_id]
        apply isIso_cancel_left (locFtr_isIso_of_W (dR.r.app X) (dR.r_weq X))
        erw [← (Ho M).assoc, ← (Ho M).assoc, hoInv_right, (Ho M).id_comp]
        erw [← (locFtr M).map_comp, ← (locFtr M).map_comp]
        exact congrArg (locFtr M).map (dR.r.naturality f).symm
      have hα := α.naturality (dR.R.map f)
      change (Ho N).comp ((locFtr N).map (G.map (dR.R.map f))) (α.app (dR.R.obj Y)) =
        (Ho N).comp (α.app (dR.R.obj X)) (H.map ((locFtr M).map (dR.R.map f))) at hα
      change (Ho N).comp ((locFtr N).map (G.map (dR.R.map f)))
        ((Ho N).comp (α.app (dR.R.obj Y)) (H.map (hoInv M (dR.r.app Y) (dR.r_weq Y)))) = _
      erw [← (Ho N).assoc, hα, (Ho N).assoc, ← H.map_comp, hcomm, H.map_comp, ← (Ho N).assoc]; rfl
    let β : NatTrans (totalRightDerived dR) H :=
      { app := βapp
        naturality := fun z => hoNatTrans_naturality βapp hβnat z }
    refine ⟨β, natTrans_ext (fun X => ?_)⟩
    change (Ho N).comp ((locFtr N).map (G.map (dR.r.app X)))
      ((Ho N).comp (α.app (dR.R.obj X)) (H.map (hoInv M (dR.r.app X) (dR.r_weq X)))) = α.app X
    have hα := α.naturality (dR.r.app X)
    change (Ho N).comp ((locFtr N).map (G.map (dR.r.app X))) (α.app (dR.R.obj X)) =
      (Ho N).comp (α.app X) (H.map ((locFtr M).map (dR.r.app X))) at hα
    erw [← (Ho N).assoc, hα, (Ho N).assoc, ← H.map_comp, hoInv_right, H.map_id, (Ho N).comp_id]
  · intro β₁ β₂ h₁ h₂
    apply natTrans_ext
    intro X
    have hR : β₁.app (dR.R.obj X) = β₂.app (dR.R.obj X) := by
      have h1X := congrArg (fun γ => γ.app (dR.R.obj X)) h₁
      have h2X := congrArg (fun γ => γ.app (dR.R.obj X)) h₂
      have heq : (Ho N).comp ((totalRightDerivedEta dR).app (dR.R.obj X)) (β₁.app (dR.R.obj X)) =
          (Ho N).comp ((totalRightDerivedEta dR).app (dR.R.obj X)) (β₂.app (dR.R.obj X)) :=
        h1X.trans h2X.symm
      have hIso : IsIso (Ho N) ((totalRightDerivedEta dR).app (dR.R.obj X)) :=
        locFtr_isIso_of_W _ (dR.G_homotopical_on_Sub _ (dR.R_mem _) (dR.R_mem _) (dR.r_weq _))
      exact isIso_cancel_left hIso heq
    have hnat1 := β₁.naturality ((locFtr M).map (dR.r.app X))
    have hnat2 := β₂.naturality ((locFtr M).map (dR.r.app X))
    have hHr : IsIso (Ho N) (H.map ((locFtr M).map (dR.r.app X))) :=
      ftr_preserves_isIso H (locFtr_isIso_of_W _ (dR.r_weq X))
    apply isIso_cancel_right hHr
    erw [← hnat1, ← hnat2, hR]; rfl

private theorem totalRightDerived_unique_iso {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    {G : Ftr M.toCat N.toCat}
    {RG RG' : Ftr (Ho M) (Ho N)}
    {η : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG)}
    {η' : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG')}
    (h1 : IsTotalRightDerived G RG η) (h2 : IsTotalRightDerived G RG' η') :
    ∃ (β : NatTrans RG RG'),
      IsNatIso β ∧ vcomp η (whiskerLeft (locFtr M) β) = η' ∧
      ∀ (β' : NatTrans RG RG'), vcomp η (whiskerLeft (locFtr M) β') = η' → β' = β := by
  rcases (h1 RG' η').1 with ⟨β, hβ⟩
  rcases (h2 RG η).1 with ⟨α, hα⟩
  have hβα : vcomp β α = idNat RG := by
    refine (h1 RG η).2 (vcomp β α) (idNat RG) ?_ ?_
    · apply natTrans_ext; intro X
      change (Ho N).comp (η.app X) ((Ho N).comp (β.app X) (α.app X)) = η.app X
      erw [← (Ho N).assoc]
      have hbX := congrArg (fun γ => γ.app X) hβ
      change (Ho N).comp (η.app X) (β.app X) = η'.app X at hbX
      rw [hbX]
      exact congrArg (fun γ => γ.app X) hα
    · apply natTrans_ext; intro X; exact (Ho N).comp_id _
  have hαβ : vcomp α β = idNat RG' := by
    refine (h2 RG' η').2 (vcomp α β) (idNat RG') ?_ ?_
    · apply natTrans_ext; intro X
      change (Ho N).comp (η'.app X) ((Ho N).comp (α.app X) (β.app X)) = η'.app X
      erw [← (Ho N).assoc]
      have haX := congrArg (fun γ => γ.app X) hα
      change (Ho N).comp (η'.app X) (α.app X) = η.app X at haX
      rw [haX]
      exact congrArg (fun γ => γ.app X) hβ
    · apply natTrans_ext; intro X; exact (Ho N).comp_id _
  refine ⟨β, fun X => ⟨α.app X, congrArg (fun γ => γ.app X) hβα, congrArg (fun γ => γ.app X) hαβ⟩,
    hβ, fun β' hβ' => (h1 RG' η').2 β' β hβ' hβ⟩

/-! ## Section 3: Part 2a, 2b, and 3 — Choice-Independence of the Descent Map -/

private def postCompDiag (I : Cat.{0}) {A B : Cat.{u}} (F : Ftr A B) :
    Ftr (DiagCat I A) (DiagCat I B) where
  obj X := compFtr X F
  map α :=
    { app := fun i => F.map (α.app i)
      naturality := fun u => by
        change B.comp (F.map (_)) (F.map (α.app _)) = B.comp (F.map (α.app _)) (F.map (_))
        rw [← F.map_comp, ← F.map_comp, α.naturality] }
  map_id X := natTrans_ext (fun i => F.map_id (X.obj i))
  map_comp α β := natTrans_ext (fun i => F.map_comp (α.app i) (β.app i))

private def liftRightDef (I : Cat.{0}) {M : HomotopicalCat.{u}}
    (hPB : HasPullbacks M.toCat)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb) :
    RightDeformation
      (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M))
      (HomotopicalDiagCat I M)
      (postCompDiag I hPB.pb) where
  R := postCompDiag I dR.R
  r :=
    { app := fun C =>
        { app := fun i => dR.r.app (C.obj i)
          naturality := fun u => dR.r.naturality (C.map u) }
      naturality := fun α => natTrans_ext (fun i => dR.r.naturality (α.app i)) }
  r_weq C i := dR.r_weq (C.obj i)
  Sub C := ∀ i : I.Obj, dR.Sub (C.obj i)
  R_mem C i := dR.R_mem (C.obj i)
  G_homotopical_on_Sub α hX hY hα i :=
    dR.G_homotopical_on_Sub (α.app i) (hX i) (hY i) (hα i)

private theorem part2a_indep_R {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    ∃ (α : (Ho M).Hom
        (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₁ X Ybar f)))
        (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₂ X Ybar f)))),
      IsIso (Ho M) α ∧
      (Ho M).comp α (descentMap hColim hPB dQ dR₂ X Ybar f) =
        descentMap hColim hPB dQ dR₁ X Ybar f ∧
      (SatisfiesDescentP1At hColim hPB dQ dR₁ X Ybar f ↔
        SatisfiesDescentP1At hColim hPB dQ dR₂ X Ybar f) := by
  let D1 := liftRightDef I hPB dR₁
  let D2 := liftRightDef I hPB dR₂
  let RG1 := totalRightDerived D1
  let RG2 := totalRightDerived D2
  let η1 := totalRightDerivedEta D1
  let η2 := totalRightDerivedEta D2
  have hu1 := totalRightDerived_universal D1
  have hu2 := totalRightDerived_universal D2
  rcases totalRightDerived_unique_iso hu1 hu2 with ⟨β, hβ_iso, hβη, _⟩
  let Ev : Ftr (DiagCat I (DiagCat CospanShape M.toCat)) (DiagCat I M.toCat) :=
    postCompDiag I (evalRight M.toCat)
  have hEv_weq : ∀ {C₁ C₂ : Ftr I (DiagCat CospanShape M.toCat)}
      (γ : NatTrans C₁ C₂),
      (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M)).W γ →
      (HomotopicalDiagCat I M).W (Ev.map γ) :=
    fun γ hγ i => hγ i .right
  let HoEv : Ftr (Ho (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M)))
      (Ho (HomotopicalDiagCat I M)) :=
    hoLiftFtr Ev hEv_weq
  let sndNat : NatTrans
      (compFtr (postCompDiag I hPB.pb) (locFtr (HomotopicalDiagCat I M)))
      (compFtr (locFtr (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M))) HoEv) :=
    { app := fun C =>
        (locFtr (HomotopicalDiagCat I M)).map
          { app := fun i => hPB.snd (C.obj i)
            naturality := fun u => hPB.pb_map_snd (C.map u) }
      naturality := fun γ => by
        change (Ho (HomotopicalDiagCat I M)).comp
          ((locFtr (HomotopicalDiagCat I M)).map ((postCompDiag I hPB.pb).map γ))
          ((locFtr (HomotopicalDiagCat I M)).map _) =
          (Ho (HomotopicalDiagCat I M)).comp
          ((locFtr (HomotopicalDiagCat I M)).map _)
          ((locFtr (HomotopicalDiagCat I M)).map (Ev.map γ))
        erw [← (locFtr (HomotopicalDiagCat I M)).map_comp,
          ← (locFtr (HomotopicalDiagCat I M)).map_comp]
        congr 1
        apply natTrans_ext; intro i
        exact hPB.pb_map_snd (γ.app i) }
  rcases (hu1 HoEv sndNat).1 with ⟨p1, hp1⟩
  rcases (hu2 HoEv sndNat).1 with ⟨p2, hp2⟩
  have hp_compat : vcomp β p2 = p1 := by
    refine (hu1 HoEv sndNat).2 (vcomp β p2) p1 ?_ hp1
    apply natTrans_ext; intro C
    change (Ho (HomotopicalDiagCat I M)).comp (η1.app C)
      ((Ho (HomotopicalDiagCat I M)).comp (β.app C) (p2.app C)) = sndNat.app C
    erw [← (Ho (HomotopicalDiagCat I M)).assoc]
    have hηC := congrArg (fun γ => γ.app C) hβη
    change (Ho (HomotopicalDiagCat I M)).comp (η1.app C) (β.app C) = η2.app C at hηC
    rw [hηC]
    exact congrArg (fun γ => γ.app C) hp2
  -- Compute p_k.app C explicitly for C = descentCospanDiagram
  let C := descentCospanDiagram hColim dQ X Ybar f
  have hp_eq : ∀ (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (pk : NatTrans (totalRightDerived (liftRightDef I hPB dR)) HoEv),
      vcomp (totalRightDerivedEta (liftRightDef I hPB dR))
        (whiskerLeft (locFtr (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M))) pk) = sndNat →
      let π := descentProj hColim hPB dQ dR X Ybar f
      let ρ := descentRightWeq hColim hPB dQ dR X Ybar f
      let hρ : (HomotopicalDiagCat I M).W ρ := fun i => dR.r_weq (C.obj i) .right
      pk.app C = (Ho (HomotopicalDiagCat I M)).comp
        ((locFtr (HomotopicalDiagCat I M)).map π)
        (hoInv (HomotopicalDiagCat I M) ρ hρ) := by
    intro dR pk hpk π ρ hρ
    let D := liftRightDef I hPB dR
    have hD_nat := pk.naturality ((locFtr _).map (D.r.app C))
    have hpkR := congrArg (fun γ => γ.app (D.R.obj C)) hpk
    change (Ho (HomotopicalDiagCat I M)).comp
      ((totalRightDerivedEta D).app (D.R.obj C)) (pk.app (D.R.obj C)) =
      sndNat.app (D.R.obj C) at hpkR
    -- Wait: use naturality of pk on D.r.app C and left-cancellation of HoEv(D.r.app C) = ρ!
    -- Even better: directly verify the RHS satisfies the universal equation on D.R.obj C,
    -- or just use hpk at D.R.obj C + leftDef/rightDef uniqueness?
    -- Actually, check directly: pk.app C = sndNat(D.R.obj C) ∘ HoEv(r_C)^{-1}!
    have hIsoEv : IsIso (Ho (HomotopicalDiagCat I M)) (HoEv.map ((locFtr _).map (D.r.app C))) :=
      ftr_preserves_isIso HoEv (locFtr_isIso_of_W _ (D.r_weq C))
    apply isIso_cancel_right hIsoEv
    change (Ho (HomotopicalDiagCat I M)).comp (pk.app C) (HoEv.map ((locFtr _).map (D.r.app C))) =
      (Ho (HomotopicalDiagCat I M)).comp
        ((Ho (HomotopicalDiagCat I M)).comp
          ((locFtr (HomotopicalDiagCat I M)).map π)
          (hoInv (HomotopicalDiagCat I M) ρ hρ))
        (HoEv.map ((locFtr _).map (D.r.app C)))
    have hEv_r : HoEv.map ((locFtr _).map (D.r.app C)) =
        (locFtr (HomotopicalDiagCat I M)).map ρ := rfl
    erw [hEv_r, (Ho (HomotopicalDiagCat I M)).assoc, hoInv_left, (Ho (HomotopicalDiagCat I M)).comp_id]
    erw [← hEv_r, ← hD_nat]
    -- Now LHS = (totalRightDerived D).map (D.r.app C) ∘ pk.app (D.R.obj C)
    -- And by rightDef_GrR_eq_Gr (same 5-line trick or direct!), wait: we know
    -- (totalRightDerived D).map (D.r.app C) = (totalRightDerivedEta D).app (D.R.obj C)!!
    have hGrR : (totalRightDerived D).map ((locFtr _).map (D.r.app C)) =
        (totalRightDerivedEta D).app (D.R.obj C) := by
      -- Naturality of D.r on D.r.app C:
      let M0 := HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M)
      let N0 := HomotopicalDiagCat I M
      let G0 := postCompDiag I hPB.pb
      have h1 : M0.comp (D.r.app C) (D.r.app (D.R.obj C)) =
          M0.comp (D.r.app C) (D.R.map (D.r.app C)) := D.r.naturality (D.r.app C)
      have h2 : M0.comp (D.R.map (D.r.app C)) (D.R.map (D.r.app (D.R.obj C))) =
          M0.comp (D.R.map (D.r.app C)) (D.R.map (D.R.map (D.r.app C))) := by
        erw [← D.R.map_comp, ← D.R.map_comp, h1]
      have h2G : (Ho N0).comp
          ((locFtr N0).map (G0.map (D.R.map (D.r.app C))))
          ((locFtr N0).map (G0.map (D.R.map (D.r.app (D.R.obj C))))) =
        (Ho N0).comp
          ((locFtr N0).map (G0.map (D.R.map (D.r.app C))))
          ((locFtr N0).map (G0.map (D.R.map (D.R.map (D.r.app C))))) := by
        erw [← (locFtr N0).map_comp, ← (locFtr N0).map_comp, ← G0.map_comp, ← G0.map_comp, h2]; rfl
      have hIso1 : IsIso (Ho N0) ((locFtr N0).map (G0.map (D.R.map (D.r.app C)))) :=
        locFtr_isIso_of_W _ (rightDef_GR_weq D (D.r.app C) (D.r_weq C))
      have h3 : (locFtr N0).map (G0.map (D.R.map (D.r.app (D.R.obj C)))) =
          (locFtr N0).map (G0.map (D.R.map (D.R.map (D.r.app C)))) :=
        isIso_cancel_left hIso1 h2G
      have hnat1 : M0.comp (D.R.map (D.r.app C)) (D.r.app (D.R.obj (D.R.obj C))) =
          M0.comp (D.r.app (D.R.obj C)) (D.R.map (D.R.map (D.r.app C))) :=
        D.r.naturality (D.R.map (D.r.app C))
      have hnat2 : M0.comp (D.r.app (D.R.obj C)) (D.r.app (D.R.obj (D.R.obj C))) =
          M0.comp (D.r.app (D.R.obj C)) (D.R.map (D.r.app (D.R.obj C))) :=
        D.r.naturality (D.r.app (D.R.obj C))
      have h4 : (Ho N0).comp
          ((locFtr N0).map (G0.map (D.R.map (D.r.app C))))
          ((locFtr N0).map (G0.map (D.r.app (D.R.obj (D.R.obj C))))) =
        (Ho N0).comp
          ((locFtr N0).map (G0.map (D.r.app (D.R.obj C))))
          ((locFtr N0).map (G0.map (D.r.app (D.R.obj (D.R.obj C))))) := by
        erw [← (locFtr N0).map_comp, ← (locFtr N0).map_comp, ← G0.map_comp, ← G0.map_comp]
        erw [hnat1, hnat2, G0.map_comp, G0.map_comp, (locFtr N0).map_comp, (locFtr N0).map_comp, h3]; rfl
      have hIso2 : IsIso (Ho N0) ((locFtr N0).map (G0.map (D.r.app (D.R.obj (D.R.obj C))))) :=
        locFtr_isIso_of_W _ (D.G_homotopical_on_Sub _ (D.R_mem _) (D.R_mem _) (D.r_weq _))
      exact isIso_cancel_right hIso2 h4
    erw [hGrR, hpkR]
    rfl
  have hp1C := hp_eq dR₁ p1 hp1
  have hp2C := hp_eq dR₂ p2 hp2
  let LQ := totalLeftDerived dQ
  let α := LQ.map (β.app C)
  have hα_iso : IsIso (Ho M) α := ftr_preserves_isIso LQ (hβ_iso C)
  have hdesc_eq : ∀ (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (pk : NatTrans (totalRightDerived (liftRightDef I hPB dR)) HoEv),
      vcomp (totalRightDerivedEta (liftRightDef I hPB dR))
        (whiskerLeft (locFtr (HomotopicalDiagCat I (HomotopicalDiagCat CospanShape M))) pk) = sndNat →
      descentMap hColim hPB dQ dR X Ybar f =
        (Ho M).comp (LQ.map (pk.app C))
          ((locFtr M).map (M.comp (hColim.colim.map (dQ.q.app (constDiag I Ybar))) (colimFold hColim Ybar))) := by
    intro dR pk hpk
    erw [hp_eq dR pk hpk, LQ.map_comp]
    rfl
  have htri : (Ho M).comp α (descentMap hColim hPB dQ dR₂ X Ybar f) =
      descentMap hColim hPB dQ dR₁ X Ybar f := by
    rw [hdesc_eq dR₂ p2 hp2, hdesc_eq dR₁ p1 hp1]
    erw [← (Ho M).assoc, ← LQ.map_comp]
    have hcompC : (Ho (HomotopicalDiagCat I M)).comp (β.app C) (p2.app C) = p1.app C :=
      congrArg (fun γ => γ.app C) hp_compat
    rw [hcompC]; rfl
  refine ⟨α, hα_iso, htri, ?_⟩
  change IsIso (Ho M) (descentMap hColim hPB dQ dR₁ X Ybar f) ↔
    IsIso (Ho M) (descentMap hColim hPB dQ dR₂ X Ybar f)
  rw [← htri]
  exact isIso_left_cancel_iff hα_iso _

private theorem part2b_indep_Qout {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ_in dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ_in.Q.obj X))) :
    ∃ (β : (Ho M).Hom
        (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))
        (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))),
      IsIso (Ho M) β ∧
      (Ho M).comp β (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f) =
        descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f ∧
      (IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f) ↔
        IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f)) := by
  let L1 := totalLeftDerived dQ₁
  let L2 := totalLeftDerived dQ₂
  let ε1 := totalLeftDerivedEps dQ₁
  let ε2 := totalLeftDerivedEps dQ₂
  rcases totalLeftDerived_unique_iso (totalLeftDerived_universal dQ₁)
    (totalLeftDerived_universal dQ₂) with ⟨βNat, hβ_iso, hβε, _⟩
  let Y := descentPullbackDiagram hColim hPB dQ_in dR X Ybar f
  let π := descentProj hColim hPB dQ_in dR X Ybar f
  let ρ := descentRightWeq hColim hPB dQ_in dR X Ybar f
  let hρ : (HomotopicalDiagCat I M).W ρ := fun i =>
    dR.r_weq ((descentCospanDiagram hColim dQ_in X Ybar f).obj i) .right
  let p : (Ho (HomotopicalDiagCat I M)).Hom Y (constDiag I Ybar) :=
    (Ho (HomotopicalDiagCat I M)).comp
      ((locFtr (HomotopicalDiagCat I M)).map π)
      (hoInv (HomotopicalDiagCat I M) ρ hρ)
  have hsplit_eq : ∀ (dQ_out : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim),
      descentMapSplit hColim hPB dQ_in dQ_out dR X Ybar f =
        (Ho M).comp
          ((Ho M).comp ((totalLeftDerived dQ_out).map p)
            ((totalLeftDerivedEps dQ_out).app (constDiag I Ybar)))
          ((locFtr M).map (colimFold hColim Ybar)) := by
    intro dQ_out
    dsimp only [descentMapSplit, p]
    erw [(totalLeftDerived dQ_out).map_comp, (locFtr M).map_comp, (Ho M).assoc]
  have htri : (Ho M).comp (βNat.app Y) (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f) =
      descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f := by
    rw [hsplit_eq dQ₂, hsplit_eq dQ₁]
    have hεY : (Ho M).comp (βNat.app (constDiag I Ybar)) (ε2.app (constDiag I Ybar)) =
        ε1.app (constDiag I Ybar) := congrArg (fun γ => γ.app (constDiag I Ybar)) hβε
    erw [← (Ho M).assoc, ← (Ho M).assoc, ← βNat.naturality p, (Ho M).assoc (L1.map p), hεY]; rfl
  refine ⟨βNat.app Y, hβ_iso Y, htri, ?_⟩
  rw [← htri]
  exact isIso_left_cancel_iff (hβ_iso Y) _

private theorem part3_joint_indep {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (u : NatTrans (dQ₁.Q.obj X) (dQ₂.Q.obj X))
    (hu : (HomotopicalDiagCat I M).W u) :
    IsIso (Ho M) ((locFtr M).map (hColim.colim.map u)) ∧
    (M.W (hColim.colim.map u) →
      ∀ (f₁ : M.Hom Ybar (hColim.colim.obj (dQ₁.Q.obj X))),
        let f₂ : M.Hom Ybar (hColim.colim.obj (dQ₂.Q.obj X)) := M.comp f₁ (hColim.colim.map u)
        ∃ (Θ : (Ho M).Hom
            (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)))
            (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ₂ dR₂ X Ybar f₂)))),
          IsIso (Ho M) Θ ∧
          (Ho M).comp Θ (descentMap hColim hPB dQ₂ dR₂ X Ybar f₂) =
            descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ ∧
          (SatisfiesDescentP1At hColim hPB dQ₁ dR₁ X Ybar f₁ ↔
            SatisfiesDescentP1At hColim hPB dQ₂ dR₂ X Ybar f₂)) := by
  constructor
  · -- Show (locFtr M).map (colim.map u) is an isomorphism in Ho M
    let L1 := totalLeftDerived dQ₁
    let ε1 := totalLeftDerivedEps dQ₁
    let ε2 := totalLeftDerivedEps dQ₂
    rcases totalLeftDerived_unique_iso (totalLeftDerived_universal dQ₁)
      (totalLeftDerived_universal dQ₂) with ⟨βNat, hβ_iso, hβε, _⟩
    have hnat := ε1.naturality u
    change (Ho M).comp (L1.map ((locFtr (HomotopicalDiagCat I M)).map u)) (ε1.app (dQ₂.Q.obj X)) =
      (Ho M).comp (ε1.app (dQ₁.Q.obj X)) ((locFtr M).map (hColim.colim.map u)) at hnat
    have hIso_ε1_1 : IsIso (Ho M) (ε1.app (dQ₁.Q.obj X)) :=
      locFtr_isIso_of_W _ (dQ₁.F_homotopical_on_Sub _ (dQ₁.Q_mem _) (dQ₁.Q_mem _) (dQ₁.q_weq _))
    have hIso_ε2_2 : IsIso (Ho M) (ε2.app (dQ₂.Q.obj X)) :=
      locFtr_isIso_of_W _ (dQ₂.F_homotopical_on_Sub _ (dQ₂.Q_mem _) (dQ₂.Q_mem _) (dQ₂.q_weq _))
    have hε1_2 : ε1.app (dQ₂.Q.obj X) =
        (Ho M).comp (βNat.app (dQ₂.Q.obj X)) (ε2.app (dQ₂.Q.obj X)) :=
      (congrArg (fun γ => γ.app (dQ₂.Q.obj X)) hβε).symm
    have hIso_ε1_2 : IsIso (Ho M) (ε1.app (dQ₂.Q.obj X)) := by
      rw [hε1_2]
      exact isIso_comp (hβ_iso (dQ₂.Q.obj X)) hIso_ε2_2
    have hIso_L1u : IsIso (Ho M) (L1.map ((locFtr (HomotopicalDiagCat I M)).map u)) :=
      ftr_preserves_isIso L1 (locFtr_isIso_of_W (M := HomotopicalDiagCat I M) u hu)
    have hIso_lhs : IsIso (Ho M)
        ((Ho M).comp (ε1.app (dQ₁.Q.obj X)) ((locFtr M).map (hColim.colim.map u))) := by
      rw [← hnat]
      exact isIso_comp hIso_L1u hIso_ε1_2
    exact (isIso_left_cancel_iff hIso_ε1_1 _).1 hIso_lhs
  · intro hcu f₁
    let f₂ : M.Hom Ybar (hColim.colim.obj (dQ₂.Q.obj X)) := M.comp f₁ (hColim.colim.map u)
    -- Step 1: Compare C1 -> C2 via uCospan, getting a levelwise weak equivalence uPB : Y_{Q1,R1} -> Y_{Q2,R1}
    let C1 := descentCospanDiagram hColim dQ₁ X Ybar f₁
    let C2 := descentCospanDiagram hColim dQ₂ X Ybar f₂
    let uCospan : NatTrans C1 C2 :=
      { app := fun i => mkCospanHom (u.app i) (hColim.colim.map u) (M.id Ybar)
          (hColim.colim_map_ι u i)
          (by rw [M.id_comp])
        naturality := fun {i j} v => by
          apply natTrans_ext; intro x; cases x
          · exact u.naturality v
          · change M.comp (M.id _) (hColim.colim.map u) = M.comp (hColim.colim.map u) (M.id _)
            rw [M.id_comp, M.comp_id]
          · change M.comp (M.id Ybar) (M.id Ybar) = M.comp (M.id Ybar) (M.id Ybar)
            rfl }
    have huCospan_weq : ∀ i : I.Obj, (HomotopicalDiagCat CospanShape M).W (uCospan.app i) := by
      intro i x; cases x
      · exact hu i
      · exact hcu
      · exact M.W_id Ybar
    let uPB : NatTrans
        (descentPullbackDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)
        (descentPullbackDiagram hColim hPB dQ₂ dR₁ X Ybar f₂) :=
      (postCompDiag I (compFtr dR₁.R hPB.pb)).map uCospan
    have huPB_weq : (HomotopicalDiagCat I M).W uPB :=
      fun i => rightDef_GR_weq dR₁ (uCospan.app i) (huCospan_weq i)
    let uLeg : NatTrans
        (descentRightLegDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)
        (descentRightLegDiagram hColim hPB dQ₂ dR₁ X Ybar f₂) :=
      (postCompDiag I (compFtr dR₁.R (evalRight M.toCat))).map uCospan
    have hπ_comm : vcomp uPB (descentProj hColim hPB dQ₂ dR₁ X Ybar f₂) =
        vcomp (descentProj hColim hPB dQ₁ dR₁ X Ybar f₁) uLeg := by
      apply natTrans_ext; intro i
      exact hPB.pb_map_snd (dR₁.R.map (uCospan.app i))
    have hρ_comm : vcomp (descentRightWeq hColim hPB dQ₁ dR₁ X Ybar f₁) uLeg =
        descentRightWeq hColim hPB dQ₂ dR₁ X Ybar f₂ := by
      apply natTrans_ext; intro i
      have hnat := congrArg (fun (α : NatTrans _ _) => α.app CospanObj.right)
        (dR₁.r.naturality (uCospan.app i))
      change M.comp (M.id Ybar) _ = M.comp _ _ at hnat
      erw [M.id_comp] at hnat
      exact hnat.symm
    let θ1 : (Ho M).Hom
        (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)))
        (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ₂ dR₁ X Ybar f₂))) :=
      (locFtr M).map (hColim.colim.map (dQ₁.Q.map uPB))
    have hθ1_iso : IsIso (Ho M) θ1 :=
      locFtr_isIso_of_W _ (leftDef_FQ_weq dQ₁ uPB huPB_weq)
    have hθ1_tri : (Ho M).comp θ1 (descentMapSplit hColim hPB dQ₂ dQ₁ dR₁ X Ybar f₂) =
        descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ := by
      dsimp only [descentMap, descentMapSplit, θ1]
      erw [← (Ho M).assoc, ← (Ho M).assoc]
      congr 1
      let π1 := descentProj hColim hPB dQ₁ dR₁ X Ybar f₁
      let π2 := descentProj hColim hPB dQ₂ dR₁ X Ybar f₂
      let ρ1 := descentRightWeq hColim hPB dQ₁ dR₁ X Ybar f₁
      let ρ2 := descentRightWeq hColim hPB dQ₂ dR₁ X Ybar f₂
      have hρ1 : (HomotopicalDiagCat I M).W ρ1 := fun i => dR₁.r_weq (C1.obj i) .right
      have hρ2 : (HomotopicalDiagCat I M).W ρ2 := fun i => dR₁.r_weq (C2.obj i) .right
      have hQρ2 : M.W (hColim.colim.map (dQ₁.Q.map ρ2)) := leftDef_FQ_weq dQ₁ ρ2 hρ2
      apply isIso_cancel_right (locFtr_isIso_of_W _ hQρ2)
      erw [(Ho M).assoc, hoInv_left, (Ho M).comp_id]
      have hQπ : M.comp (hColim.colim.map (dQ₁.Q.map uPB)) (hColim.colim.map (dQ₁.Q.map π2)) =
          M.comp (hColim.colim.map (dQ₁.Q.map π1)) (hColim.colim.map (dQ₁.Q.map uLeg)) := by
        erw [← hColim.colim.map_comp, ← hColim.colim.map_comp, ← dQ₁.Q.map_comp, ← dQ₁.Q.map_comp]
        exact congrArg (fun γ => hColim.colim.map (dQ₁.Q.map γ)) hπ_comm
      have hQρ : M.comp (hColim.colim.map (dQ₁.Q.map ρ1)) (hColim.colim.map (dQ₁.Q.map uLeg)) =
          hColim.colim.map (dQ₁.Q.map ρ2) := by
        erw [← hColim.colim.map_comp, ← dQ₁.Q.map_comp]
        exact congrArg (fun γ => hColim.colim.map (dQ₁.Q.map γ)) hρ_comm
      erw [← (locFtr M).map_comp, hQπ, (locFtr M).map_comp]
      erw [← hQρ, (locFtr M).map_comp, ← (Ho M).assoc, (Ho M).assoc ((locFtr M).map (hColim.colim.map (dQ₁.Q.map π1)))]
      erw [hoInv_left, (Ho M).comp_id]; rfl
    -- Step 2: Change outer Q1 -> Q2 via Part 2b
    rcases part2b_indep_Qout hColim hPB dQ₂ dQ₁ dQ₂ dR₁ X Ybar f₂ with ⟨θ2, hθ2_iso, hθ2_tri, _⟩
    -- Step 3: Change R1 -> R2 via Part 2a
    rcases part2a_indep_R hColim hPB dQ₂ dR₁ dR₂ X Ybar f₂ with ⟨θ3, hθ3_iso, hθ3_tri, _⟩
    let Θ := (Ho M).comp θ1 ((Ho M).comp θ2 θ3)
    have hΘ_iso : IsIso (Ho M) Θ := isIso_comp hθ1_iso (isIso_comp hθ2_iso hθ3_iso)
    have hΘ_tri : (Ho M).comp Θ (descentMap hColim hPB dQ₂ dR₂ X Ybar f₂) =
        descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ := by
      dsimp only [Θ]
      erw [(Ho M).assoc, (Ho M).assoc, hθ3_tri]
      change (Ho M).comp θ1 ((Ho M).comp θ2 (descentMapSplit hColim hPB dQ₂ dQ₂ dR₁ X Ybar f₂)) = _
      rw [hθ2_tri, hθ1_tri]
    refine ⟨Θ, hΘ_iso, hΘ_tri, ?_⟩
    change IsIso (Ho M) (descentMap hColim hPB dQ₁ dR₁ X Ybar f₁) ↔
      IsIso (Ho M) (descentMap hColim hPB dQ₂ dR₂ X Ybar f₂)
    rw [← hΘ_tri]
    exact isIso_left_cancel_iff hΘ_iso _

/-! ## Section 4: Part 4 — Concrete Non-Vacuity Witness in SetHomotopicalCat -/

private inductive SetColimRel {I : Cat.{0}} (X : Ftr I SetHomotopicalCat.toCat) :
    (Σ i : I.Obj, X.obj i) → (Σ i : I.Obj, X.obj i) → Prop
  | step : ∀ {i j : I.Obj} (u : I.Hom i j) (x : X.obj i),
      SetColimRel X ⟨i, x⟩ ⟨j, (X.map u).down x⟩

private def SetColimObj {I : Cat.{0}} (X : Ftr I SetHomotopicalCat.toCat) : Type :=
  Quot (SetColimRel X)

private def setColimMap {I : Cat.{0}} {X Y : Ftr I SetHomotopicalCat.toCat}
    (α : NatTrans X Y) : SetColimObj X → SetColimObj Y :=
  Quot.lift
    (fun p => Quot.mk (SetColimRel Y) ⟨p.1, (α.app p.1).down p.2⟩)
    (fun _ _ h => by
      cases h with
      | step u x =>
        have hnat := congrArg (fun f => f.down x) (α.naturality u)
        dsimp only [SetHomotopicalCat] at hnat
        change Quot.mk (SetColimRel Y) ⟨_, (α.app _).down x⟩ =
          Quot.mk (SetColimRel Y) ⟨_, (α.app _).down ((X.map u).down x)⟩
        rw [hnat]
        exact Quot.sound (SetColimRel.step u ((α.app _).down x)))

private def setHasColimits (I : Cat.{0}) : HasColimits SetHomotopicalCat.toCat I where
  colim :=
    { obj := SetColimObj
      map := fun α => ⟨setColimMap α⟩
      map_id := fun X => by
        apply congrArg ULift.up
        funext q
        induction q using Quot.ind with
        | _ p => rfl
      map_comp := fun α β => by
        apply congrArg ULift.up
        funext q
        induction q using Quot.ind with
        | _ p => rfl }
  ι X i := ⟨fun x => Quot.mk (SetColimRel X) ⟨i, x⟩⟩
  ι_natural X _ _ u := by
    apply congrArg ULift.up
    funext x
    exact (Quot.sound (SetColimRel.step u x)).symm
  colim_map_ι α i := by
    apply congrArg ULift.up
    funext x
    rfl
  desc X Z c hc :=
    ⟨Quot.lift (fun p => (c p.1).down p.2) (fun _ _ h => by
      cases h with
      | step u x => exact (congrArg (fun f => f.down x) (hc u)).symm)⟩
  desc_ι X Z c hc i := by
    apply congrArg ULift.up
    funext x
    rfl
  desc_uniq X Z c hc h hh := by
    cases h with
    | up hf =>
      apply congrArg ULift.up
      funext q
      induction q using Quot.ind with
      | _ p => exact congrArg (fun g => g.down p.2) (hh p.1)

private def SetPBObj (C : Ftr CospanShape SetHomotopicalCat.toCat) : Type :=
  { p : C.obj .left × C.obj .right //
    (C.map CospanHom.toMidL).down p.1 = (C.map CospanHom.toMidR).down p.2 }

private def setHasPullbacks : HasPullbacks SetHomotopicalCat.toCat where
  pb :=
    { obj := SetPBObj
      map := fun {C₁ C₂} α =>
        ⟨fun p => ⟨((α.app .left).down p.1.1, (α.app .right).down p.1.2), by
          have hl := congrArg (fun f => f.down p.1.1) (α.naturality CospanHom.toMidL)
          have hr := congrArg (fun f => f.down p.1.2) (α.naturality CospanHom.toMidR)
          dsimp only [SetHomotopicalCat] at hl hr
          rw [← hl, ← hr, p.2]⟩⟩
      map_id := fun C => by
        apply congrArg ULift.up; funext p; rfl
      map_comp := fun α β => by
        apply congrArg ULift.up; funext p; rfl }
  fst C := ⟨fun p => p.1.1⟩
  snd C := ⟨fun p => p.1.2⟩
  pb_comm C := by
    apply congrArg ULift.up; funext p; exact p.2
  pb_map_fst α := rfl
  pb_map_snd α := rfl
  lift C Z a b hab :=
    ⟨fun z => ⟨(a.down z, b.down z), congrArg (fun f => f.down z) hab⟩⟩
  lift_fst C Z a b hab := rfl
  lift_snd C Z a b hab := rfl
  lift_uniq C Z a b hab h h1 h2 := by
    cases h with
    | up hf =>
      apply congrArg ULift.up
      funext z
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun g => g.down z) h1
      · exact congrArg (fun g => g.down z) h2

private def setIdLeftDef (I : Cat.{0}) :
    LeftDeformation (HomotopicalDiagCat I SetHomotopicalCat) SetHomotopicalCat
      (setHasColimits I).colim where
  Q := idFtr _
  q := idNat _
  q_weq X i := SetHomotopicalCat.W_id (X.obj i)
  Sub _ := True
  Q_mem _ := trivial
  F_homotopical_on_Sub {X Y} α _ _ hα := by
    let g : ∀ i : I.Obj, Y.obj i → X.obj i := fun i => Classical.choose (hα i)
    have hg1 : ∀ (i : I.Obj) (a : X.obj i), g i ((α.app i).down a) = a :=
      fun i => (Classical.choose_spec (hα i)).1
    have hg2 : ∀ (i : I.Obj) (b : Y.obj i), (α.app i).down (g i b) = b :=
      fun i => (Classical.choose_spec (hα i)).2
    let αInv : NatTrans Y X :=
      { app := fun i => ⟨g i⟩
        naturality := fun {i j} u => by
          apply congrArg ULift.up
          funext y
          have hnat := congrArg (fun f => f.down (g i y)) (α.naturality u)
          dsimp only [SetHomotopicalCat] at hnat
          rw [hg2 i y] at hnat
          have h1 := congrArg (g j) hnat
          rw [hg1 j] at h1
          exact h1.symm }
    refine ⟨setColimMap αInv, ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ p =>
        change Quot.mk (SetColimRel X) ⟨p.1, g p.1 ((α.app p.1).down p.2)⟩ =
          Quot.mk (SetColimRel X) p
        rw [hg1 p.1 p.2]
    · intro q
      induction q using Quot.ind with
      | _ p =>
        change Quot.mk (SetColimRel Y) ⟨p.1, (α.app p.1).down (g p.1 p.2)⟩ =
          Quot.mk (SetColimRel Y) p
        rw [hg2 p.1 p.2]

private def setIdRightDef :
    RightDeformation (HomotopicalDiagCat CospanShape SetHomotopicalCat) SetHomotopicalCat
      setHasPullbacks.pb where
  R := idFtr _
  r := idNat _
  r_weq C x := SetHomotopicalCat.W_id (C.obj x)
  Sub _ := True
  R_mem _ := trivial
  G_homotopical_on_Sub {C₁ C₂} α _ _ hα := by
    rcases hα .left with ⟨gL, hL1, hL2⟩
    rcases hα .mid with ⟨gM, hM1, hM2⟩
    rcases hα .right with ⟨gR, hR1, hR2⟩
    refine ⟨fun p => ⟨(gL p.1.1, gR p.1.2), ?_⟩, ?_, ?_⟩
    · have hl := congrArg (fun f => f.down (gL p.1.1)) (α.naturality CospanHom.toMidL)
      have hr := congrArg (fun f => f.down (gR p.1.2)) (α.naturality CospanHom.toMidR)
      dsimp only [SetHomotopicalCat] at hl hr
      rw [hL2 p.1.1] at hl
      rw [hR2 p.1.2] at hr
      have hm := congrArg gM (hl.trans (p.2.trans hr.symm))
      rw [hM1, hM1] at hm
      exact hm
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · exact hL1 p.1.1
      · exact hR1 p.1.2
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · exact hL2 p.1.1
      · exact hR2 p.1.2

private theorem hoInv_eq_id_of_eq_id {M : HomotopicalCat.{u}} {X : M.Obj}
    (w : M.Hom X X) (hw : M.W w) (hid : w = M.id X) :
    hoInv M w hw = (Ho M).id X := by
  apply isIso_cancel_left (locFtr_isIso_of_W w hw)
  erw [hoInv_right, (Ho M).comp_id, hid, (locFtr M).map_id]; rfl

private theorem eq_rec_fun_eq {α : Sort u₁} {β : Type u₂} {a b c : α} (h : a = b)
    (f : a = c → β) (g : b = c → β) (hfg : ∀ hb : b = c, f (h.trans hb) = g hb) :
    h ▸ f = g := by
  cases h
  funext hb
  exact hfg hb

private theorem part4_set_witness (I : Cat.{0}) :
    ∃ (hColim : HasColimits SetHomotopicalCat.toCat I)
      (hPB : HasPullbacks SetHomotopicalCat.toCat)
      (dQ : LeftDeformation (HomotopicalDiagCat I SetHomotopicalCat) SetHomotopicalCat hColim.colim)
      (dR : RightDeformation (HomotopicalDiagCat CospanShape SetHomotopicalCat) SetHomotopicalCat hPB.pb),
      ∀ (X : Ftr I SetHomotopicalCat.toCat) (Ybar : SetHomotopicalCat.Obj)
        (f : SetHomotopicalCat.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))),
        SatisfiesDescentP1At hColim hPB dQ dR X Ybar f := by
  let hColim := setHasColimits I
  let hPB := setHasPullbacks
  let dQ := setIdLeftDef I
  let dR := setIdRightDef
  refine ⟨hColim, hPB, dQ, dR, ?_⟩
  intro X Ybar f
  let Y := descentPullbackDiagram hColim hPB dQ dR X Ybar f
  let π := descentProj hColim hPB dQ dR X Ybar f
  let ρ := descentRightWeq hColim hPB dQ dR X Ybar f
  have hρ_id : hColim.colim.map (dQ.Q.map ρ) = SetHomotopicalCat.id _ := by
    apply congrArg ULift.up
    funext q
    induction q using Quot.ind with
    | _ p => rfl
  have hq_id : hColim.colim.map (dQ.q.app (constDiag I Ybar)) = SetHomotopicalCat.id _ := by
    apply congrArg ULift.up
    funext q
    induction q using Quot.ind with
    | _ p => rfl
  let F_desc : SetHomotopicalCat.Hom (hColim.colim.obj Y) Ybar :=
    SetHomotopicalCat.comp (hColim.colim.map π) (colimFold hColim Ybar)
  have hdesc_eq : descentMap hColim hPB dQ dR X Ybar f =
      (locFtr SetHomotopicalCat).map F_desc := by
    change (Ho SetHomotopicalCat).comp
      ((Ho SetHomotopicalCat).comp
        ((locFtr SetHomotopicalCat).map (hColim.colim.map π))
        (hoInv SetHomotopicalCat (hColim.colim.map (dQ.Q.map ρ)) _))
      ((locFtr SetHomotopicalCat).map (SetHomotopicalCat.comp
        (hColim.colim.map (dQ.q.app (constDiag I Ybar))) (colimFold hColim Ybar))) = _
    erw [hoInv_eq_id_of_eq_id _ _ hρ_id, (Ho SetHomotopicalCat).comp_id, hq_id, SetHomotopicalCat.id_comp]
    erw [← (locFtr SetHomotopicalCat).map_comp]
  have hF_weq : SetHomotopicalCat.W F_desc := by
    let invAux : ∀ (y : Ybar) (q : SetColimObj X), q = f.down y → SetColimObj Y :=
      fun y =>
        Quot.rec
          (motive := fun q => q = f.down y → SetColimObj Y)
          (fun p hp => Quot.mk (SetColimRel Y) ⟨p.1, ⟨(p.2, y), hp⟩⟩)
          (fun p₁ p₂ hrel => by
            cases hrel with
            | step u x =>
              exact eq_rec_fun_eq (Quot.sound (SetColimRel.step u x)) _ _ fun hb =>
                Quot.sound (SetColimRel.step (X := Y) u ⟨(x, y), (Quot.sound (SetColimRel.step u x)).trans hb⟩))
    let inv : Ybar → SetColimObj Y := fun y => invAux y (f.down y) rfl
    refine ⟨inv, ?_, ?_⟩
    · intro z
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨i, ⟨⟨x, y⟩, hxy⟩⟩
        change inv y = Quot.mk (SetColimRel Y) ⟨i, ⟨(x, y), hxy⟩⟩
        dsimp only [inv]
        have hstep : ∀ (q : SetColimObj X) (hq : Quot.mk (SetColimRel X) ⟨i, x⟩ = q)
            (hy : q = f.down y),
            invAux y q hy = Quot.mk (SetColimRel Y) ⟨i, ⟨(x, y), hq.trans hy⟩⟩ := by
          intro q hq
          cases hq
          intro hy
          rfl
        exact hstep (f.down y) hxy rfl
    · intro y
      have hstep : ∀ (q : SetColimObj X) (hq : q = f.down y),
          F_desc.down (invAux y q hq) = y := by
        intro q
        induction q using Quot.ind with
        | _ p =>
          intro hq
          rfl
      exact hstep (f.down y) rfl
  change IsIso (Ho SetHomotopicalCat) (descentMap hColim hPB dQ dR X Ybar f)
  rw [hdesc_eq]
  exact locFtr_isIso_of_W F_desc hF_weq

theorem OMA.solution : type_of% @OMA.S_mo_201607.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N F dQ
    refine ⟨totalLeftDerived dQ, totalLeftDerivedEps dQ, totalLeftDerived_universal dQ, ?_⟩
    intro LF' ε' h'
    exact totalLeftDerived_unique_iso (totalLeftDerived_universal dQ) h'
  · intro M N G dR
    refine ⟨totalRightDerived dR, totalRightDerivedEta dR, totalRightDerived_universal dR, ?_⟩
    intro RG' η' h'
    exact totalRightDerived_unique_iso (totalRightDerived_universal dR) h'
  · intro M I hColim hPB dQ dR₁ dR₂ X Ybar f
    exact part2a_indep_R hColim hPB dQ dR₁ dR₂ X Ybar f
  · intro M I hColim hPB dQ_in dQ₁ dQ₂ dR X Ybar f
    exact part2b_indep_Qout hColim hPB dQ_in dQ₁ dQ₂ dR X Ybar f
  · intro M I hColim hPB dQ₁ dQ₂ dR₁ dR₂ X Ybar u hu
    exact part3_joint_indep hColim hPB dQ₁ dQ₂ dR₁ dR₂ X Ybar u hu
  · exact part4_set_witness

