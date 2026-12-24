import OMAStatements.S_mo_419215
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_419215

theorem w97_functor_ext {C D : SmallCat} (F G : Functor C D) (hobj : F.obj = G.obj)
    (hmap : ∀ (X Y : C.Obj) (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk o1 m1 _ _ =>
  cases G with
  | mk o2 m2 _ _ =>
  simp only at hobj
  subst hobj
  have : @m1 = @m2 := by
    funext X Y f
    exact eq_of_heq (hmap X Y f)
  subst this
  rfl

theorem w97_sketchHom_ext {s t : Sketch} (F G : SketchHom s t) (h : F.functor = G.functor) :
    F = G := by
  cases F; cases G
  simp only at h
  subst h
  rfl

theorem w97_cone_ext {J C : SmallCat} (c1 c2 : Cone J C) (hd : c1.diag = c2.diag)
    (ha : c1.apex = c2.apex) (hl : ∀ j, HEq (c1.leg j) (c2.leg j)) : c1 = c2 := by
  cases c1 with
  | mk d1 a1 l1 _ =>
  cases c2 with
  | mk d2 a2 l2 _ =>
  simp only at hd ha hl
  subst hd ha
  have : l1 = l2 := funext fun j => eq_of_heq (hl j)
  subst this
  rfl

theorem w97_cocone_ext {J C : SmallCat} (c1 c2 : Cocone J C) (hd : c1.diag = c2.diag)
    (ha : c1.apex = c2.apex) (hl : ∀ j, HEq (c1.leg j) (c2.leg j)) : c1 = c2 := by
  cases c1 with
  | mk d1 a1 l1 _ =>
  cases c2 with
  | mk d2 a2 l2 _ =>
  simp only at hd ha hl
  subst hd ha
  have : l1 = l2 := funext fun j => eq_of_heq (hl j)
  subst this
  rfl

theorem w97_natTrans_heq {C D : SmallCat} {F1 G1 F2 G2 : Functor C D}
    (α : NatTrans F1 G1) (β : NatTrans F2 G2) (hF : F1 = F2) (hG : G1 = G2)
    (happ : ∀ X, HEq (α.app X) (β.app X)) : HEq α β := by
  subst hF hG
  cases α with
  | mk a1 _ =>
  cases β with
  | mk a2 _ =>
  have : a1 = a2 := funext fun X => eq_of_heq (happ X)
  subst this
  rfl

theorem w97_map_id_app {s t u : Sketch} (G : SketchHom s (homSketch t u)) (a : s.cat.Obj)
    (b : t.cat.Obj) :
    (G.functor.map (s.cat.id a)).app b = u.cat.id ((G.functor.obj a).functor.obj b) := by
  have h := G.functor.map_id a
  exact congrArg (fun α : NatTrans (G.functor.obj a).functor (G.functor.obj a).functor =>
    α.app b) h

theorem w97_map_comp_app {s t u : Sketch} (G : SketchHom s (homSketch t u))
    {a1 a2 a3 : s.cat.Obj} (f1 : s.cat.Hom a1 a2) (f2 : s.cat.Hom a2 a3) (b : t.cat.Obj) :
    (G.functor.map (s.cat.comp f1 f2)).app b =
      u.cat.comp ((G.functor.map f1).app b) ((G.functor.map f2).app b) := by
  have h := G.functor.map_comp f1 f2
  exact congrArg (fun α : NatTrans (G.functor.obj a1).functor (G.functor.obj a3).functor =>
    α.app b) h

def w97UF {s t u : Sketch} (G : SketchHom s (homSketch t u)) :
    Functor (prodCat s.cat t.cat) u.cat where
  obj p := (G.functor.obj p.1).functor.obj p.2
  map {p q} f := u.cat.comp ((G.functor.map f.1).app p.2) ((G.functor.obj q.1).functor.map f.2)
  map_id p := by
    show u.cat.comp ((G.functor.map (s.cat.id p.1)).app p.2)
      ((G.functor.obj p.1).functor.map (t.cat.id p.2)) = _
    rw [w97_map_id_app, (G.functor.obj p.1).functor.map_id, u.cat.id_comp]
  map_comp {p q r} f g := by
    show u.cat.comp ((G.functor.map (s.cat.comp f.1 g.1)).app p.2)
      ((G.functor.obj r.1).functor.map (t.cat.comp f.2 g.2)) = _
    rw [w97_map_comp_app, (G.functor.obj r.1).functor.map_comp]
    have hn := (G.functor.map g.1).naturality f.2
    show _ = u.cat.comp (u.cat.comp ((G.functor.map f.1).app p.2)
      ((G.functor.obj q.1).functor.map f.2))
      (u.cat.comp ((G.functor.map g.1).app q.2) ((G.functor.obj r.1).functor.map g.2))
    rw [u.cat.comp_assoc, u.cat.comp_assoc]
    exact congrArg (u.cat.comp _) ((u.cat.comp_assoc _ _ _).symm.trans
      ((congrArg (fun x => u.cat.comp x _) hn.symm).trans (u.cat.comp_assoc _ _ _)))

theorem w97_UF_left {s t u : Sketch} (G : SketchHom s (homSketch t u)) (a : s.cat.Obj)
    {b1 b2 : t.cat.Obj} (g : t.cat.Hom b1 b2) :
    (w97UF G).map ((s.cat.id a, g) : (prodCat s.cat t.cat).Hom (a, b1) (a, b2)) =
      (G.functor.obj a).functor.map g := by
  show u.cat.comp ((G.functor.map (s.cat.id a)).app b1) ((G.functor.obj a).functor.map g) = _
  rw [w97_map_id_app, u.cat.id_comp]

theorem w97_UF_right {s t u : Sketch} (G : SketchHom s (homSketch t u)) (b : t.cat.Obj)
    {a1 a2 : s.cat.Obj} (f : s.cat.Hom a1 a2) :
    (w97UF G).map ((f, t.cat.id b) : (prodCat s.cat t.cat).Hom (a1, b) (a2, b)) =
      (G.functor.map f).app b := by
  show u.cat.comp ((G.functor.map f).app b) ((G.functor.obj a2).functor.map (t.cat.id b)) = _
  rw [(G.functor.obj a2).functor.map_id, u.cat.comp_id]

theorem w97_cone_left {s t u : Sketch} (G : SketchHom s (homSketch t u)) (a : s.cat.Obj)
    {J : SmallCat} (c : Cone J t.cat) :
    mapCone (w97UF G) (mapCone (leftSlice s.cat t.cat a) c) =
      mapCone (G.functor.obj a).functor c := by
  apply w97_cone_ext
  · apply w97_functor_ext
    · rfl
    · intro X Y f
      exact heq_of_eq (w97_UF_left G a _)
  · rfl
  · intro j
    exact heq_of_eq (w97_UF_left G a _)

theorem w97_cone_right {s t u : Sketch} (G : SketchHom s (homSketch t u)) (b : t.cat.Obj)
    {J : SmallCat} (c : Cone J s.cat) :
    mapCone (w97UF G) (mapCone (rightSlice s.cat t.cat b) c) =
      mapCone (evalFunctor t u b) (mapCone G.functor c) := by
  apply w97_cone_ext
  · apply w97_functor_ext
    · rfl
    · intro X Y f
      exact heq_of_eq (w97_UF_right G b _)
  · rfl
  · intro j
    exact heq_of_eq (w97_UF_right G b _)

theorem w97_cocone_left {s t u : Sketch} (G : SketchHom s (homSketch t u)) (a : s.cat.Obj)
    {J : SmallCat} (c : Cocone J t.cat) :
    mapCocone (w97UF G) (mapCocone (leftSlice s.cat t.cat a) c) =
      mapCocone (G.functor.obj a).functor c := by
  apply w97_cocone_ext
  · apply w97_functor_ext
    · rfl
    · intro X Y f
      exact heq_of_eq (w97_UF_left G a _)
  · rfl
  · intro j
    exact heq_of_eq (w97_UF_left G a _)

theorem w97_cocone_right {s t u : Sketch} (G : SketchHom s (homSketch t u)) (b : t.cat.Obj)
    {J : SmallCat} (c : Cocone J s.cat) :
    mapCocone (w97UF G) (mapCocone (rightSlice s.cat t.cat b) c) =
      mapCocone (evalFunctor t u b) (mapCocone G.functor c) := by
  apply w97_cocone_ext
  · apply w97_functor_ext
    · rfl
    · intro X Y f
      exact heq_of_eq (w97_UF_right G b _)
  · rfl
  · intro j
    exact heq_of_eq (w97_UF_right G b _)

def w97Uncurry {s t u : Sketch} (G : SketchHom s (homSketch t u)) :
    SketchHom (tensorSketch s t) u where
  functor := w97UF G
  pres_cones := by
    intro J c hc
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · exact (congrArg (u.cones J) (w97_cone_left G a c')).mpr ((G.functor.obj a).pres_cones c' hc')
    · exact (congrArg (u.cones J) (w97_cone_right G b c')).mpr (G.pres_cones c' hc' b)
  pres_cocones := by
    intro J c hc
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · exact (congrArg (u.cocones J) (w97_cocone_left G a c')).mpr ((G.functor.obj a).pres_cocones c' hc')
    · exact (congrArg (u.cocones J) (w97_cocone_right G b c')).mpr (G.pres_cocones c' hc' b)

theorem w97_left_inv (s t u : Sketch) (F : SketchHom (tensorSketch s t) u) :
    w97Uncurry (sketchCurry s t u F) = F := by
  apply w97_sketchHom_ext
  apply w97_functor_ext
  · rfl
  · intro X Y f
    apply heq_of_eq
    refine (F.functor.map_comp (X := X) (Y := (Y.1, X.2)) (Z := Y)
      ((f.1, t.cat.id X.2) : s.cat.Hom X.1 Y.1 × t.cat.Hom X.2 X.2)
      ((s.cat.id Y.1, f.2) : s.cat.Hom Y.1 Y.1 × t.cat.Hom X.2 Y.2)).symm.trans ?_
    congr 1
    exact Prod.ext (s.cat.comp_id f.1) (t.cat.id_comp f.2)

theorem w97_right_inv (s t u : Sketch) (G : SketchHom s (homSketch t u)) :
    sketchCurry s t u (w97Uncurry G) = G := by
  have hobj : ∀ a, (sketchCurry s t u (w97Uncurry G)).functor.obj a = G.functor.obj a := by
    intro a
    apply w97_sketchHom_ext
    apply w97_functor_ext
    · rfl
    · intro X Y f
      exact heq_of_eq (w97_UF_left G a f)
  apply w97_sketchHom_ext
  apply w97_functor_ext
  · exact funext hobj
  · intro X Y f
    apply w97_natTrans_heq
    · exact congrArg SketchHom.functor (hobj X)
    · exact congrArg SketchHom.functor (hobj Y)
    · intro b
      exact heq_of_eq (w97_UF_right G b f)

theorem w97_c1 (s t u : Sketch) : Function.Bijective (sketchCurry s t u) :=
  ⟨Function.LeftInverse.injective (w97_left_inv s t u),
   Function.RightInverse.surjective (w97_right_inv s t u)⟩

theorem w97_lim_std : IsLimitConeType stdModel pcsProdCone := by
  intro W p hp
  refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
  · intro j w
    cases j <;> rfl
  · intro h' hh'
    funext w
    exact Prod.ext (hh' false w) (hh' true w)

theorem w97_lim_bc : IsLimitConeType badColimModel pcsProdCone := by
  intro W p hp
  refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
  · intro j w
    cases j <;> rfl
  · intro h' hh'
    funext w
    exact Prod.ext (hh' false w) (hh' true w)

theorem w97_colim_std : IsColimitCoconeType stdModel pcsCoprodCocone := by
  intro W q hq
  refine ⟨fun x => Sum.elim (q false) (q true) x, ?_, ?_⟩
  · intro j x
    cases j <;> rfl
  · intro h' hh'
    funext x
    cases x with
    | inl a => exact hh' false a
    | inr b => exact hh' true b

theorem w97_colim_bl : IsColimitCoconeType badLimModel pcsCoprodCocone := by
  intro W q hq
  refine ⟨fun x => Sum.elim (q false) (q true) x, ?_, ?_⟩
  · intro j x
    cases j <;> rfl
  · intro h' hh'
    funext x
    cases x with
    | inl a => exact hh' false a
    | inr b => exact hh' true b

theorem w97_pl (F : TypeFunctor pcsCat) (h : IsLimitConeType F pcsProdCone) :
    PreservesLimits prodCoprodSketch F := by
  intro J c hc
  obtain ⟨hJ, hc⟩ := hc
  subst hJ
  subst hc
  exact h

theorem w97_pc (F : TypeFunctor pcsCat) (h : IsColimitCoconeType F pcsCoprodCocone) :
    PreservesColimits prodCoprodSketch F := by
  intro J c hc
  obtain ⟨hJ, hc⟩ := hc
  subst hJ
  subst hc
  exact h

theorem w97_not_bc : ¬ IsModel prodCoprodSketch badColimModel := by
  intro h
  have h2 := h.2 pairIndexCat pcsCoprodCocone ⟨rfl, rfl⟩
  obtain ⟨g, hg, _⟩ := h2 Bool (fun j _ => j) (fun u x => by cases u with | up e => subst e; rfl)
  have e1 := hg false false
  have e2 := hg true (0 : Nat)
  exact Bool.false_ne_true (e1.symm.trans e2)

theorem w97_not_bl : ¬ IsModel prodCoprodSketch badLimModel := by
  intro h
  have h1 := h.1 pairIndexCat pcsProdCone ⟨rfl, rfl⟩
  obtain ⟨g, hg, _⟩ := h1 Bool (fun j w => match j with
    | false => w
    | true => (0 : Nat)) (fun {j k} u w => by cases u with | up e => subst e; cases j <;> rfl)
  have e1 := hg false true
  exact Bool.false_ne_true e1

end OMA.S_mo_419215

theorem OMA.solution : type_of% @OMA.S_mo_419215.main := by
  refine ⟨OMA.S_mo_419215.w97_c1, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact ⟨rfl, rfl, rfl⟩
  · intro s t G F hF
    exact ⟨fun J c hc => hF.1 J _ (G.pres_cones c hc),
      fun J c hc => hF.2 J _ (G.pres_cocones c hc)⟩
  · intro s t F
    constructor
    · intro hF
      refine ⟨fun a => ⟨fun J c hc => ?_, fun J c hc => ?_⟩,
        fun b => ⟨fun J c hc => ?_, fun J c hc => ?_⟩⟩
      · exact hF.1 J _ (Or.inl ⟨a, c, hc, rfl⟩)
      · exact hF.2 J _ (Or.inl ⟨a, c, hc, rfl⟩)
      · exact hF.1 J _ (Or.inr ⟨b, c, hc, rfl⟩)
      · exact hF.2 J _ (Or.inr ⟨b, c, hc, rfl⟩)
    · rintro ⟨hl, hr⟩
      constructor
      · intro J c hc
        rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
        · exact (hl a).1 J c' hc'
        · exact (hr b).1 J c' hc'
      · intro J c hc
        rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
        · exact (hl a).2 J c' hc'
        · exact (hr b).2 J c' hc'
  · exact ⟨⟨OMA.S_mo_419215.w97_pl _ OMA.S_mo_419215.w97_lim_std,
      OMA.S_mo_419215.w97_pc _ OMA.S_mo_419215.w97_colim_std⟩,
      OMA.S_mo_419215.w97_pl _ OMA.S_mo_419215.w97_lim_bc, OMA.S_mo_419215.w97_not_bc,
      OMA.S_mo_419215.w97_pc _ OMA.S_mo_419215.w97_colim_bl, OMA.S_mo_419215.w97_not_bl⟩
