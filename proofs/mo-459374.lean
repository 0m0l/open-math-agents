import OMAStatements.S_mo_459374

/-!
# Proof of mo-459374

Constructive, using only propext and Quot.sound. Elements of a pointwise filtered colimit of
presheaves are related iff a single zigzag step relates them, by filteredness. Comparing an
arbitrary colimit cocone with the pointwise one gives finite presentability of `y(c)`; the
Yoneda bijection is evaluation at the identity. The elements cocone is a colimit via
`u(x) = h_x(id)`. Flatness of the pointwise colimit is checked on representatives. The right
adjoint is `R(e)(c) = Hom(F(y c), e)`, flat because `F` preserves the chosen finite colimits of
representables, and the bijection comes from `F` preserving the elements colimit. The example
is the poset `false < true` with the constant functor at `y(false)`, which is initial in Ind.
-/

namespace OMA.mo_459374_proof

open OMA.S_mo_459374

/-! ### Presheaf morphisms -/

theorem ph_ext {C : SmallCat} {X Y : PSh C} (α β : PShHom X Y)
    (h : ∀ A x, α.app A x = β.app A x) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have : a = b := funext fun A => funext fun x => h A x
      subst this
      rfl

theorem app_congr {C : SmallCat} {X Y : PSh C} {α β : PShHom X Y} (h : α = β) (A : C.Obj)
    (x : X.obj A) : α.app A x = β.app A x := h ▸ rfl

/-- The Yoneda map `y c → X` attached to `x ∈ X(c)`. -/
def yo {C : SmallCat} (X : PSh C) {c : C.Obj} (x : X.obj c) : PShHom (yonedaObj C c) X where
  app := fun _ g => X.map g x
  nat := fun f g => X.map_comp g f x

theorem yo_unique {C : SmallCat} {X : PSh C} {c : C.Obj} (β γ : PShHom (yonedaObj C c) X)
    (h : β.app c (C.id c) = γ.app c (C.id c)) : β = γ := by
  apply ph_ext
  intro A g
  have e1 : β.app A g = X.map g (β.app c (C.id c)) := by
    have := β.nat g (C.id c)
    have hg : (yonedaObj C c).map g (C.id c) = g := C.id_comp (X := A) (Y := c) g
    rw [hg] at this
    exact this
  have e2 : γ.app A g = X.map g (γ.app c (C.id c)) := by
    have := γ.nat g (C.id c)
    have hg : (yonedaObj C c).map g (C.id c) = g := C.id_comp (X := A) (Y := c) g
    rw [hg] at this
    exact this
  rw [e1, e2, h]

theorem yo_id {C : SmallCat} (X : PSh C) {c : C.Obj} (x : X.obj c) :
    (yo X x).app c (C.id c) = x := X.map_id c x

/-! ### Pointwise filtered colimits of presheaves -/

section Filt

variable {C I : SmallCat} (D : SmallToLargeFunctor I (PShCat C))

theorem Dmap_comp_app {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j) (c : C.Obj)
    (x : (D.obj i).obj c) :
    (D.map (I.comp g f)).app c x = (D.map g).app c ((D.map f).app c x) := by
  rw [D.map_comp]; rfl

theorem Dmap_id_app {i : I.Obj} (c : C.Obj) (x : (D.obj i).obj c) :
    (D.map (I.id i)).app c x = x := by
  rw [D.map_id]; rfl

theorem filt_trans (hI : IsFiltered I) (c : C.Obj) {a b d : Σ i : I.Obj, (D.obj i).obj c}
    (h1 : PShFiltRel D c a b) (h2 : PShFiltRel D c b d) : PShFiltRel D c a d := by
  obtain ⟨k1, u1, v1, e1⟩ := h1
  show ∃ (k : I.Obj) (u : I.Hom a.1 k) (v : I.Hom d.1 k), (D.map u).app c a.2 = (D.map v).app c d.2
  obtain ⟨k2, u2, v2, e2⟩ := h2
  obtain ⟨k3, w1, w2, _⟩ := hI.2.1 k1 k2
  obtain ⟨k4, w, hw⟩ := hI.2.2 (I.comp w1 v1) (I.comp w2 u2)
  refine ⟨k4, I.comp w (I.comp w1 u1), I.comp w (I.comp w2 v2), ?_⟩
  show (D.map (I.comp w (I.comp w1 u1))).app c a.2 = (D.map (I.comp w (I.comp w2 v2))).app c d.2
  calc (D.map (I.comp w (I.comp w1 u1))).app c a.2
      = (D.map w).app c ((D.map w1).app c ((D.map u1).app c a.2)) := by
        rw [Dmap_comp_app, Dmap_comp_app]
    _ = (D.map w).app c ((D.map w1).app c ((D.map v1).app c b.2)) := by rw [e1]
    _ = (D.map (I.comp w (I.comp w1 v1))).app c b.2 := by
        rw [Dmap_comp_app, Dmap_comp_app]
    _ = (D.map (I.comp w (I.comp w2 u2))).app c b.2 := by rw [hw]
    _ = (D.map w).app c ((D.map w2).app c ((D.map u2).app c b.2)) := by
        rw [Dmap_comp_app, Dmap_comp_app]
    _ = (D.map w).app c ((D.map w2).app c ((D.map v2).app c d.2)) := by rw [e2]
    _ = (D.map (I.comp w (I.comp w2 v2))).app c d.2 := by
        rw [Dmap_comp_app, Dmap_comp_app]

theorem filt_symm (c : C.Obj) {a b : Σ i : I.Obj, (D.obj i).obj c}
    (h : PShFiltRel D c a b) : PShFiltRel D c b a := by
  obtain ⟨k, u, v, e⟩ := h
  exact ⟨k, v, u, e.symm⟩

theorem filt_refl (c : C.Obj) (a : Σ i : I.Obj, (D.obj i).obj c) : PShFiltRel D c a a :=
  ⟨a.1, I.id a.1, I.id a.1, rfl⟩

theorem filt_exact (hI : IsFiltered I) (c : C.Obj) {a b : Σ i : I.Obj, (D.obj i).obj c}
    (h : Quot.mk (PShFiltRel D c) a = Quot.mk (PShFiltRel D c) b) : PShFiltRel D c a b := by
  let P : Quot (PShFiltRel D c) → Prop :=
    Quot.lift (fun b => PShFiltRel D c a b) (fun b b' hbb' => propext
      ⟨fun hab => filt_trans D hI c hab hbb', fun hab' => filt_trans D hI c hab' (filt_symm D c hbb')⟩)
  have : P (Quot.mk _ a) := filt_refl D c a
  rw [h] at this
  exact this

theorem colim_psh : IsColimit (PShCat C) D (pshFiltColim D) (pshFiltCocone D) := by
  refine And.intro (fun {i j} u => ?_) (fun Z h hc => ?_)
  · apply ph_ext
    intro c x
    exact Quot.sound ⟨j, I.id j, u, by rw [Dmap_id_app]⟩
  · let u : PShHom (pshFiltColim D) Z :=
      { app := fun c => Quot.lift (fun a => (h a.1).app c a.2) (by
          intro a b ⟨k, u, v, e⟩
          have h1 := app_congr (hc u) c a.2
          have h2 := app_congr (hc v) c b.2
          exact h1.symm.trans ((congrArg ((h k).app c) e).trans h2))
        nat := fun {A B} f q => by
          induction q using Quot.ind with
          | _ a => exact (h a.1).nat f a.2 }
    refine ⟨u, fun i => ph_ext _ _ (fun c x => rfl), fun u' hu' => ph_ext _ _ (fun c q => ?_)⟩
    induction q using Quot.ind with
    | _ a => exact app_congr (hu' a.1) c a.2

end Filt

end OMA.mo_459374_proof

namespace OMA.mo_459374_proof

open OMA.S_mo_459374

theorem part1a (C : SmallCat) (c : C.Obj) (X : PSh C) :
    IsBijective (fun (α : (PShCat C).Hom (yonedaObj C c) X) => α.app c (C.id c)) :=
  ⟨fun α β h => yo_unique α β h, fun x => ⟨yo X x, yo_id X x⟩⟩

theorem part1b (C : SmallCat) (c : C.Obj) : IsFinPresentable (PShCat C) (yonedaObj C c) := by
  intro I hI D L cocone hcolim
  obtain ⟨φ, hφ, -⟩ := hcolim.2 (pshFiltColim D) (pshFiltCocone D) (colim_psh D).1
  obtain ⟨ψ, hψ, -⟩ := (colim_psh D).2 L cocone hcolim.1
  obtain ⟨u0, -, huniq⟩ := hcolim.2 L cocone hcolim.1
  have hid : ((PShCat C).comp ψ φ : PShHom L L) = (PShCat C).id L := by
    have e1 := huniq ((PShCat C).comp ψ φ) (fun i => by
      apply ph_ext
      intro A x
      have a1 := app_congr (hφ i) A x
      have a2 := app_congr (hψ i) A x
      show ψ.app A (φ.app A ((cocone i).app A x)) = (cocone i).app A x
      have a1' : φ.app A ((cocone i).app A x) = (pshFiltCocone D i).app A x := a1
      rw [a1']
      exact a2)
    have e2 := huniq ((PShCat C).id L) (fun i => rfl)
    rw [e1, e2]
  have hpsi : ∀ y : L.obj c, ψ.app c (φ.app c y) = y := fun y => app_congr hid c y
  refine ⟨?_, ?_⟩
  · intro p q
    induction p using Quot.ind with
    | _ a =>
    induction q using Quot.ind with
    | _ b =>
    intro h
    have h0 := app_congr h c (C.id c)
    have h1 := congrArg (φ.app c) h0
    have ea : φ.app c (((PShCat C).comp (cocone a.1) a.2).app c (C.id c)) =
        Quot.mk (PShFiltRel D c) ⟨a.1, a.2.app c (C.id c)⟩ :=
      app_congr (hφ a.1) c (a.2.app c (C.id c))
    have eb : φ.app c (((PShCat C).comp (cocone b.1) b.2).app c (C.id c)) =
        Quot.mk (PShFiltRel D c) ⟨b.1, b.2.app c (C.id c)⟩ :=
      app_congr (hφ b.1) c (b.2.app c (C.id c))
    have h2 := filt_exact D hI c (ea.symm.trans (h1.trans eb))
    obtain ⟨k, u, v, e⟩ := h2
    exact Quot.sound ⟨k, u, v, yo_unique _ _ e⟩
  · intro β
    have key : ∀ q : (pshFiltColim D).obj c, ψ.app c q = β.app c (C.id c) →
        ∃ a, homFiltMap D (yonedaObj C c) L cocone hcolim.1 a = β := by
      intro q
      induction q using Quot.ind with
      | _ a =>
        intro hq
        refine ⟨Quot.mk _ ⟨a.1, yo (D.obj a.1) a.2⟩, ?_⟩
        apply yo_unique
        show (cocone a.1).app c ((D.obj a.1).map (C.id c) a.2) = β.app c (C.id c)
        rw [(D.obj a.1).map_id, ← hq]
        exact (app_congr (hψ a.1) c a.2).symm
    exact key _ (hpsi _)

theorem elem_key (C : SmallCat) (X : (IndCat C).Obj) (Z : PSh C)
    (h : ∀ a : (ElemCat C X.1).Obj, PShHom (yonedaObj C a.1) Z)
    (hc : ∀ {a b : (ElemCat C X.1).Obj} (u : (ElemCat C X.1).Hom a b),
      (PShCat C).comp (h b) ((yoneda C).map u.1) = h a)
    {A B : C.Obj} (g : C.Hom A B) (x : X.1.obj B) :
    (h ⟨A, X.1.map g x⟩).app A (C.id A) = (h ⟨B, x⟩).app A g := by
  have := app_congr (hc (a := ⟨A, X.1.map g x⟩) (b := ⟨B, x⟩) ⟨g, rfl⟩) A (C.id A)
  calc (h ⟨A, X.1.map g x⟩).app A (C.id A) = (h ⟨B, x⟩).app A (C.comp g (C.id A)) := this.symm
    _ = (h ⟨B, x⟩).app A g := by rw [C.comp_id]

theorem yo_nat_id (C : SmallCat) (Z : PSh C) {B : C.Obj} (β : PShHom (yonedaObj C B) Z)
    {A : C.Obj} (g : C.Hom A B) : β.app A g = Z.map g (β.app B (C.id B)) := by
  have := β.nat g (C.id B)
  have hg : (yonedaObj C B).map g (C.id B) = g := C.id_comp (X := A) (Y := B) g
  rw [hg] at this
  exact this

theorem part2 (C : SmallCat) (X : (IndCat C).Obj) :
    IsFiltered (ElemCat C X.1) ∧ IsColimit (IndCat C) (elemDiagram C X) X (elemCocone C X) := by
  refine ⟨X.2, And.intro (fun {a b} u => ?_) (fun Z h hc => ?_)⟩
  · apply ph_ext
    intro A g
    exact (X.1.map_comp u.1 g b.2).trans (congrArg (X.1.map g) u.2)
  · have hc' : ∀ {a b : (ElemCat C X.1).Obj} (u : (ElemCat C X.1).Hom a b),
        (PShCat C).comp (h b) ((yoneda C).map u.1) = h a := fun u => hc u
    let u : PShHom X.1 Z.1 :=
      { app := fun c x => (h ⟨c, x⟩).app c (C.id c)
        nat := fun {A B} f x => by
          show (h ⟨A, X.1.map f x⟩).app A (C.id A) = Z.1.map f ((h ⟨B, x⟩).app B (C.id B))
          rw [elem_key C X Z.1 h hc' f x]
          exact yo_nat_id C Z.1 (h ⟨B, x⟩) f }
    refine ⟨u, fun a => ph_ext _ _ (fun A g => ?_), fun u' hu' => ph_ext _ _ (fun A x => ?_)⟩
    · show (h ⟨A, X.1.map g a.2⟩).app A (C.id A) = (h a).app A g
      exact elem_key C X Z.1 h hc' g a.2
    · have := app_congr (hu' ⟨A, x⟩) A (C.id A)
      show u'.app A x = (h ⟨A, x⟩).app A (C.id A)
      rw [← this]
      show u'.app A x = u'.app A (X.1.map (C.id A) x)
      rw [X.1.map_id]

end OMA.mo_459374_proof

namespace OMA.mo_459374_proof

open OMA.S_mo_459374

theorem flat_core (C I : SmallCat) (hI : IsFiltered I) (D : SmallToLargeFunctor I (PShCat C))
    (hD : ∀ i, IsFlat C (D.obj i)) : IsFlat C (pshFiltColim D) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i0, -⟩ := hI.1
    obtain ⟨⟨c, x⟩, -⟩ := (hD i0).1
    exact ⟨⟨c, Quot.mk _ ⟨i0, x⟩⟩, trivial⟩
  · intro a b
    obtain ⟨c1, q1⟩ := a
    obtain ⟨c2, q2⟩ := b
    induction q1 using Quot.ind with
    | _ a1 =>
    induction q2 using Quot.ind with
    | _ a2 =>
    obtain ⟨i1, x1⟩ := a1
    obtain ⟨i2, x2⟩ := a2
    obtain ⟨k, u1, u2, -⟩ := hI.2.1 i1 i2
    obtain ⟨⟨c3, y⟩, f1, f2, -⟩ := (hD k).2.1 ⟨c1, (D.map u1).app c1 x1⟩ ⟨c2, (D.map u2).app c2 x2⟩
    refine ⟨⟨c3, Quot.mk _ ⟨k, y⟩⟩, ⟨f1.1, ?_⟩, ⟨f2.1, ?_⟩, trivial⟩
    · show Quot.mk (PShFiltRel D c1) ⟨k, (D.obj k).map f1.1 y⟩ = Quot.mk _ ⟨i1, x1⟩
      apply Quot.sound
      refine ⟨k, I.id k, u1, ?_⟩
      show (D.map (I.id k)).app c1 ((D.obj k).map f1.1 y) = (D.map u1).app c1 x1
      rw [Dmap_id_app]
      exact f1.2
    · show Quot.mk (PShFiltRel D c2) ⟨k, (D.obj k).map f2.1 y⟩ = Quot.mk _ ⟨i2, x2⟩
      apply Quot.sound
      refine ⟨k, I.id k, u2, ?_⟩
      show (D.map (I.id k)).app c2 ((D.obj k).map f2.1 y) = (D.map u2).app c2 x2
      rw [Dmap_id_app]
      exact f2.2
  · intro a b f g
    obtain ⟨c1, q1⟩ := a
    obtain ⟨c2, q2⟩ := b
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction q2 using Quot.ind with
    | _ a2 =>
    obtain ⟨i, x⟩ := a2
    have hfg : Quot.mk (PShFiltRel D c1) ⟨i, (D.obj i).map f x⟩ =
        Quot.mk (PShFiltRel D c1) ⟨i, (D.obj i).map g x⟩ := hf.trans hg.symm
    obtain ⟨k, u, v, e⟩ := filt_exact D hI c1 hfg
    obtain ⟨k', w0, hw0⟩ := hI.2.2 u v
    let t := I.comp w0 u
    have et : (D.map t).app c1 ((D.obj i).map f x) = (D.map t).app c1 ((D.obj i).map g x) := by
      calc (D.map t).app c1 ((D.obj i).map f x)
          = (D.map w0).app c1 ((D.map u).app c1 ((D.obj i).map f x)) := Dmap_comp_app D w0 u c1 _
        _ = (D.map w0).app c1 ((D.map v).app c1 ((D.obj i).map g x)) := by
            rw [show (D.map u).app c1 ((D.obj i).map f x) = (D.map v).app c1 ((D.obj i).map g x)
              from e]
        _ = (D.map (I.comp w0 v)).app c1 ((D.obj i).map g x) := (Dmap_comp_app D w0 v c1 _).symm
        _ = (D.map t).app c1 ((D.obj i).map g x) := by rw [← hw0]
    let x' := (D.map t).app c2 x
    have ex : (D.obj k').map f x' = (D.obj k').map g x' := by
      have n1 := (D.map t).nat f x
      have n2 := (D.map t).nat g x
      exact n1.symm.trans (et.trans n2)
    obtain ⟨⟨c3, y⟩, w, hw⟩ := (hD k').2.2 (i := ⟨c1, (D.obj k').map f x'⟩) (j := ⟨c2, x'⟩)
      ⟨f, rfl⟩ ⟨g, ex.symm⟩
    refine ⟨⟨c3, Quot.mk _ ⟨k', y⟩⟩, ⟨w.1, ?_⟩, ?_⟩
    · show Quot.mk (PShFiltRel D c2) ⟨k', (D.obj k').map w.1 y⟩ = Quot.mk _ ⟨i, x⟩
      apply Quot.sound
      refine ⟨k', I.id k', t, ?_⟩
      show (D.map (I.id k')).app c2 ((D.obj k').map w.1 y) = (D.map t).app c2 x
      rw [Dmap_id_app]
      exact w.2
    · have hw' : C.comp w.1 f = C.comp w.1 g := congrArg Subtype.val hw
      exact Subtype.ext hw'

theorem part3 (C I : SmallCat) (hI : IsFiltered I) (D : SmallToLargeFunctor I (IndCat C)) :
    ∃ (hflat : IsFlat C (pshFiltColim (compSL D (indIncl C)))),
      IsColimit (IndCat C) D ⟨pshFiltColim (compSL D (indIncl C)), hflat⟩
        (pshFiltCocone (compSL D (indIncl C))) ∧
      IsColimit (PShCat C) (compSL D (indIncl C)) (pshFiltColim (compSL D (indIncl C)))
        (pshFiltCocone (compSL D (indIncl C))) := by
  refine ⟨flat_core C I hI (compSL D (indIncl C)) (fun i => (D.obj i).2), ?_, colim_psh _⟩
  have H := colim_psh (compSL D (indIncl C))
  exact And.intro (fun u => H.1 u) (fun Z h hc => H.2 Z.1 h hc)

end OMA.mo_459374_proof

namespace OMA.mo_459374_proof

open OMA.S_mo_459374

section SAFT

variable {C : SmallCat} {E : LargeCat} (F : LargeFunctor (IndCat C) E)

def Rpsh (e : E.Obj) : PSh C where
  obj c := E.Hom (F.obj ((yonedaInd C).obj c)) e
  map f φ := E.comp φ (F.map ((yonedaInd C).map f))
  map_id A φ := by rw [(yonedaInd C).map_id, F.map_id, E.comp_id]
  map_comp g f φ := by rw [(yonedaInd C).map_comp, F.map_comp, E.assoc]

theorem Rflat (hC : HasFiniteColimits C) (hpf : PreservesFiniteColimits hC (compSL (yonedaInd C) F))
    (e : E.Obj) : IsFlat C (Rpsh F e) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, -⟩ := hpf.1 e
    exact ⟨⟨hC.init, u⟩, trivial⟩
  · intro a b
    obtain ⟨X, x⟩ := a
    obtain ⟨Y, y⟩ := b
    obtain ⟨h, h1, h2, -⟩ := hpf.2.1 X Y e x y
    exact ⟨⟨(hC.coprod X Y).P, h⟩, ⟨(hC.coprod X Y).inl, h1⟩, ⟨(hC.coprod X Y).inr, h2⟩, trivial⟩
  · intro a b f g
    obtain ⟨X, x⟩ := a
    obtain ⟨Y, y⟩ := b
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    have hfg : E.comp y ((compSL (yonedaInd C) F).map f) =
        E.comp y ((compSL (yonedaInd C) F).map g) := hf.trans hg.symm
    obtain ⟨u, hu, -⟩ := hpf.2.2 f g e y hfg
    exact ⟨⟨(hC.coeq f g).Q, u⟩, ⟨(hC.coeq f g).q, hu⟩, Subtype.ext (hC.coeq f g).comm⟩

def Rfun (hC : HasFiniteColimits C) (hpf : PreservesFiniteColimits hC (compSL (yonedaInd C) F)) :
    LargeFunctor E (IndCat C) where
  obj e := ⟨Rpsh F e, Rflat F hC hpf e⟩
  map {e1 e2} g := (⟨fun _ φ => E.comp g φ, fun _ _ => (E.assoc _ _ _).symm⟩ :
    PShHom (Rpsh F e1) (Rpsh F e2))
  map_id _ := ph_ext _ _ (fun _ φ => E.id_comp φ)
  map_comp g f := ph_ext _ _ (fun _ φ => E.assoc g f φ)

def phiAdj (hC : HasFiniteColimits C) (hpf : PreservesFiniteColimits hC (compSL (yonedaInd C) F))
    (X : (IndCat C).Obj) (e : E.Obj) (f : E.Hom (F.obj X) e) :
    (IndCat C).Hom X ((Rfun F hC hpf).obj e) :=
  (⟨fun c x => E.comp f (F.map (elemCocone C X ⟨c, x⟩)), fun {A B} f' x => by
    have hcomm : (IndCat C).comp (elemCocone C X ⟨B, x⟩) ((yonedaInd C).map f') =
        elemCocone C X ⟨A, X.1.map f' x⟩ :=
      (part2 C X).2.1 (i := ⟨A, X.1.map f' x⟩) (j := ⟨B, x⟩) ⟨f', rfl⟩
    show E.comp f (F.map (elemCocone C X ⟨A, X.1.map f' x⟩)) =
      E.comp (E.comp f (F.map (elemCocone C X ⟨B, x⟩))) (F.map ((yonedaInd C).map f'))
    rw [← hcomm]
    exact (congrArg (E.comp f) (F.map_comp _ _)).trans (E.assoc _ _ _).symm⟩ : PShHom X.1 (Rpsh F e))

theorem part4 (hC : HasFiniteColimits C) (hfilt : PreservesFilteredColimits F)
    (hpf : PreservesFiniteColimits hC (compSL (yonedaInd C) F)) :
    IsAdjunction F (Rfun F hC hpf) := by
  refine ⟨phiAdj F hC hpf, ?_, ?_, ?_⟩
  · intro X e
    have hcol := hfilt (ElemCat C X.1) X.2 (elemDiagram C X) X (elemCocone C X) (part2 C X).2
    refine ⟨?_, ?_⟩
    · intro f1 f2 h
      have hh : ∀ a : (ElemCat C X.1).Obj,
          E.comp f1 (F.map (elemCocone C X a)) = E.comp f2 (F.map (elemCocone C X a)) :=
        fun a => app_congr h a.1 a.2
      obtain ⟨u, -, huniq⟩ := hcol.2 e (fun a => E.comp f1 (F.map (elemCocone C X a)))
        (fun {a b} v => (E.assoc _ _ _).trans (congrArg (E.comp f1) (hcol.1 v)))
      exact (huniq f1 (fun a => rfl)).trans (huniq f2 (fun a => (hh a).symm)).symm
    · intro α
      obtain ⟨f, hf, -⟩ := hcol.2 e (fun a => α.app a.1 a.2) (fun {a b} v => by
        have := α.nat v.1 b.2
        rw [v.2] at this
        exact this.symm)
      exact ⟨f, ph_ext _ _ (fun c x => hf ⟨c, x⟩)⟩
  · intro X Y e α f
    apply ph_ext
    intro c x
    have hα : (IndCat C).comp α (elemCocone C X ⟨c, x⟩) = elemCocone C Y ⟨c, α.app c x⟩ :=
      ph_ext _ _ (fun A g => α.nat g x)
    show E.comp (E.comp f (F.map α)) (F.map (elemCocone C X ⟨c, x⟩)) =
      E.comp f (F.map (elemCocone C Y ⟨c, α.app c x⟩))
    rw [← hα]
    exact (E.assoc _ _ _).trans (congrArg (E.comp f) (F.map_comp _ _)).symm
  · intro X e1 e2 g f
    exact ph_ext _ _ (fun c x => E.assoc g f _)

end SAFT

end OMA.mo_459374_proof

namespace OMA.mo_459374_proof

open OMA.S_mo_459374

def BC : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> decide⟩
  comp {X Y Z} g f := ⟨by
    have hg := g.down
    have hf := f.down
    revert hg hf
    cases X <;> cases Y <;> cases Z <;> decide⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem BC_hsub {a b : Bool} (f g : BC.Hom a b) : f = g := by
  cases f
  cases g
  rfl

def BCfin : HasFiniteColimits BC where
  init := false
  fromInit _ := ⟨Or.inl rfl⟩
  fromInit_uniq _ := BC_hsub _ _
  coprod X Y :=
    { P := X || Y
      inl := ⟨by cases X <;> cases Y <;> decide⟩
      inr := ⟨by cases X <;> cases Y <;> decide⟩
      desc := fun {Z} u v => ⟨by
        have hu := u.down
        have hv := v.down
        revert hu hv
        cases X <;> cases Y <;> cases Z <;> decide⟩
      desc_inl := fun _ _ => BC_hsub _ _
      desc_inr := fun _ _ => BC_hsub _ _
      uniq := fun _ _ => BC_hsub _ _ }
  coeq := fun {_ Y} _ _ =>
    { Q := Y
      q := BC.id Y
      comm := BC_hsub _ _
      desc := fun h _ => h
      desc_q := fun _ _ => BC_hsub _ _
      uniq := fun _ => BC_hsub _ _ }

theorem BC_sub (Z : (IndCat BC).Obj) (z1 z2 : Z.1.obj false) : z1 = z2 := by
  obtain ⟨⟨_, w⟩, f1, f2, -⟩ := Z.2.2.1 ⟨false, z1⟩ ⟨false, z2⟩
  exact f1.2.symm.trans ((congrArg (fun f => Z.1.map f w) (BC_hsub f1.1 f2.1)).trans f2.2)

theorem BC_hs (Z : (IndCat BC).Obj) (u v : (IndCat BC).Hom ((yonedaInd BC).obj false) Z) :
    u = v :=
  yo_unique u v (BC_sub Z _ _)

theorem BC_hex (Z : (IndCat BC).Obj) :
    ∃ _ : (IndCat BC).Hom ((yonedaInd BC).obj false) Z, True := by
  obtain ⟨⟨c, z⟩, -⟩ := Z.2.1
  exact ⟨yo Z.1 (Z.1.map (BCfin.fromInit c) z), trivial⟩

def Fconst : LargeFunctor (IndCat BC) (IndCat BC) where
  obj _ := (yonedaInd BC).obj false
  map _ := (IndCat BC).id _
  map_id _ := rfl
  map_comp _ _ := rfl

theorem part5 : ∃ (C : SmallCat) (hC : HasFiniteColimits C) (c₀ c₁ : C.Obj)
       (F : LargeFunctor (IndCat C) (IndCat C)),
      (yonedaInd C).obj c₀ ≠ (yonedaInd C).obj c₁ ∧
      PreservesFilteredColimits F ∧
      PreservesFiniteColimits hC (compSL (yonedaInd C) F) := by
  refine ⟨BC, BCfin, false, true, Fconst, ?_, ?_, ?_⟩
  · intro h
    have hh : BC.Hom true false = BC.Hom true true :=
      congrArg (fun Z : (IndCat BC).Obj => Z.1.obj true) h
    have t : BC.Hom true false := cast hh.symm (BC.id true)
    rcases t.down with h1 | h1 <;> cases h1
  · intro I _ D L cocone _
    refine And.intro (fun _ => BC_hs _ _ _) (fun Z h _ => ?_)
    obtain ⟨u, -⟩ := BC_hex Z
    exact ⟨u, fun _ => BC_hs _ _ _, fun _ _ => BC_hs _ _ _⟩
  · refine ⟨fun Z => ?_, fun _ _ _ u _ => ⟨u, BC_hs _ _ _, BC_hs _ _ _, fun _ _ _ => BC_hs _ _ _⟩,
      fun _ _ _ h _ => ⟨h, BC_hs _ _ _, fun _ _ => BC_hs _ _ _⟩⟩
    obtain ⟨u, -⟩ := BC_hex Z
    exact ⟨u, fun _ => BC_hs _ _ _⟩

end OMA.mo_459374_proof

open OMA.mo_459374_proof in
theorem OMA.solution : type_of% @OMA.S_mo_459374.main :=
  ⟨fun C c => ⟨part1b C c, part1a C c⟩, part2, fun C I hI D => part3 C I hI D,
    fun _ hC _ F hfilt hpf => ⟨Rfun F hC hpf, part4 F hC hfilt hpf⟩, part5⟩

