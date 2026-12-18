import OMAStatements.S_mo_344061
import Mathlib

-- Problem: mo-344061
-- Upstream: https://mathoverflow.net/questions/344061
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_344061
open OMA.S_mo_344061
variable {C : SmallCat} {F : Diagram C} {P Q : Presheaf C}

def mk (P : Presheaf C) (F : Diagram C) {c : C.Obj} (p : P.obj c) (x : F.obj c) :
    Tensor P F := Quot.mk _ ⟨c,p,x⟩

lemma step {d c : C.Obj} (f : C.Hom d c) (p : P.obj c) (x : F.obj d) :
    mk P F (P.map f p) x = mk P F p (F.map f x) :=
  Quot.sound (TensorStep.mk f p x)

def rel (P : Presheaf C) (F : Diagram C) (a b : Σ c, P.obj c × F.obj c) :=
  ∃ (d : C.Obj) (z : F.obj d) (f : C.Hom d a.1) (g : C.Hom d b.1),
    F.map f z = a.2.2 ∧ F.map g z = b.2.2 ∧ P.map f a.2.1 = P.map g b.2.1

lemma common (H : IsFlat F) {a b c : C.Obj} {x : F.obj a} {y : F.obj b}
    (f : C.Hom a c) (g : C.Hom b c) (e : F.map f x = F.map g y) :
    ∃ (d : C.Obj) (z : F.obj d) (i : C.Hom d a) (j : C.Hom d b),
      F.map i z = x ∧ F.map j z = y ∧ C.comp f i = C.comp g j := by
  obtain ⟨_,w,u,v,rfl,rfl⟩ := H.span x y
  obtain ⟨d,z,k,h,t⟩ := H.equalizer w (C.comp f u) (C.comp g v)
    (by rwa [F.map_comp,F.map_comp])
  exact ⟨d,z,C.comp u k,C.comp v k,by rw [F.map_comp,h],by rw [F.map_comp,h],
    by rwa [C.comp_assoc,C.comp_assoc] at t⟩

lemma refineEq (H : IsFlat F) {a b : C.Obj} {p : P.obj a} {q : P.obj b}
    {x : F.obj a} {y : F.obj b} (e : mk P F p x = mk P F q y) :
    ∃ (d : C.Obj) (z : F.obj d) (f : C.Hom d a) (g : C.Hom d b),
      F.map f z = x ∧ F.map g z = y ∧ P.map f p = P.map g q := by
  let s : Setoid (Σ c, P.obj c × F.obj c) := {
    r := rel P F
    iseqv := by
      constructor
      · intro A
        exact ⟨_,A.2.2,C.id _,C.id _,F.map_id _,F.map_id _,rfl⟩
      · rintro A B ⟨d,z,f,g,h,k,t⟩
        exact ⟨d,z,g,f,k,h,t.symm⟩
      · rintro A B D ⟨_,_,f,g,h,k,t⟩ ⟨_,_,u,v,l,m,n⟩
        obtain ⟨d,z,i,j,r,w,o⟩ := common H g u (k.trans l.symm)
        refine ⟨d,z,C.comp f i,C.comp v j,by rw [F.map_comp,r,h],
          by rw [F.map_comp,w,m],?_⟩
        rw [P.map_comp,P.map_comp,t,← n,← P.map_comp,← P.map_comp,o] }
  let L : Tensor P F → Quotient s := Quot.lift (Quotient.mk s) (by
    intro A B h
    cases h with
    | mk f r z =>
      apply Quotient.sound
      exact show rel P F _ _ from ⟨_,z,C.id _,f,F.map_id _,rfl,P.map_id _⟩)
  exact @Quotient.exact _ s ⟨a,p,x⟩ ⟨b,q,y⟩ (congrArg L e)

lemma eventual (H : IsFlat F) {a : C.Obj} {p q : P.obj a} {x : F.obj a}
    (e : mk P F p x = mk P F q x) :
    ∃ (d : C.Obj) (z : F.obj d) (f : C.Hom d a),
      F.map f z = x ∧ P.map f p = P.map f q := by
  obtain ⟨_,w,f,g,h,k,t⟩ := refineEq H e
  obtain ⟨d,z,i,r,s⟩ := H.equalizer w f g (h.trans k.symm)
  exact ⟨d,z,C.comp f i,by rw [F.map_comp,r,h],
    by rw [P.map_comp,t,← P.map_comp,s]⟩

lemma mono (H : IsFlat F) (α : PShHom P Q) (h : ∀ c, IsInjective (α.app c)) :
    IsInjective (tensorMap α F) := by
  rintro ⟨⟨a,p,x⟩⟩ ⟨⟨b,q,y⟩⟩ e
  change mk Q F (α.app a p) x = mk Q F (α.app b q) y at e
  obtain ⟨d,z,f,g,rfl,rfl,t⟩ := refineEq H e
  have l := h d (P.map f p) (P.map g q) (by rwa [α.nat,α.nat])
  exact (step f p z).symm.trans ((congrArg (fun r => mk P F r z) l).trans (step g q z))

lemma products (H : IsFlat F) (P Q : Presheaf C) : IsBijective (prodComparison P Q F) := by
  constructor
  · rintro ⟨⟨a,⟨p,q⟩,x⟩⟩ ⟨⟨b,⟨r,s⟩,y⟩⟩ e
    obtain ⟨d,z,f,g,rfl,rfl⟩ := H.span x y
    have ep : mk P F p (F.map f z) = mk P F r (F.map g z) := congrArg Prod.fst e
    have eq : mk Q F q (F.map f z) = mk Q F s (F.map g z) := congrArg Prod.snd e
    obtain ⟨_,w,i,rfl,t⟩ := eventual H ((step f p z).trans (ep.trans (step g r z).symm))
    rw [← step,← step,← step,← step] at eq
    obtain ⟨_,u,j,rfl,l⟩ := eventual H eq
    change mk (prodPresheaf P Q) F (p,q) _ = mk (prodPresheaf P Q) F (r,s) _
    erw [← step,← step,← step,← step,← step,← step]
    exact congrArg (fun v => mk (prodPresheaf P Q) F v u)
      (Prod.ext (congrArg (P.map j) t) l)
  · rintro ⟨⟨⟨a,p,x⟩⟩,⟨⟨b,q,y⟩⟩⟩
    obtain ⟨d,z,f,g,rfl,rfl⟩ := H.span x y
    exact ⟨mk (prodPresheaf P Q) F (P.map f p,Q.map g q) z,
      Prod.ext (step f p z) (step g q z)⟩

lemma evalBij (F : Diagram C) (c : C.Obj) : IsBijective (yonedaEval c F) := by
  let inv := fun x : F.obj c => mk (yoneda C c) F (C.id c) x
  have h : ∀ q, inv (yonedaEval c F q) = q := by
    rintro ⟨⟨d,f,x⟩⟩
    have e := (step (P := yoneda C c) f (C.id c) x).symm
    change _ = mk (yoneda C c) F (C.comp (C.id c) f) x at e
    erw [C.id_comp] at e
    exact e
  exact ⟨fun x y e => (h x).symm.trans ((congrArg inv e).trans (h y)),
    fun x => ⟨inv x,F.map_id x⟩⟩

lemma sieveInj (H : IsFlat F) {c : C.Obj} (R : Sieve C c) :
    IsInjective (sieveColimMap R F) :=
  fun x y e => mono H (sieveIncl R) (fun _ _ _ h => Subtype.ext h) x y
    ((evalBij F c).1 _ _ e)

lemma colim {c : C.Obj} (R : Sieve C c) (H : IsFlat F) :
    IsColimitingOverSieve R F ↔ IsBijective (sieveColimMap R F) := by
  constructor
  · intro h
    let T := Tensor (sievePresheaf R) F
    obtain ⟨k,hk,_⟩ := h T (fun f hf x => mk (sievePresheaf R) F ⟨f,hf⟩ x)
      (fun f hf g x => step (P := sievePresheaf R) g ⟨f,hf⟩ x)
    obtain ⟨l,_,hl⟩ := h (F.obj c) (fun f _ x => F.map f x)
      (fun f _ g x => F.map_comp f g x)
    have t := hl (fun y => sieveColimMap R F (k y)) (by
      intro d f hf x
      rw [hk f hf]
      rfl)
    have u := hl id (fun _ _ _ => rfl)
    exact ⟨sieveInj H R,fun y => ⟨k y,congrFun (t.trans u.symm) y⟩⟩
  · intro h Z φ hφ
    let L : Tensor (sievePresheaf R) F → Z := Quot.lift
      (fun a => φ a.2.1.val a.2.1.property a.2.2) (by
        intro a b e
        cases e with
        | mk g p x => exact hφ p.val p.property g x)
    choose k hk using h.2
    have t (q) : k (sieveColimMap R F q) = q := h.1 _ _ (hk _)
    refine ⟨fun y => L (k y),?_,?_⟩
    · intro d f hf x
      exact congrArg L (t (mk (sievePresheaf R) F ⟨f,hf⟩ x))
    · intro ψ hψ
      have u : ∀ q, ψ (sieveColimMap R F q) = L q := by
        rintro ⟨⟨d,f,x⟩⟩
        exact hψ f.val f.property x
      funext y
      exact (congrArg ψ (hk y)).symm.trans (u (k y))

lemma cont (J : GrothendieckTopology C) (H : IsFlat F) :
    IsContinuous J F ↔ ∀ c R, J.covers c R → IsBijective (sieveColimMap R F) := by
  constructor
  · intro h c R hr
    refine ⟨sieveInj H R,fun y => ?_⟩
    obtain ⟨d,f,hf,x,e⟩ := h c R hr y
    exact ⟨mk (sievePresheaf R) F ⟨f,hf⟩ x,e⟩
  · intro h c R hr y
    obtain ⟨⟨⟨d,f,x⟩⟩,e⟩ := (h c R hr).2 y
    exact ⟨d,f.val,f.property,x,e⟩

def disc : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨g.down.trans f.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

def topol : GrothendieckTopology disc where
  covers c R := c = false → R.mem (disc.id c)
  max_cover _ _ := trivial
  pullback_stable := by
    intro c d R g h e
    have t : d = c := g.down
    subst c
    exact R.closed _ g (h e) |> fun u => by
      change R.mem (disc.comp g (disc.id d))
      rwa [disc.comp_id,← disc.id_comp g]
  transitive := by
    intro c R S h k e
    have t : S.mem (disc.comp (disc.id c) (disc.id c)) := k _ (h e) e
    rwa [disc.id_comp] at t

def point (b : disc.Obj) : Diagram disc where
  obj c := disc.Hom b c
  map f x := disc.comp f x
  map_id x := disc.id_comp x
  map_comp f g x := disc.comp_assoc f g x

lemma flatPoint (b : disc.Obj) : IsFlat (point b) where
  inhabited := ⟨b,disc.id b,trivial⟩
  span x y := ⟨b,disc.id b,x,y,disc.comp_id x,disc.comp_id y⟩
  equalizer x _ _ h := ⟨b,disc.id b,x,disc.comp_id x,h⟩

end OMA.Aux_mo_344061

open OMA.S_mo_344061 OMA.Aux_mo_344061

theorem OMA.solution : type_of% @OMA.S_mo_344061.main := by
  refine ⟨?_,fun _ _ H _ R => sieveInj H R,?_,?_⟩
  · intro C F H
    refine ⟨evalBij F,?_,products H,?_⟩
    · obtain ⟨c,x,_⟩ := H.inhabited
      refine ⟨mk (terminalPresheaf C) F PUnit.unit x,?_⟩
      rintro ⟨⟨d,p,y⟩⟩
      obtain ⟨_,z,f,g,rfl,rfl⟩ := H.span y x
      exact (step (P := terminalPresheaf C) f p z).symm.trans
        (step (P := terminalPresheaf C) g PUnit.unit z)
    · intro P Q α β
      refine ⟨mono H _ (fun _ _ _ e => Subtype.ext e),?_⟩
      intro q
      constructor
      · induction q using Quot.inductionOn with
        | h a =>
          obtain ⟨c,p,x⟩ := a
          intro e
          change mk Q F (α.app c p) x = mk Q F (β.app c p) x at e
          obtain ⟨d,z,f,rfl,t⟩ := eventual H e
          exact ⟨mk (eqPresheaf α β) F ⟨P.map f p,by rwa [α.nat,β.nat]⟩ z,step f p z⟩
      · rintro ⟨⟨⟨d,p,x⟩⟩,rfl⟩
        exact congrArg (fun v => mk Q F v x) p.property
  · intro C J F H
    refine ⟨(cont J H).trans ?_,(cont J H).trans ?_,cont J H⟩
    · exact forall_congr' fun _ => forall_congr' fun R =>
        forall_congr' fun _ => (colim R H).symm
    · refine forall_congr' fun c => forall_congr' fun R => forall_congr' fun _ => ?_
      constructor
      · intro h
        refine ⟨mono H _ (fun _ _ _ e => Subtype.ext e),fun q => ?_⟩
        obtain ⟨x,hx⟩ := h.2 (yonedaEval c F q)
        exact ⟨x,(evalBij F c).1 _ _ hx⟩
      · intro h
        refine ⟨sieveInj H R,fun y => ?_⟩
        obtain ⟨q,rfl⟩ := (evalBij F c).2 y
        obtain ⟨x,rfl⟩ := h.2 q
        exact ⟨x,rfl⟩
  · refine ⟨disc,topol,point false,point true,flatPoint _,?_,flatPoint _,?_⟩
    · intro c R h y
      exact ⟨c,disc.id c,h y.down.symm,y,(point false).map_id y⟩
    · intro h
      let R : Sieve disc true := { mem := fun _ => False, closed := fun _ _ e => e }
      obtain ⟨_,_,e,_⟩ := h true R (fun t => Bool.noConfusion t) (disc.id true)
      exact e
