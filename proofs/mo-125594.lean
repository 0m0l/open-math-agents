import OMAStatements.S_mo_125594
import Mathlib

-- Problem: mo-125594
-- Upstream: https://mathoverflow.net/questions/125594
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_125594
open OMA.S_mo_125594
variable {D : SmallCat} {C : InternalCat D}

lemma tr {A : Type} {F : A → Type} {a b : A} (h : a = b) (x : F a) :
    HEq (h ▸ x : F b) x := by cases h; rfl

lemma mc (P : Presheaf (totalCat C)) {d e : D.Obj} {a b : C.Obj0 d} {c k : C.Obj0 e}
    (f : TotalHom C ⟨d,a⟩ ⟨e,c⟩) (g : TotalHom C ⟨d,b⟩ ⟨e,k⟩)
    {x : P.val ⟨e,c⟩} {y : P.val ⟨e,k⟩}
    (hb : f.base = g.base) (hf : f.fib = g.fib) (hc : c = k) (hx : HEq x y) :
    HEq (P.map f x) (P.map g y) := by
  have ha : a = b := f.dom_eq.symm.trans ((congrArg C.dom hf).trans g.dom_eq)
  cases ha
  cases hc
  cases eq_of_heq hx
  cases f
  cases g
  cases hb
  cases hf
  rfl

lemma leftId {d : D.Obj} (m : C.Mor1 d) (a : C.Obj0 d) (h : C.cod (C.idMor a) = C.dom m) :
    C.compMor (C.idMor a) m h = m := by
  cases (C.cod_idMor a).symm.trans h |>.symm
  exact C.idMor_compMor m

lemma rightId {d : D.Obj} (m : C.Mor1 d) (a : C.Obj0 d) (h : C.cod m = C.dom (C.idMor a)) :
    C.compMor m (C.idMor a) h = m := by
  have ha := h.trans (C.dom_idMor a)
  subst a
  exact C.compMor_idMor m

def inside (P : Presheaf (totalCat C)) : InternalPresheaf C where
  val d c := P.val ⟨d,c⟩
  resBase {_ _} u {_} x := P.map (cartesianLift C u _) x
  resVert m x := P.map (verticalMor C m) x
  resBase_id := by
    intro d c x
    apply eq_of_heq
    refine (tr (F := fun a => P.val ⟨d,a⟩) _ _).trans ?_
    exact (mc P (cartesianLift C (D.id d) c) ((totalCat C).id ⟨d,c⟩) rfl (congrArg C.idMor (C.actObj_id c)) rfl (HEq.rfl : HEq x x)).trans (heq_of_eq (P.map_id x))
  resBase_comp := by
    intro d e k u v c x
    erw [← P.map_comp]
    apply eq_of_heq
    refine (tr (F := fun a => P.val ⟨d,a⟩) _ _).trans (mc P _ _ rfl ?_ rfl HEq.rfl)
    simp only [totalCat, cartesianLift, C.actMor_idMor, leftId, C.actObj_comp]
  resVert_id := by
    intro d c x
    apply eq_of_heq
    refine (tr (F := fun a => P.val ⟨d,a⟩) _ _).trans ?_
    exact (mc P (verticalMor C (C.idMor c)) ((totalCat C).id ⟨d,c⟩) rfl rfl
      (C.cod_idMor c) (tr (F := fun a => P.val ⟨d,a⟩) _ x)).trans (heq_of_eq (P.map_id x))
  resVert_comp := by
    intro d m n h x
    let g : TotalHom C ⟨d,C.cod m⟩ ⟨d,C.cod n⟩ := ⟨D.id d,n,h.symm,(C.actObj_id _).symm⟩
    have hg : (h.symm ▸ P.map (verticalMor C n) x : P.val ⟨d,C.cod m⟩) = P.map g x :=
      eq_of_heq ((tr (F := fun a => P.val ⟨d,a⟩) _ _).trans
        (mc P (verticalMor C n) g rfl rfl rfl HEq.rfl))
    erw [hg, ← P.map_comp]
    apply eq_of_heq
    refine (tr (F := fun a => P.val ⟨d,a⟩) _ _).trans (mc P _ _ (D.id_comp _).symm ?_
      (C.cod_compMor m n h) (tr (F := fun a => P.val ⟨d,a⟩) _ x))
    simp only [totalCat, verticalMor, g, C.actMor_id]
  resBase_resVert := by
    intro d e u m x
    erw [← P.map_comp]
    apply eq_of_heq
    refine (tr (F := fun a => P.val ⟨d,a⟩) _ _).trans ?_
    have aux := tr (F := fun a => P.val ⟨d,a⟩) (C.cod_actMor u m).symm
      (P.map (cartesianLift C u (C.cod m)) x)
    let g : TotalHom C ⟨d,C.cod (C.actMor u m)⟩ ⟨e,C.cod m⟩ :=
      ⟨u,C.idMor _,C.dom_idMor _,(C.cod_idMor _).trans (C.cod_actMor u m)⟩
    have hg := eq_of_heq (aux.trans (mc P (cartesianLift C u (C.cod m)) g rfl
      (congrArg C.idMor (C.cod_actMor u m).symm) rfl HEq.rfl))
    erw [hg, ← P.map_comp]
    refine mc P _ _ ((D.id_comp u).trans (D.comp_id u).symm) ?_ rfl HEq.rfl
    simp only [totalCat, verticalMor, cartesianLift, g, C.actMor_id, rightId, leftId]

variable (Q : InternalPresheaf C)

lemma bc {d e : D.Obj} (u : D.Hom d e) {a b : C.Obj0 e}
    {x : Q.val e a} {y : Q.val e b} (h : a = b) (hx : HEq x y) :
    HEq (Q.resBase u x) (Q.resBase u y) := by
  cases h
  cases eq_of_heq hx
  rfl

def act {a b : (totalCat C).Obj} (f : (totalCat C).Hom a b) (x : Q.val b.1 b.2) :
    Q.val a.1 a.2 := f.dom_eq ▸ Q.resVert f.fib (f.cod_eq.symm ▸ Q.resBase f.base x)

lemma actH {a b : (totalCat C).Obj} (f : (totalCat C).Hom a b) (x : Q.val b.1 b.2) :
    HEq (act Q f x) (Q.resVert f.fib (f.cod_eq.symm ▸ Q.resBase f.base x)) :=
  tr (F := Q.val a.1) f.dom_eq _

lemma bid {d : D.Obj} {c : C.Obj0 d} (x : Q.val d c) :
    HEq (Q.resBase (D.id d) x) x :=
  (tr (F := Q.val d) (C.actObj_id c) _).symm.trans (heq_of_eq (Q.resBase_id x))

lemma vid {d : D.Obj} (c : C.Obj0 d) (x : Q.val d c) (y : Q.val d (C.cod (C.idMor c)))
    (h : HEq x y) : HEq (Q.resVert (C.idMor c) y) x := by
  have hy := eq_of_heq (h.symm.trans (tr (F := Q.val d) (C.cod_idMor c).symm x).symm)
  subst y
  exact (tr (F := Q.val d) (C.dom_idMor c) _).symm.trans (heq_of_eq (Q.resVert_id c x))

def outside : Presheaf (totalCat C) where
  val a := Q.val a.1 a.2
  map := act Q
  map_id := by
    intro a x
    apply eq_of_heq
    refine (actH Q _ _).trans (vid Q a.2 x _ ?_)
    exact (bid Q x).symm.trans (tr (F := Q.val a.1) _ _).symm
  map_comp := by
    intro a b c f g x
    let h : C.cod f.fib = C.dom (C.actMor f.base g.fib) := by
      rw [f.cod_eq,C.dom_actMor,g.dom_eq]
    let y : Q.val b.1 (C.cod g.fib) := g.cod_eq.symm ▸ Q.resBase g.base x
    let z : Q.val a.1 (C.cod (C.actMor f.base g.fib)) :=
      (C.cod_actMor f.base g.fib).symm ▸ Q.resBase f.base y
    have hz : HEq z (Q.resBase (D.comp f.base g.base) x) := by
      refine (tr (F := Q.val a.1) (C.cod_actMor f.base g.fib).symm _).trans ?_
      refine (bc Q f.base g.cod_eq (tr (F := Q.val b.1) g.cod_eq.symm (Q.resBase g.base x))).trans ?_
      exact (heq_of_eq (Q.resBase_comp f.base g.base x).symm).trans
        (tr (F := Q.val a.1) _ _)
    have hw : HEq (Q.resVert (C.actMor f.base g.fib) z) (Q.resBase f.base (act Q g x)) := by
      refine (tr (F := Q.val a.1) (C.dom_actMor f.base g.fib) _).symm.trans ?_
      exact (heq_of_eq (Q.resBase_resVert f.base g.fib y)).trans
        (bc Q f.base g.dom_eq (actH Q g x).symm)
    apply eq_of_heq
    refine (actH Q _ _).trans (HEq.trans ?_ (actH Q f _).symm)
    have hv := (tr (F := Q.val a.1) (C.dom_compMor _ _ h) _).symm.trans
      (heq_of_eq (Q.resVert_comp _ _ h z))
    refine HEq.trans (heq_of_eq ?_) (hv.trans (heq_of_eq ?_))
    · apply congrArg (Q.resVert (C.compMor _ _ h))
      exact eq_of_heq ((tr (F := Q.val a.1) _ _).trans
        (hz.symm.trans (tr (F := Q.val a.1) _ _).symm))
    · apply congrArg (Q.resVert f.fib)
      exact eq_of_heq ((tr (F := Q.val a.1) _ _).trans
        (hw.trans (tr (F := Q.val a.1) _ _).symm))

lemma roundQ : inside (outside Q) = Q := by
  have hb : @(inside (outside Q)).resBase = @Q.resBase := by
    funext d e u c x
    apply eq_of_heq
    refine (actH Q (cartesianLift C u c) x).trans (vid Q _ _ _ ?_)
    exact (tr (F := Q.val d) _ _).symm
  have hv : @(inside (outside Q)).resVert = @Q.resVert := by
    funext d m x
    apply eq_of_heq
    refine (actH Q (verticalMor C m) x).trans (heq_of_eq ?_)
    apply congrArg (Q.resVert m)
    exact eq_of_heq ((tr (F := Q.val d) _ _).trans (bid Q x))
  cases Q
  unfold inside outside at *
  dsimp only at *
  congr 1

lemma roundP (P : Presheaf (totalCat C)) : outside (inside P) = P := by
  have hm : @(outside (inside P)).map = @P.map := by
    funext a b f x
    let v : TotalHom C a ⟨a.1,C.actObj f.base b.2⟩ :=
      ⟨D.id a.1,f.fib,f.dom_eq,f.cod_eq.trans (C.actObj_id _).symm⟩
    let k := cartesianLift C f.base b.2
    apply eq_of_heq
    refine (actH (inside P) f x).trans ?_
    refine HEq.trans (mc P (verticalMor C f.fib) v rfl rfl f.cod_eq
      (tr (F := fun t => P.val ⟨a.1,t⟩) f.cod_eq.symm (P.map k x))) ?_
    refine (heq_of_eq (P.map_comp v k x).symm).trans (mc P _ f (D.id_comp _) ?_ rfl HEq.rfl)
    simp only [totalCat,v,k,cartesianLift,C.actMor_id,rightId]
  cases P
  unfold outside inside at *
  dsimp only at *
  congr 1

lemma liftCover (K : GrothendieckTopology D) (J : GrothendieckTopology (totalCat C))
    (h : HasCoveringLifting C K J) (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d)
    (hs : K.covers d S) : J.covers ⟨d,c⟩ (projPullbackSieve C c S) := by
  obtain ⟨R,hr,sub⟩ := h d c S hs
  apply J.transitive R _ hr
  intro a f hf
  have he : (projPullbackSieve C c S).pullback f = Sieve.top _ a := by
    have extS : ∀ A B : Sieve (totalCat C) a, (∀ {x} (g : (totalCat C).Hom x a),
        A.mem g ↔ B.mem g) → A = B := by
      rintro ⟨m,_⟩ ⟨n,_⟩ hm
      have eq : @m = @n := by funext x g; exact propext (hm g)
      cases eq
      rfl
    apply extS
    intro x g
    exact ⟨fun _ => trivial, fun _ => S.downward g.base f.base (sub f hf)⟩
  rw [he]
  exact J.top_mem a

end OMA.Aux_mo_125594

open OMA.S_mo_125594 OMA.Aux_mo_125594

theorem OMA.solution : type_of% @OMA.S_mo_125594.main := by
  intro D K C J h
  refine ⟨liftCover K J h, ?_, ?_, inside, outside, roundP, roundQ, ?_⟩
  · intro d e u c R hr
    exact J.pullback_stable R _ hr
  · intro d m R hr
    exact J.pullback_stable R _ hr
  · intro P
    conv => lhs; rw [← roundP P]
    constructor
    · intro hp
      constructor
      · intro d c S hs
        exact hp ⟨d,c⟩ _ (liftCover K J h d c S hs)
      · intro d c R hr
        exact hp ⟨d,c⟩ R hr
    · intro hp a R hr
      exact hp.2 a.1 a.2 R hr
