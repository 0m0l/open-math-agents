import OMAStatements.S_mo_373097
import Mathlib

-- Problem: mo-373097
-- Upstream: https://mathoverflow.net/questions/373097
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_373097
namespace OMA.Aux_mo_373097
universe u
open MarkedHom
variable {A B C D E F G : MarkedSSet.{u}} {R : PointedEndofunctor.{u}}

lemma chain (f : MarkedHom C D) (g : MarkedHom B C) (h : MarkedHom A B) :
    comp f (comp g h) = comp (comp f g) h := rfl

lemma rigid (L : LaxMonoidalStruct R) (t : MarkedIso (markedTerm (R.obj markedUnit)))
    (X Y : MarkedSSet.{u}) :
    comp (prodComparison R X Y) (L.mu X Y) = MarkedHom.id _ := by
  obtain ⟨i, hi, _⟩ := t
  have uniq {W} (a : MarkedHom W (R.obj markedUnit)) :
      a = comp L.eps (markedTerm W) := by
    calc
      _ = comp (comp i (markedTerm _)) a := by rw [hi]; rfl
      _ = comp (comp i (markedTerm _)) (comp L.eps (markedTerm W)) := rfl
      _ = _ := by rw [hi]; rfl
  have fst : comp (R.map (markedFst X Y)) (L.mu X Y) = markedFst _ _ := by
    change comp (R.map (comp (markedRightUnitor X)
      (markedProdMap (MarkedHom.id X) (markedTerm Y)))) _ = _
    rw [R.map_comp, ← chain, L.mu_nat, R.map_id, uniq (R.map (markedTerm Y))]
    exact congrArg (fun f => comp f (markedProdMap (MarkedHom.id (R.obj X))
      (markedTerm (R.obj Y)))) (L.right_unit X)
  have snd : comp (R.map (markedSnd X Y)) (L.mu X Y) = markedSnd _ _ := by
    change comp (R.map (comp (markedLeftUnitor Y)
      (markedProdMap (markedTerm X) (MarkedHom.id Y)))) _ = _
    rw [R.map_comp, ← chain, L.mu_nat, R.map_id, uniq (R.map (markedTerm X))]
    exact congrArg (fun f => comp f (markedProdMap (markedTerm (R.obj X))
      (MarkedHom.id (R.obj Y)))) (L.left_unit Y)
  change markedPair (comp (R.map (markedFst X Y)) (L.mu X Y)) (comp (R.map (markedSnd X Y)) (L.mu X Y)) = _
  rw [fst, snd]
  rfl

def lift (L : LaxMonoidalStruct R) (f : MarkedHom (markedProd A B) C) :=
  comp (R.map f) (L.mu A B)

variable (L : LaxMonoidalStruct R)

lemma fusion (f : MarkedHom (markedProd A B) C) (g : MarkedHom D A)
    (h : MarkedHom E B) :
    comp (lift L f) (markedProdMap (R.map g) (R.map h)) =
    lift L (comp f (markedProdMap g h)) := by
  unfold lift
  rw [← chain, ← L.mu_nat, chain, ← R.map_comp]

lemma liftedAssoc (f : MarkedHom (markedProd A B) D)
    (g : MarkedHom (markedProd D C) E) (h : MarkedHom (markedProd B C) F)
    (i : MarkedHom (markedProd A F) G) (k : MarkedHom E G)
    (e : comp k (comp g (markedProdMap f (MarkedHom.id C))) =
      comp i (comp (markedProdMap (MarkedHom.id A) h) (markedAssoc A B C))) :
    comp (R.map k) (comp (lift L g) (markedProdMap (lift L f) (MarkedHom.id _))) =
    comp (lift L i) (comp (markedProdMap (MarkedHom.id _) (lift L h))
      (markedAssoc _ _ _)) := by
  let p := markedProdMap (L.mu A B) (MarkedHom.id (R.obj C))
  let q := comp (markedProdMap (MarkedHom.id (R.obj A)) (L.mu B C))
    (markedAssoc (R.obj A) (R.obj B) (R.obj C))
  have a := fusion L g f (MarkedHom.id C)
  have b := fusion L i (MarkedHom.id A) h
  rw [R.map_id] at a b
  change comp (R.map k) (comp (comp (lift L g) (markedProdMap (R.map f) (MarkedHom.id (R.obj C)))) p) =
    comp (comp (lift L i) (markedProdMap (MarkedHom.id (R.obj A)) (R.map h))) q
  rw [a, b]
  unfold lift
  rw [chain (R.map k), chain (R.map k), ← R.map_comp, e,
    chain i, R.map_comp _ (markedAssoc A B C), ← chain, ← chain, ← chain]
  exact congrArg (fun v => comp (R.map (comp i (markedProdMap (MarkedHom.id A) h))) v)
    (L.assoc A B C)

lemma liftedLeft (f : MarkedHom (markedProd A B) B) (a : MarkedHom markedUnit A)
    (e : comp f (markedProdMap a (MarkedHom.id B)) = markedLeftUnitor B) :
    comp (lift L f) (markedProdMap (comp (R.map a) L.eps) (MarkedHom.id _)) =
      markedLeftUnitor _ := by
  have t := fusion L f a (MarkedHom.id B)
  rw [R.map_id, e] at t
  exact (congrArg (fun v => comp v (markedProdMap L.eps (MarkedHom.id (R.obj B)))) t).trans
    (L.left_unit B)

lemma liftedRight (f : MarkedHom (markedProd A B) A) (a : MarkedHom markedUnit B)
    (e : comp f (markedProdMap (MarkedHom.id A) a) = markedRightUnitor A) :
    comp (lift L f) (markedProdMap (MarkedHom.id _) (comp (R.map a) L.eps)) =
      markedRightUnitor _ := by
  have t := fusion L f (MarkedHom.id A) a
  rw [R.map_id, e] at t
  exact (congrArg (fun v => comp v (markedProdMap (MarkedHom.id (R.obj A)) L.eps)) t).trans
    (L.right_unit A)

lemma liftedEta (f : MarkedHom (markedProd A B) C) :
    comp (lift L f) (markedProdMap (R.eta A) (R.eta B)) = comp (R.eta C) f := by
  unfold lift
  rw [← chain, L.mu_eta, R.eta_nat]

def join {S : PointedEndofunctor.{u}} (K : LaxMonoidalStruct S) :
    LaxMonoidalStruct (compPointed R S) where
  eps := comp (R.map K.eps) L.eps
  mu X Y := lift (R := R) L (K.mu X Y)
  mu_nat {X X' Y Y'} f g := by
    change comp (R.map (S.map (markedProdMap f g))) (lift L (K.mu X Y)) =
      comp (lift L (K.mu X' Y')) (markedProdMap (R.map (S.map f)) (R.map (S.map g)))
    rw [fusion, ← K.mu_nat]
    unfold lift
    rw [R.map_comp, chain]
  eps_eta := by
    change comp (R.map K.eps) L.eps = _
    rw [L.eps_eta, R.eta_nat, K.eps_eta]
    rfl
  mu_eta X Y := by
    change comp (comp (lift L (K.mu X Y)) (markedProdMap (R.eta (S.obj X))
      (R.eta (S.obj Y)))) (markedProdMap (S.eta X) (S.eta Y)) = _
    rw [liftedEta, ← chain, K.mu_eta]
    rfl
  assoc X Y Z := liftedAssoc L (K.mu X Y) (K.mu _ Z) (K.mu Y Z) (K.mu X _) (S.map (markedAssoc X Y Z)) (K.assoc X Y Z)
  left_unit X := by
    have t := liftedLeft L (comp (S.map (markedLeftUnitor X)) (K.mu markedUnit X)) K.eps (K.left_unit X)
    unfold lift at t
    rw [R.map_comp] at t
    exact t
  right_unit X := by
    have t := liftedRight L (comp (S.map (markedRightUnitor X)) (K.mu X markedUnit)) K.eps (K.right_unit X)
    unfold lift at t
    rw [R.map_comp] at t
    exact t

def liftedMonoid (M : MarkedMonoid.{u}) : MarkedMonoid.{u} where
  carrier := R.obj M.carrier
  mul := lift L M.mul
  one := comp (R.map M.one) L.eps
  mul_assoc := by
    have t := liftedAssoc L M.mul M.mul M.mul M.mul (MarkedHom.id _) M.mul_assoc
    rw [R.map_id] at t
    exact t
  one_mul := liftedLeft L M.mul M.one M.one_mul
  mul_one := liftedRight L M.mul M.one M.mul_one

variable (m : ∀ X Y, MarkedHom (markedProd (R.obj X) (R.obj Y)) (R.obj (markedProd X Y)))
  (inv : ∀ X Y, comp (prodComparison R X Y) (m X Y) = MarkedHom.id _)
  (rev : ∀ X Y, comp (m X Y) (prodComparison R X Y) = MarkedHom.id _)

include inv in
lemma proj1 (X Y) : comp (R.map (markedFst X Y)) (m X Y) = markedFst _ _ :=
  congrArg (fun v => comp (markedFst (R.obj X) (R.obj Y)) v) (inv X Y)

include inv in
lemma proj2 (X Y) : comp (R.map (markedSnd X Y)) (m X Y) = markedSnd _ _ :=
  congrArg (fun v => comp (markedSnd (R.obj X) (R.obj Y)) v) (inv X Y)

include rev in
lemma compare {a b : MarkedHom C (R.obj (markedProd A B))}
    (h : comp (R.map (markedFst A B)) a = comp (R.map (markedFst A B)) b)
    (k : comp (R.map (markedSnd A B)) a = comp (R.map (markedSnd A B)) b) : a = b := by
  have t : comp (prodComparison R A B) a = comp (prodComparison R A B) b := by
    change markedPair (comp (R.map (markedFst A B)) a) (comp (R.map (markedSnd A B)) a) = _
    rw [h, k]
    rfl
  have s := congrArg (fun v => comp (m A B) v) t
  change comp (m A B) (comp _ a) = comp (m A B) (comp _ b) at s
  rw [chain, chain (m A B), rev] at s
  exact s

include inv rev in
lemma coherent (X Y Z : MarkedSSet.{u}) :
    comp (R.map (markedAssoc X Y Z))
      (comp (m (markedProd X Y) Z) (markedProdMap (m X Y) (MarkedHom.id (R.obj Z)))) =
    comp (m X (markedProd Y Z))
      (comp (markedProdMap (MarkedHom.id (R.obj X)) (m Y Z))
        (markedAssoc (R.obj X) (R.obj Y) (R.obj Z))) := by
  let p := markedProdMap (m X Y) (MarkedHom.id (R.obj Z))
  let q := markedAssoc (R.obj X) (R.obj Y) (R.obj Z)
  apply compare m rev
  · rw [chain, ← R.map_comp, chain (R.map (markedFst X _)) (m X _), proj1 m inv]
    change comp (R.map (comp (markedFst X Y) (markedFst (markedProd X Y) Z)))
      (comp (m _ _) p) = _
    rw [R.map_comp, ← chain, chain (R.map (markedFst _ Z)), proj1 m inv]
    exact congrArg (fun v => comp v (markedFst (markedProd (R.obj X) (R.obj Y))
      (R.obj Z))) (proj1 m inv X Y)
  · rw [chain, ← R.map_comp, chain (R.map (markedSnd X _)) (m X _), proj2 m inv]
    change comp (R.map (comp (markedSnd X _) (markedAssoc X Y Z))) (comp (m _ _) p) =
      comp (m Y Z) (comp (markedSnd _ _) q)
    apply compare m rev
    · rw [chain, ← R.map_comp, chain (R.map (markedFst Y Z)) (m Y Z), proj1 m inv]
      change comp (R.map (comp (markedSnd X Y) (markedFst (markedProd X Y) Z)))
        (comp (m _ _) p) = _
      rw [R.map_comp, ← chain, chain (R.map (markedFst _ Z)), proj1 m inv]
      exact congrArg (fun v => comp v (markedFst (markedProd (R.obj X) (R.obj Y))
        (R.obj Z))) (proj2 m inv X Y)
    · rw [chain, ← R.map_comp, chain (R.map (markedSnd Y Z)) (m Y Z), proj2 m inv]
      exact congrArg (fun v => comp v p) (proj2 m inv (markedProd X Y) Z)

def canonical (inv : ∀ X Y, comp (prodComparison R X Y) (m X Y) = MarkedHom.id _)
    (rev : ∀ X Y, comp (m X Y) (prodComparison R X Y) = MarkedHom.id _) :
    LaxMonoidalStruct R where
  eps := R.eta _
  mu := m
  mu_nat {X X' Y Y'} f g := by
    apply compare m rev
    · rw [chain, ← R.map_comp, chain (R.map (markedFst X' Y')) (m X' Y'), proj1 m inv]
      change comp (R.map (comp f (markedFst X Y))) (m X Y) = _
      rw [R.map_comp, ← chain, proj1 m inv]
      rfl
    · rw [chain, ← R.map_comp, chain (R.map (markedSnd X' Y')) (m X' Y'), proj2 m inv]
      change comp (R.map (comp g (markedSnd X Y))) (m X Y) = _
      rw [R.map_comp, ← chain, proj2 m inv]
      rfl
  eps_eta := rfl
  mu_eta X Y := by
    apply compare m rev
    · rw [chain, proj1 m inv, R.eta_nat]
      rfl
    · rw [chain, proj2 m inv, R.eta_nat]
      rfl
  assoc := coherent m inv rev
  left_unit X := by
    unfold markedLeftUnitor
    rw [chain, proj2 m inv]
    rfl
  right_unit X := by
    unfold markedRightUnitor
    rw [chain, proj1 m inv]
    rfl

lemma uniqueLax (t : MarkedIso (markedTerm (R.obj markedUnit)))
    (h : ∀ X Y, MarkedIso (prodComparison R X Y)) :
    ∃ K : LaxMonoidalStruct R, ∀ J : LaxMonoidalStruct R,
      J.eps = K.eps ∧ ∀ X Y, J.mu X Y = K.mu X Y := by
  let v := fun X Y => Classical.choose (h X Y)
  have a := fun X Y => (Classical.choose_spec (h X Y)).2
  have b := fun X Y => (Classical.choose_spec (h X Y)).1
  refine ⟨canonical v a b, fun J => ⟨J.eps_eta, fun X Y => ?_⟩⟩
  calc
    _ = comp (comp (v X Y) (prodComparison R X Y)) (J.mu X Y) := by
      unfold v
      rw [b]
      rfl
    _ = _ := by rw [← chain, rigid J t]; rfl

def sharpLax : LaxMonoidalStruct sharpReplacement.{u} where
  eps := sharpReplacement.eta _
  mu _ _ := ⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  mu_nat _ _ := rfl
  eps_eta := rfl
  mu_eta _ _ := rfl
  assoc _ _ _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

lemma obstruction : ¬ MarkedIso (prodComparison doublePointed.{u} markedUnit markedUnit) := by
  rintro ⟨g, _, h⟩
  let X := doublePointed.{u}.obj markedUnit
  let p : (markedProd X X).base.obj 0 :=
    ((PUnit.unit, ULift.up true), (PUnit.unit, ULift.up false))
  have e := congrArg (fun f : MarkedHom (markedProd X X) (markedProd X X) =>
    f.hom.app 0 p) h
  have a := congrArg (fun z : (markedProd X X).base.obj 0 => z.1.2.down) e
  have b := congrArg (fun z : (markedProd X X).base.obj 0 => z.2.2.down) e
  have c : true = false := a.symm.trans b
  cases c

end OMA.Aux_mo_373097
open OMA.Aux_mo_373097

theorem OMA.solution : type_of% @OMA.S_mo_373097.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun _ => rigid, fun _ => uniqueLax,
    fun _ _ L K => ⟨join L K⟩⟩, ⟨?_, ?_⟩, ⟨?_, obstruction⟩⟩
  · intro X Y
    refine ⟨fun f => f.hom, fun g => ⟨g, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    rintro e ⟨x, rfl⟩
    rw [g.natural]
    exact Y.degen_marked _
  · intro X Y
    exact ⟨fun f => f.hom, fun g => ⟨g, fun _ _ => trivial⟩, fun _ => rfl, fun _ => rfl⟩
  · intro X Y
    refine ⟨⟨⟨fun _ p => p, fun _ _ => rfl⟩, ?_⟩, rfl, rfl⟩
    rintro e ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩
  · intro X Y
    exact ⟨⟨⟨fun _ p => p, fun _ _ => rfl⟩, fun _ _ => trivial⟩, rfl, rfl⟩
  · intro H R L hr
    have w (X Y) : H.W (L.mu X Y) := by
      apply H.w_two_of_three_left (H.w_prod (hr.2 X) (hr.2 Y))
      rw [L.mu_eta]
      exact hr.2 _
    refine ⟨w, fun t X Y => H.w_two_of_three_left (w X Y) ?_⟩
    rw [rigid L t]
    exact H.w_id _
  · intro R L M
    refine ⟨liftedMonoid L M, rfl, rfl, ?_, ?_⟩
    · exact (liftedEta L M.mul).symm
    · change MarkedHom.comp (R.eta _) M.one = MarkedHom.comp (R.map M.one) L.eps
      rw [L.eps_eta, R.eta_nat]
  · exact ⟨sharpLax, fun X Y => ⟨prodComparison sharpReplacement X Y, rfl, rfl⟩,
      fun _ _ => trivial, fun _ => ⟨MarkedHom.id _, rfl, rfl⟩⟩
