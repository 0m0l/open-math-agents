import OMAStatements.S_mo_386981
import Mathlib

open OMA.S_mo_386981

namespace OMA.P_mo_386981
universe u
variable (C : FinProdCat.{u})
lemma proj_tuple {X A : C.Obj} (n : Nat) (fs : Fin n → C.Hom X A) (i : Fin n) :
    C.comp (C.proj A n i) (C.tuple A n fs) = fs i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact C.fst_pair _ _
    · change C.comp (C.comp (C.proj A n j) (C.snd A (C.pow A n))) (C.pair _ _) = _
      rw [C.assoc, C.snd_pair]
      exact ih _ j
lemma power_ext {X A : C.Obj} (n : Nat) (f g : C.Hom X (C.pow A n))
    (h : ∀ i, C.comp (C.proj A n i) f = C.comp (C.proj A n i) g) : f = g := by
  induction n with
  | zero => exact (C.toTerm_unique f).trans (C.toTerm_unique g).symm
  | succ n ih =>
    have h1 := h 0
    change C.comp (C.fst A (C.pow A n)) f = C.comp (C.fst A (C.pow A n)) g at h1
    have h2 : C.comp (C.snd A (C.pow A n)) f = C.comp (C.snd A (C.pow A n)) g := by
      apply ih
      intro i
      have hh := h i.succ
      change C.comp (C.comp (C.proj A n i) (C.snd A (C.pow A n))) f =
        C.comp (C.comp (C.proj A n i) (C.snd A (C.pow A n))) g at hh
      exact (C.assoc _ _ _).symm.trans (hh.trans (C.assoc _ _ _))
    exact (C.pair_unique f h1 h2).trans (C.pair_unique g rfl rfl).symm
lemma tuple_comp {X Y A : C.Obj} (n : Nat) (fs : Fin n → C.Hom Y A) (h : C.Hom X Y) :
    C.comp (C.tuple A n fs) h = C.tuple A n (fun i => C.comp (fs i) h) := by
  apply power_ext C n
  intro i
  rw [← C.assoc, proj_tuple, proj_tuple]
lemma powMap_tuple {X A B : C.Obj} (h : C.Hom A B) (n : Nat) (fs : Fin n → C.Hom X A) :
    C.comp (C.powMap h n) (C.tuple A n fs) = C.tuple B n (fun i => C.comp h (fs i)) := by
  unfold FinProdCat.powMap
  rw [tuple_comp]
  congr 1
  funext i
  rw [C.assoc, proj_tuple]
lemma eval_natural {L : Signature} {A B : Alg C L} (h : AlgHom A B) (n : Nat) (t : Term L n) :
    C.comp h.toHom (evalTerm A n t) = C.comp (evalTerm B n t) (C.powMap h.toHom n) := by
  induction t with
  | var i => exact (proj_tuple C n (fun j => C.comp h.toHom (C.proj A.carrier n j)) i).symm
  | op f args ih =>
    simp only [evalTerm, ← C.assoc, h.comm, C.assoc, powMap_tuple, tuple_comp, ih]
lemma eval_subst {L : Signature} (A : Alg C L) (n m : Nat) (σ : Fin n → Term L m) (t : Term L n) :
    evalTerm A m (Term.subst σ t) = C.comp (evalTerm A n t) (C.tuple A.carrier n (fun i => evalTerm A m (σ i))) := by
  induction t with
  | var i => exact (proj_tuple C n (fun j => evalTerm A m (σ j)) i).symm
  | op f args ih => simp only [Term.subst, evalTerm, C.assoc, tuple_comp, ih]
lemma hsp (L : Signature) (E : Identity L → Prop) : IsHSPClosed C L (Mod C L E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B h he ha e hee
    apply he e.n
    rw [← eval_natural, ← eval_natural, ha e hee]
  · intro A B h hm hb e hee
    apply hm
    rw [eval_natural, eval_natural, hb e hee]
  · intro e he
    exact (C.toTerm_unique _).trans (C.toTerm_unique _).symm
  · intro A B ha hb e he
    let f : AlgHom (prodAlg A B) A := ⟨C.fst _ _, fun _ => C.fst_pair _ _⟩
    let g : AlgHom (prodAlg A B) B := ⟨C.snd _ _, fun _ => C.snd_pair _ _⟩
    change evalTerm (prodAlg A B) e.n e.lhs = evalTerm (prodAlg A B) e.n e.rhs
    have h1 : C.comp f.toHom (evalTerm (prodAlg A B) e.n e.lhs) =
        C.comp f.toHom (evalTerm (prodAlg A B) e.n e.rhs) := by
      rw [eval_natural, eval_natural, ha e he]
    have h2 : C.comp g.toHom (evalTerm (prodAlg A B) e.n e.lhs) =
        C.comp g.toHom (evalTerm (prodAlg A B) e.n e.rhs) := by
      rw [eval_natural, eval_natural, hb e he]
    exact (C.pair_unique _ h1 h2).trans (C.pair_unique _ rfl rfl).symm
lemma eqclosed (L : Signature) (K : Alg C L → Prop) : EqClosed (Th C L K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n t A ha; rfl
  · intro n s t h A ha; exact (h A ha).symm
  · intro n s t w h j A ha; exact (h A ha).trans (j A ha)
  · intro n f a b h A ha
    change C.comp (A.interp f) (C.tuple _ _ _) = C.comp (A.interp f) (C.tuple _ _ _)
    have hh : (fun i => evalTerm A n (a i)) = fun i => evalTerm A n (b i) := funext (fun i => h i A ha)
    rw [hh]
  · intro n m s t σ h A ha
    change evalTerm A m (Term.subst σ s) = evalTerm A m (Term.subst σ t)
    rw [eval_subst, eval_subst, h A ha]
def indTop (X : Type) : TopSpace where
  Carrier := X
  IsOpen U := ∀ x y, U x → U y
  isOpen_univ := by intros; trivial
  isOpen_inter U V h j x y hxy := ⟨h x y hxy.1, j x y hxy.2⟩
  isOpen_sUnion S h x y := fun ⟨U, hu, hx⟩ => ⟨U, hu, h U hu x y hx⟩
lemma open_const (X : TopSpace) (U : X.Carrier → Prop) (h : ∀ x y, U x → U y) : X.IsOpen U := by
  have he : U = (fun x => ∃ V, (V = (fun _ => True) ∧ ∃ y, U y) ∧ V x) := by
    funext x
    apply propext
    exact ⟨fun hx => ⟨_, ⟨rfl, x, hx⟩, trivial⟩, fun ⟨_, ⟨_, y, hy⟩, _⟩ => h y x hy⟩
  rw [he]
  exact X.isOpen_sUnion _ (fun _ hv => hv.1.symm ▸ X.isOpen_univ)
def powerEquiv (X : TopSpace) : (n : Nat) → setCat.pow X.Carrier n ≃ (topCat.pow X n).Carrier
  | 0 => Equiv.refl _
  | n+1 => Equiv.prodCongr (Equiv.refl _) (powerEquiv X n)
lemma power_proj (X : TopSpace) (n : Nat) (i : Fin n) (p : setCat.pow X.Carrier n) :
    (topCat.proj X n i).toFun ((powerEquiv X n).toFun p) = setCat.proj X.Carrier n i p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j p.2
lemma power_tuple (X Y : TopSpace) (n : Nat) (fs : Fin n → ContMap Y X) (p : Y.Carrier) :
    (topCat.tuple X n fs).toFun p = (powerEquiv X n).toFun (setCat.tuple X.Carrier n (fun i => (fs i).toFun) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((fs 0).toFun p, (topCat.tuple X n (fun i => fs i.succ)).toFun p) =
      ((fs 0).toFun p, (powerEquiv X n).toFun (setCat.tuple X.Carrier n (fun i => (fs i.succ).toFun) p))
    rw [ih]
def forgetAlg {L : Signature} (A : Alg topCat L) : Alg setCat L where
  carrier := A.carrier.Carrier
  interp f p := (A.interp f).toFun ((powerEquiv A.carrier _).toFun p)
lemma forget_eval {L : Signature} (A : Alg topCat L) (n : Nat) (t : Term L n) (p : setCat.pow A.carrier.Carrier n) :
    (evalTerm A n t).toFun ((powerEquiv A.carrier n).toFun p) = evalTerm (forgetAlg A) n t p := by
  induction t with
  | var i => exact power_proj A.carrier n i p
  | op f args ih =>
    change (A.interp f).toFun ((topCat.tuple _ _ (fun i => evalTerm A n (args i))).toFun _) =
      (A.interp f).toFun ((powerEquiv A.carrier _).toFun (setCat.tuple _ _ (fun i => evalTerm (forgetAlg A) n (args i)) p))
    have hp := power_tuple A.carrier (topCat.pow A.carrier n) (L.arity f) (fun i => evalTerm A n (args i)) ((powerEquiv A.carrier n).toFun p)
    have ht : ∀ (k : Nat) (fs : Fin k → (topCat.pow A.carrier n).Carrier → A.carrier.Carrier)
        (gs : Fin k → setCat.pow A.carrier.Carrier n → A.carrier.Carrier),
        (∀ i, fs i ((powerEquiv A.carrier n).toFun p) = gs i p) →
        setCat.tuple A.carrier.Carrier k fs ((powerEquiv A.carrier n).toFun p) = setCat.tuple A.carrier.Carrier k gs p := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k hk =>
        intro fs gs he
        exact Prod.ext (he 0) (hk _ _ (fun i => he i.succ))
    exact congrArg (A.interp f).toFun (hp.trans (congrArg (powerEquiv A.carrier (L.arity f)).toFun (ht _ _ _ (fun i => ih i))))
lemma cont_ext {X Y : TopSpace} (f g : ContMap X Y) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  congr
lemma forget_sat {L : Signature} (A : Alg topCat L) (e : Identity L) :
    Satisfies A e ↔ Satisfies (forgetAlg A) e := by
  constructor
  · intro h
    funext p
    exact (forget_eval A e.n e.lhs p).symm.trans ((congrArg (fun f => f.toFun ((powerEquiv A.carrier e.n).toFun p)) h).trans (forget_eval A e.n e.rhs p))
  · intro h
    change evalTerm A e.n e.lhs = evalTerm A e.n e.rhs
    have hh : (evalTerm A e.n e.lhs).toFun = (evalTerm A e.n e.rhs).toFun := by
      funext p
      obtain ⟨q,rfl⟩ := (powerEquiv A.carrier e.n).surjective p
      exact (forget_eval A e.n e.lhs q).trans ((congrFun h q).trans (forget_eval A e.n e.rhs q).symm)
    exact cont_ext _ _ hh
def liftAlg {L : Signature} (B : Alg setCat L) : Alg topCat L where
  carrier := indTop B.carrier
  interp f :=
    ⟨fun p => B.interp f ((powerEquiv (indTop B.carrier) _).invFun p),
    fun V hv => open_const _ _ (fun x y hx => hv _ _ hx)⟩
lemma lift_forget {L : Signature} (B : Alg setCat L) : forgetAlg (liftAlg B) = B := by
  cases B with
  | mk X fs =>
    change Alg.mk X _ = Alg.mk X fs
    apply congrArg (Alg.mk X)
    funext f p
    change fs f ((powerEquiv (indTop X) _).invFun ((powerEquiv (indTop X) _).toFun p)) = fs f p
    exact congrArg (fs f) ((powerEquiv (indTop X) (L.arity f)).left_inv p)
def discBool : TopSpace where
  Carrier := Bool
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial
lemma all_indiscrete_counter : ¬ ∃ E : Identity emptySig → Prop, ∀ A, indiscreteAlgs A ↔ Mod topCat emptySig E A := by
  intro ⟨E,h⟩
  let A : Alg topCat emptySig := ⟨indTop Bool, fun f => PEmpty.elim f⟩
  have ha : Mod topCat emptySig E A := (h A).mp (fun _ hu => hu)
  let B : Alg topCat emptySig := ⟨discBool, fun f => PEmpty.elim f⟩
  have hb : forgetAlg A = forgetAlg B := by
    change Alg.mk (C := setCat) (L := emptySig) Bool _ = Alg.mk (C := setCat) (L := emptySig) Bool _
    apply congrArg (Alg.mk (C := setCat) (L := emptySig) Bool)
    funext f
    exact PEmpty.elim f
  have hb' : indiscreteAlgs B := (h B).mpr (fun e he => (forget_sat B e).mpr (hb ▸ (forget_sat A e).mp (ha e he)))
  exact Bool.noConfusion (hb' (fun x => x = true) trivial true false rfl)
end OMA.P_mo_386981

open OMA.P_mo_386981

theorem OMA.solution : type_of% @OMA.S_mo_386981.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, all_indiscrete_counter⟩, eqclosed, ?_, ?_⟩
  · intro C L K E
    exact ⟨⟨fun h e he A ha => h A ha e he, fun h A ha e he => h e he A ha⟩, hsp C L E⟩
  · intro X Y f hs hi V hv x y hx
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    exact hi _ (f.continuous V hv) a b hx
  · intro X P hi U hu x y hx
    obtain ⟨V,hv,hh⟩ := hu
    exact (hh y).mpr (hi V hv x.1 y.1 ((hh x).mp hx))
  · intro I F hi U hu x y hx
    obtain ⟨B,ho,hx',hs⟩ := hu x hx
    exact hs y (fun p hp => hi p.1 p.2 (ho p hp) _ _ (hx' p hp))
  · intro L E
    constructor
    · intro ⟨K,h⟩
      refine ⟨fun B => ∃ A, K A ∧ forgetAlg A = B, fun e => ?_⟩
      rw [h]
      constructor
      · intro he B hB
        obtain ⟨A,ha,hB⟩ := hB
        subst B
        exact (forget_sat A e).mp (he A ha)
      · intro he A ha
        exact (forget_sat A e).mpr (he _ ⟨A,ha,rfl⟩)
    · intro ⟨K,h⟩
      refine ⟨fun A => K (forgetAlg A), fun e => ?_⟩
      rw [h]
      constructor
      · intro he A ha
        exact (forget_sat A e).mpr (he _ ha)
      · intro he B hb
        have hk : K (forgetAlg (liftAlg B)) := Eq.mpr (congrArg K (lift_forget B)) hb
        exact Eq.mp (congrArg (fun A => Satisfies A e) (lift_forget B)) ((forget_sat (liftAlg B) e).mp (he _ hk))
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro n t; rfl
    · intro n s t h; exact h.symm
    · intro n s t w h j; exact h.trans j
    · intro n f; exact PEmpty.elim f
    · intro n m s t σ h; exact congrArg (Term.subst σ) h
    · intro ⟨K,h⟩
      let e : Identity emptySig := ⟨2, .var 0, .var 1⟩
      have he : Th unitFinProdCat emptySig K e := by
        intro A ha
        change _ = _
        exact Subsingleton.elim (α := PUnit) _ _
      have hh : (Term.var (0 : Fin 2) : Term emptySig 2) = Term.var 1 := (h e).mpr he
      exact (by decide : (0 : Fin 2) ≠ 1) (Term.var.inj hh)
