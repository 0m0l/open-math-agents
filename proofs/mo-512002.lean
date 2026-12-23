import OMAStatements.S_mo_512002
import Mathlib

open OMA.S_mo_512002

namespace OMA.P_mo_512002

lemma hom_ext {C : SmallCat} {X Y : Presheaf C} {f g : PShHom X Y}
    (h : ∀ A x, f.app A x = g.app A x) : f = g := by
  cases f; cases g; congr; funext A x; exact h A x

def pcol {J C : SmallCat} (D : Functor J C) : IsPShColimit (yonedaColimCocone D) where
  factor := fun d => {
    app := fun A => Quotient.lift (fun p => (d.leg p.1).app A p.2) (by
      intro p q h
      change YonedaColimRel D A p q at h
      induction h with
      | step u f =>
        have h := congrArg (fun t => t.app A f) (d.comm u)
        exact h.symm
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih')
    naturality := by
      intro A B f x
      induction x using Quotient.ind with
      | _ p => exact (d.leg p.1).naturality f p.2 }
  factor_comm := fun d j => hom_ext (fun _ _ => rfl)
  uniq := by
    intro Y d f h
    apply hom_ext
    intro A x
    induction x using Quotient.ind with
    | _ p => exact congrArg (fun t => t.app A p.2) (h p.1)

def filterTransfer {K : SmallCat → Type} {C J : SmallCat}
    (h : YonedaColimPreservesFiltered K C) (hj : IsFilteredBy K J) (D : Functor J C) :
    IsFilteredBy K (ElemCat (yonedaColim D)) := by
  intro I hi F
  obtain ⟨j, legs, eq, comm⟩ := h hj D hi F
  refine ⟨⟨D.obj j, Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id _⟩⟩, ⟨fun i => ⟨legs i, ?_⟩, ?_⟩⟩
  · change Quotient.mk (yonedaColimSetoid D (F.obj i).1) ⟨j, C.comp (legs i) (C.id _)⟩ = _
    rw [C.comp_id]; exact eq i
  · intro i k u
    apply Subtype.ext
    exact comm u

def selfCol {J C : SmallCat} (D : Functor J C) (hs : HasSplitIdempotents C)
    (h : HasSelfCocone J) : ColimitCocone D := by
  obtain ⟨j, c⟩ := h
  let leg (i : J.Obj) : J.Hom i j := c.leg i
  have hc {i k : J.Obj} (u : J.Hom i k) : J.comp u (leg k) = leg i := c.comm u
  let e : C.Hom (D.obj j) (D.obj j) := D.map (leg j)
  have he : C.comp e e = e := (D.map_comp _ _).symm.trans (congrArg D.map (hc (leg j)))
  let s := hs e he
  have fixsec : C.comp s.section_ e = s.section_ := calc
    C.comp s.section_ e = C.comp s.section_ (C.comp s.retract s.section_) := congrArg (C.comp s.section_) s.retr_sect.symm
    _ = C.comp (C.id s.target) s.section_ := by rw [← C.comp_assoc, s.sect_retr]
    _ = _ := C.id_comp _
  refine ⟨s.target, ⟨fun i => C.comp (D.map (leg i)) s.retract, ?_⟩, ?_⟩
  · intro i k u
    rw [← C.comp_assoc, ← D.map_comp, hc]
  · refine ⟨fun d => C.comp s.section_ (d.leg j), ?_, ?_⟩
    · intro B d i
      change C.comp (C.comp (D.map (leg i)) s.retract) (C.comp s.section_ (d.leg j)) = _
      have hd : C.comp e (d.leg j) = d.leg j := d.comm (leg j)
      rw [C.comp_assoc, ← C.comp_assoc s.retract, s.retr_sect, hd]
      exact d.comm (leg i)
    · intro B d f hf
      change f = C.comp s.section_ (d.leg j)
      have hh : C.comp (C.comp e s.retract) f = d.leg j := hf j
      rw [← hh, ← C.comp_assoc, ← C.comp_assoc, fixsec, s.sect_retr, C.id_comp]

def represent {C : SmallCat} (X : Presheaf C) (hs : HasSplitIdempotents C)
    (h : HasSelfCocone (ElemCat X)) : IsRepresentable X := by
  obtain ⟨p, c⟩ := h
  change ((A : C.Obj) × X.obj A) at p
  let leg (A : C.Obj) (x : X.obj A) : C.Hom A p.1 := (c.leg ⟨A,x⟩).1
  have hleg (A : C.Obj) (x : X.obj A) : X.map (leg A x) p.2 = x := (c.leg ⟨A,x⟩).2
  have hnat {A B : C.Obj} (f : C.Hom A B) (x : X.obj B) :
      C.comp f (leg B x) = leg A (X.map f x) := by
    exact congrArg Subtype.val (c.comm (show (ElemCat X).Hom ⟨A,X.map f x⟩ ⟨B,x⟩ from ⟨f,rfl⟩))
  let e : C.Hom p.1 p.1 := leg p.1 p.2
  have he : C.comp e e = e := (hnat e p.2).trans (congrArg (leg p.1) (hleg p.1 p.2))
  let s := hs e he
  let y := X.map s.section_ p.2
  have hy : X.map s.retract y = p.2 := (X.map_comp _ _ _).symm.trans ((congrArg (fun w => X.map w p.2) s.retr_sect).trans (hleg p.1 p.2))
  let t : PShHom (yo C s.target) X := (yonedaEquiv _ X).symm y
  let v : PShHom X (yo C s.target) := {
    app := fun A x => C.comp (leg A x) s.retract
    naturality := by
      intro A B f x
      change C.comp (leg A (X.map f x)) s.retract = C.comp f (C.comp (leg B x) s.retract)
      rw [← hnat, C.comp_assoc] }
  refine ⟨s.target, ⟨t,v,hom_ext ?_,hom_ext ?_⟩⟩
  · intro A f
    change C.Hom A s.target at f
    change C.comp (leg A (X.map f y)) s.retract = f
    have hh := hnat (C.comp f s.section_) p.2
    rw [X.map_comp] at hh
    change C.comp (C.comp f s.section_) e = leg A (X.map f y) at hh
    have fixsec : C.comp s.section_ e = s.section_ := calc
      C.comp s.section_ e = C.comp s.section_ (C.comp s.retract s.section_) := congrArg (C.comp s.section_) s.retr_sect.symm
      _ = C.comp (C.id s.target) s.section_ := by rw [← C.comp_assoc, s.sect_retr]
      _ = _ := C.id_comp _
    rw [← hh, C.comp_assoc f, fixsec, C.comp_assoc, s.sect_retr, C.comp_id]
  · intro A x
    change X.map (C.comp (leg A x) s.retract) y = x
    rw [X.map_comp, hy]; exact hleg A x

def fromRep {J C : SmallCat} (D : Functor J C) (r : IsRepresentable (yonedaColim D)) : ColimitCocone D := by
  let X := yonedaColim D
  let x : (i : J.Obj) → X.obj (D.obj i) := fun i => Quotient.mk (yonedaColimSetoid D _) ⟨i,C.id _⟩
  let c : Cocone D r.rep := {
    leg := fun i => r.iso.inv.app _ (x i)
    comm := by
      intro j k u
      have hh : X.map (D.map u) (x k) = x j := by
        change Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨k,C.comp (D.map u) (C.id _)⟩ = Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j,C.id _⟩
        rw [C.comp_id]
        apply Quotient.sound
        have h := YonedaColimRel.step u (C.id (D.obj j))
        rw [C.id_comp] at h; exact h.symm
      exact (r.iso.inv.naturality (D.map u) (x k)).symm.trans (congrArg _ hh) }
  let dps : ∀ {B : C.Obj}, Cocone D B → PShCocone D (yo C B) := fun d => {
    leg := fun i => yoMap (d.leg i)
    comm := by
      intro j k u
      apply hom_ext
      intro A f
      change C.Hom A (D.obj j) at f
      change C.comp (C.comp f (D.map u)) (d.leg k) = C.comp f (d.leg j)
      rw [C.comp_assoc, d.comm] }
  let factor := fun {B : C.Obj} (d : Cocone D B) => (pcol D).factor (dps d)
  have invhom : ∀ A z, r.iso.hom.app A (r.iso.inv.app A z) = z := fun A z => congrArg (fun t => t.app A z) r.iso.inv_hom
  have hominv : ∀ A z, r.iso.inv.app A (r.iso.hom.app A z) = z := fun A z => congrArg (fun t => t.app A z) r.iso.hom_inv
  let z : X.obj r.rep := r.iso.hom.app _ (C.id _)
  have hz : r.iso.inv.app r.rep z = C.id r.rep := hominv _ _
  have hfiber (i : J.Obj) : X.map (c.leg i) z = x i := by
    have h := r.iso.hom.naturality (c.leg i) (C.id r.rep)
    change r.iso.hom.app (D.obj i) (C.comp (c.leg i) (C.id r.rep)) = X.map (c.leg i) z at h
    erw [C.comp_id] at h
    exact h.symm.trans (invhom _ _)
  refine ⟨r.rep,c,⟨fun d => (factor d).app _ z, ?_, ?_⟩⟩
  · intro B d i
    have h := (factor d).naturality (c.leg i) z
    change (factor d).app _ (X.map (c.leg i) z) = C.comp (c.leg i) ((factor d).app _ z) at h
    erw [hfiber] at h
    exact h.symm.trans (C.id_comp _)
  · intro B d f hf
    have h : pshComp r.iso.inv (yoMap f) = factor d := by
      apply (pcol D).uniq (dps d)
      intro i
      apply hom_ext
      intro A g
      change C.Hom A (D.obj i) at g
      change C.comp (r.iso.inv.app A (Quotient.mk (yonedaColimSetoid D A) ⟨i,g⟩)) f = C.comp g (d.leg i)
      have hh : X.map g (x i) = Quotient.mk (yonedaColimSetoid D A) ⟨i,g⟩ := by
        change Quotient.mk (yonedaColimSetoid D A) ⟨i,C.comp g (C.id _)⟩ = _
        rw [C.comp_id]
      have hn := r.iso.inv.naturality g (x i)
      change r.iso.inv.app A (X.map g (x i)) = C.comp g (c.leg i) at hn
      erw [hh] at hn
      exact (congrArg (fun w : C.Hom A r.rep => C.comp w f) hn).trans ((C.comp_assoc _ _ _).trans (congrArg (C.comp g) (hf i)))
    have hh := congrArg (fun t => t.app r.rep z) h
    change C.comp (r.iso.inv.app _ z) f = _ at hh
    erw [hz, C.id_comp] at hh
    exact hh

def splitHS : HasSplitIdempotents splitIdemCat := by
  intro A e he
  cases A with
  | unitObj =>
    change Mon2 at e
    cases e
    · exact ⟨SplitObj.unitObj,Mon2.one,Mon2.one,rfl,rfl⟩
    · exact ⟨SplitObj.idemObj,(),(),rfl,rfl⟩
  | idemObj =>
    change Unit at e
    cases e
    exact ⟨SplitObj.idemObj,(),(),rfl,rfl⟩

lemma noSplit : HasSplitIdempotents nonSplitCat → False := by
  intro hs
  obtain ⟨t,r,s,h1,h2⟩ := hs (A := ()) Mon2.idem rfl
  change Mon2 at r s
  cases r <;> cases s <;> contradiction

lemma idemMul (m : Mon2) : mon2Mul Mon2.idem m = Mon2.idem := by
  cases m <;> rfl

lemma beqSucc (j : Nat) : Nat.beq j (j+1) = false := by
  cases hb : Nat.beq j (j+1)
  · rfl
  · exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self j)) (Nat.eq_of_beq_eq_true hb))

lemma noCol : ColimitCocone nonSplitChain → False := by
  intro h
  have hl (j : Nat) : h.cocone.leg j = Mon2.idem := by
    have z := h.cocone.comm (show natCat.Hom j (j+1) from ⟨Nat.le_succ _⟩)
    change mon2Mul (if Nat.beq j (j+1) then Mon2.one else Mon2.idem) (h.cocone.leg (j+1)) = _ at z
    have hz := beqSucc j
    simp only [hz, Bool.false_eq_true, if_false] at z
    exact z.symm.trans (idemMul _)
  have a := h.isColimit.uniq h.cocone Mon2.one (fun j => by change mon2Mul (h.cocone.leg j) Mon2.one = _; erw [hl]; rfl)
  have b := h.isColimit.uniq h.cocone Mon2.idem (fun j => by change mon2Mul (h.cocone.leg j) Mon2.idem = _; erw [hl]; rfl)
  exact Mon2.noConfusion (a.trans b.symm)

def chainCol : ColimitCocone splitChain := by
  let c : Cocone splitChain SplitObj.idemObj := ⟨fun _ => (), fun _ => rfl⟩
  refine ⟨SplitObj.idemObj,c,⟨?_,?_,?_⟩⟩
  · intro B d; cases B <;> exact ()
  · intro B d j
    change Nat at j
    cases B
    · have z := d.comm (show natCat.Hom j (j+1) from ⟨Nat.le_succ _⟩)
      change mon2Mul (if Nat.beq j (j+1) then Mon2.one else Mon2.idem) (d.leg (j+1)) = _ at z
      have hz := beqSucc j
      simp only [hz, Bool.false_eq_true, if_false] at z
      change Mon2.idem = d.leg j
      exact (idemMul _).symm.trans z
    · rfl
  · intro B d f hf; cases B <;> cases f <;> rfl
end OMA.P_mo_512002

open OMA.P_mo_512002

theorem OMA.solution : type_of% @OMA.S_mo_512002.main := by
  refine ⟨fun D => ⟨pcol D⟩, ?_, ?_, ?_, noSplit, noCol, ⟨splitHS⟩, ⟨chainCol⟩, ?_⟩
  · intro K C ⟨h⟩ J ⟨hj⟩ D; exact ⟨filterTransfer h hj D⟩
  · intro J C D ⟨hs⟩ ⟨h⟩
    exact ⟨⟨represent _ hs h⟩,⟨fromRep D (represent _ hs h)⟩⟩
  · intro K C ⟨hs⟩ ⟨h⟩ ⟨hb⟩ ⟨hp⟩
    exact ⟨⟨fun hj D => fromRep D (represent _ hs (hb hj D (filterTransfer h hj D))),hp⟩⟩
  · intro J ⟨h⟩ ⟨hj⟩ D
    exact ⟨selfCol D splitHS (hj h (idFunctor J))⟩
