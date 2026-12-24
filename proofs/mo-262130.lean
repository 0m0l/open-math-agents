import OMAStatements.S_mo_262130
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_262130

theorem iso_ext' {E : CCC} {a b : E.Obj} (i j : Iso E a b) (h1 : i.hom = j.hom)
    (h2 : i.inv = j.inv) : i = j := by
  cases i; cases j; cases h1; cases h2; rfl

theorem p1a (E : CCC) (X : Type) (f : X → E.Obj) (t : CCCType X) :
    liftIso E (fun x => Iso.id E (f x)) t = Iso.id E (evalCCC E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.id]; exact E.prodMap_id _ _
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.id]; exact E.prodMap_id _ _
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.id]; exact E.expMap_id _ _
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.id]; exact E.expMap_id _ _

theorem p1a2 (E : CCC) (X : Type) (f g h : X → E.Obj)
    (α : ∀ x, Iso E (f x) (g x)) (β : ∀ x, Iso E (g x) (h x)) (t : CCCType X) :
    liftIso E (fun x => Iso.comp (α x) (β x)) t =
      Iso.comp (liftIso E α t) (liftIso E β t) := by
  induction t with
  | var x => rfl
  | one => apply iso_ext' <;> exact (E.id_comp _).symm
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.comp]; exact E.prodMap_comp _ _ _ _
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.comp]; exact E.prodMap_comp _ _ _ _
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.comp]; exact E.expMap_comp _ _ _ _
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.comp]; exact E.expMap_comp _ _ _ _

theorem p1a3 (E : CCC) (X : Type) (f g : X → E.Obj)
    (α : ∀ x, Iso E (f x) (g x)) (t : CCCType X) :
    liftIso E (fun x => Iso.symm (α x)) t = Iso.symm (liftIso E α t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.symm]
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.symm]
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext'
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.symm]
    · dsimp only [liftIso]; rw [ih₁, ih₂]; dsimp only [Iso.symm]

theorem p1b (E : CCC) (X : Type) (f : X → E.Obj) (t : PosCCCType X) :
    liftPosHom E (fun x => E.id (f x)) t = E.id (evalPos E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ => dsimp only [liftPosHom]; rw [ih₁, ih₂]; exact E.prodMap_id _ _

theorem p1b2 (E : CCC) (X : Type) (f g h : X → E.Obj)
    (α : ∀ x, E.Hom (f x) (g x)) (β : ∀ x, E.Hom (g x) (h x)) (t : PosCCCType X) :
    liftPosHom E (fun x => E.comp (α x) (β x)) t =
      E.comp (liftPosHom E α t) (liftPosHom E β t) := by
  induction t with
  | var x => rfl
  | one => exact (E.id_comp _).symm
  | prod t₁ t₂ ih₁ ih₂ => dsimp only [liftPosHom]; rw [ih₁, ih₂]; exact E.prodMap_comp _ _ _ _

def fam (E : CCC) (a c : E.Obj) : Bool → E.Obj
  | true => a
  | false => c

def famHom (E : CCC) (a b c : E.Obj) (u : E.Hom a b) :
    ∀ x : Bool, E.Hom (fam E a c x) (fam E b c x)
  | true => u
  | false => E.id c

theorem p1c (E : CCC) (a b c : E.Obj) (u : E.Hom a b)
    (hn : E.Hom (E.exp a c) (E.exp b c) → False) : ¬ HasFull2Lift E := by
  intro H
  obtain ⟨L, -⟩ := H Bool (fam E a c) (fam E b c) (famHom E a b c u)
  exact hn (L (CCCType.exp (CCCType.var true) (CCCType.var false)))

theorem p2a : ∀ (t : PosCCCType Unit),
    Nonempty (BoolCCC.Hom (evalPos BoolCCC (fun _ => false) t)
      (evalPos BoolCCC (fun _ => true) t)) := fun t =>
  ⟨liftPosHom BoolCCC (fun _ => boolArrow) t⟩

theorem p2b : BoolCCC.Hom (BoolCCC.exp false false) (BoolCCC.exp true false) → False := by
  intro h
  rcases h.down with h | h <;> exact Bool.noConfusion h

theorem p2c : BoolCCC.Hom true false → False := by
  intro h
  rcases h.down with h | h <;> exact Bool.noConfusion h

end OMA.S_mo_262130

theorem OMA.solution : type_of% @OMA.S_mo_262130.main :=
  ⟨OMA.S_mo_262130.p1a, OMA.S_mo_262130.p1a2, OMA.S_mo_262130.p1a3,
   OMA.S_mo_262130.p1b, OMA.S_mo_262130.p1b2, OMA.S_mo_262130.p1c,
   ⟨OMA.S_mo_262130.p2c, OMA.S_mo_262130.p2a⟩,
   ⟨OMA.S_mo_262130.p2b,
    OMA.S_mo_262130.p1c OMA.S_mo_262130.BoolCCC false true false OMA.S_mo_262130.boolArrow OMA.S_mo_262130.p2b⟩⟩
