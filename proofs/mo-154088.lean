import OMAStatements.S_mo_154088
import Mathlib

namespace H154088

open OMA.S_mo_154088

inductive X4 | x0 | x1 | x2 | x3
  deriving DecidableEq

inductive Y3 | y0 | y1 | y2
  deriving DecidableEq

open X4 Y3

def f4 : X4 → Y3
  | x0 => y0
  | x1 => y1
  | x2 => y1
  | x3 => y2

def R4 (x y : X4) : Prop := x = y ∨ (x = x0 ∧ y = x1) ∨ (x = x2 ∧ y = x3)

theorem R4_trans {x y z : X4} (h1 : R4 x y) (h2 : R4 y z) : R4 x z := by
  unfold R4 at *
  cases x <;> cases y <;> cases z <;> simp_all

def C4 : Cat X4 where
  hom x y := PLift (R4 x y)
  id x := ⟨Or.inl rfl⟩
  comp a b := ⟨R4_trans a.down b.down⟩
  lid a := rfl
  rid a := rfl
  assoc a b c := rfl

def iB : Bool → X4
  | false => x0
  | true => x3

def jB : Bool → Y3
  | false => y0
  | true => y2

theorem pb_lemma : ∀ x s, f4 x = jB s → iB s = x := by
  intro x s h
  cases x <;> cases s <;> first | rfl | exact absurd h (by decide)

theorem not_BC : ¬ BC := by
  intro hBC
  obtain ⟨D, u, -, hbase⟩ := hBC X4 Y3 C4 f4
  have e : ∀ t, f4 (iB t) = jB (id t) := by
    intro t
    cases t
    · rfl
    · rfl
  have hpb : ∀ x s, f4 x = jB s → ∃! t, iB t = x ∧ id t = s := by
    intro x s h
    exact ⟨s, ⟨pb_lemma x s h, rfl⟩, fun t ht => ht.2⟩
  obtain ⟨v, hCo, -⟩ := hbase Bool Bool iB id jB e hpb
  let idMap : Map (res C4 iB) (res C4 iB) (id ∘ id) :=
    { act := fun a => a
      mid := fun _ => rfl
      mcomp := fun _ _ => rfl }
  obtain ⟨w, -, -⟩ := hCo Bool (res C4 iB) id idMap
  let a01 : C4.hom x0 x1 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let a23 : C4.hom x2 x3 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let m : (res D jB).hom false true := D.comp (u.act a01) (u.act a23)
  have hm : R4 x0 x3 := (w.act m).down
  simp [R4] at hm

def Cind : Cat Bool where
  hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  lid _ := rfl
  rid _ := rfl
  assoc _ _ _ := rfl

def Z2 (X : Type) : Cat X where
  hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  lid a := by cases a <;> rfl
  rid a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

def vMap : Map Cind (sq (Z2 Bool)) id where
  act {x y} _ := (false, x != y)
  mid x := by cases x <;> rfl
  mcomp {x y z} a b := by cases x <;> cases y <;> cases z <;> rfl

theorem not_Fib : ¬ Fib := by
  intro hFib
  obtain ⟨L, e, hU, hres⟩ := hFib Bool Cind
  obtain ⟨w, hw, -⟩ := hU Bool (Z2 Bool) id vMap
  let aL : L.hom false true := (e.act (x := false) (y := true) ()).1
  let bL : L.hom true false := (e.act (x := true) (y := false) ()).2
  have hwa : w.act aL = false := (Prod.ext_iff.mp (hw false true ())).1
  have hwb : w.act bL = true := (Prod.ext_iff.mp (hw true false ())).2
  let m : L.hom false false := L.comp aL bL
  have hwm : w.act m = true := by
    show w.act (L.comp aL bL) = true
    rw [w.mcomp, hwa, hwb]
    rfl
  let j : Unit → Bool := fun _ => false
  let v' : Map (res Cind j) (sq (Z2 Unit)) id :=
    { act := fun _ => (false, false)
      mid := fun _ => rfl
      mcomp := fun _ _ => rfl }
  obtain ⟨w0, -, huniq⟩ := hres Unit j Unit (Z2 Unit) id v'
  let W1 : Map (res L j) (Z2 Unit) id :=
    { act := fun _ => false
      mid := fun _ => rfl
      mcomp := fun _ _ => rfl }
  let W2 : Map (res L j) (Z2 Unit) id :=
    { act := fun a => w.act a
      mid := fun x => w.mid (j x)
      mcomp := fun a b => w.mcomp a b }
  have h1 : W1 = w0 := huniq W1 (fun x y a => rfl)
  have h2 : W2 = w0 := huniq W2 (fun x y a => hw (j x) (j y) a)
  have h12 : W1.act (x := ()) (y := ()) m = W2.act (x := ()) (y := ()) m := by rw [h1, h2]
  have hW1 : W1.act (x := ()) (y := ()) m = false := rfl
  have hW2 : W2.act (x := ()) (y := ()) m = true := hwm
  rw [hW1, hW2] at h12
  exact Bool.false_ne_true h12

theorem main_proof : ¬ BC ∧ ¬ Fib := ⟨not_BC, not_Fib⟩

end H154088

theorem OMA.solution : type_of% @OMA.S_mo_154088.main := H154088.main_proof
