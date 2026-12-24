import OMAStatements.S_mo_304615
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_304615

theorem w3_pushTF_of_pullC {MY MX : FlatModelCat} (R : RingedFlatAdjunction MY MX)
    (hc : ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (R.pullMap i)) :
    ∀ {E F} (p : MX.Hom E F), MX.IsTrivFib p → MY.IsTrivFib (R.pushMap p) := by
  intro E F p hp
  rw [MY.trivFib_iff_rlp_cofib]
  intro A B i hi u v hcomm
  obtain ⟨h, h1, h2⟩ := (MX.cofib_iff_llp_trivFib _).1 (hc i hi) p hp ((R.adj A E).symm u) ((R.adj B F).symm v) (by
    apply (R.adj A F).injective
    rw [R.adj_nat_right, R.adj_nat_left]
    simp [hcomm])
  refine ⟨R.adj B E h, ?_, ?_⟩
  · rw [← R.adj_nat_left, h1]; simp
  · rw [← R.adj_nat_right, h2]; simp

theorem w3_pullC_of_pushTF {MY MX : FlatModelCat} (R : RingedFlatAdjunction MY MX)
    (ht : ∀ {E F} (p : MX.Hom E F), MX.IsTrivFib p → MY.IsTrivFib (R.pushMap p)) :
    ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (R.pullMap i) := by
  intro A B i hi
  rw [MX.cofib_iff_llp_trivFib]
  intro E F p hp u v hcomm
  obtain ⟨h, h1, h2⟩ := (MY.trivFib_iff_rlp_cofib _).1 (ht p hp) i hi (R.adj A E u) (R.adj B F v) (by
    rw [← R.adj_nat_right, ← R.adj_nat_left, hcomm])
  refine ⟨(R.adj B E).symm h, ?_, ?_⟩
  · apply (R.adj A E).injective
    rw [R.adj_nat_left]; simp [h1]
  · apply (R.adj B F).injective
    rw [R.adj_nat_right]; simp [h2]

theorem w3_pushF {MY MX : FlatModelCat} (R : RingedFlatAdjunction MY MX) :
    ∀ {E F} (p : MX.Hom E F), MX.IsFib p → MY.IsFib (R.pushMap p) := by
  intro E F p hp
  rw [MY.fib_iff_rlp_trivCofib]
  intro A B i hi u v hcomm
  obtain ⟨h, h1, h2⟩ := (MX.trivCofib_iff_llp_fib _).1 (R.pull_preserves_trivCofib i hi) p hp ((R.adj A E).symm u) ((R.adj B F).symm v) (by
    apply (R.adj A F).injective
    rw [R.adj_nat_right, R.adj_nat_left]
    simp [hcomm])
  refine ⟨R.adj B E h, ?_, ?_⟩
  · rw [← R.adj_nat_left, h1]; simp
  · rw [← R.adj_nat_right, h2]; simp

def w3V : F2Mod where
  Carrier := Bool × Bool
  zero := (false, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  add_assoc a b c := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm a b := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add a := by obtain ⟨a1, a2⟩ := a; cases a1 <;> cases a2 <;> rfl
  add_self a := by obtain ⟨a1, a2⟩ := a; cases a1 <;> cases a2 <;> rfl

def w3E : SpanSheaf where
  F1 := f2One
  F12 := w3V
  F2 := f2One
  r1 := { toFun := fun a => (a, false), map_zero := rfl,
          map_add := fun a b => by cases a <;> cases b <;> rfl }
  r2 := { toFun := fun b => (false, b), map_zero := rfl,
          map_add := fun a b => by cases a <;> cases b <;> rfl }

theorem w3_ext {V W : F2Mod} {f g : F2Hom V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem w3_sext {S T : SpanSheaf} {f g : SpanSheafHom S T} (h1 : f.h1 = g.h1) (h12 : f.h12 = g.h12)
    (h2 : f.h2 = g.h2) : f = g := by
  cases f; cases g; cases h1; cases h12; cases h2; rfl

def w3p : SpanSheafHom w3E (constSheaf f2One) where
  h1 := F2Hom.id f2One
  h12 := { toFun := fun x => xor x.1 x.2, map_zero := rfl,
           map_add := fun a b => by
             obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
             cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl }
  h2 := F2Hom.id f2One
  comm1 := w3_ext (fun a => by cases a <;> rfl)
  comm2 := w3_ext (fun a => by cases a <;> rfl)

theorem w3_cofib01 : F2IsCofib (F2Hom.zero f2Zero f2One) := by
  intro E' F' p' hp' u' v' _
  rcases hp' (v'.toFun true) with ⟨x, hx⟩
  refine ⟨f2FromOne x, ?_, ?_⟩
  · apply w3_ext; intro a; cases a; exact u'.map_zero.symm
  · apply w3_ext; intro b
    cases b with
    | false => exact p'.map_zero.trans v'.map_zero.symm
    | true => exact hx

theorem w3_notCofib :
    ¬ SpanSheafModel.IsCofib (spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)) := by
  intro hc
  have hepi : SpanIsEpi w3p := by
    refine ⟨fun y => ⟨y, rfl⟩, fun y => ⟨(y, false), by cases y <;> rfl⟩, fun y => ⟨y, rfl⟩⟩
  obtain ⟨h, _, h2⟩ := hc w3p hepi (SpanSheafHom.zero _ _) (SpanSheafHom.id _)
    (w3_sext (w3_ext (fun a => by cases a; rfl)) (w3_ext (fun a => by cases a; rfl))
      (w3_ext (fun a => by cases a; rfl)))
  have e1 := congrArg (fun φ : SpanSheafHom _ _ => φ.h1.toFun true) h2
  have e2 := congrArg (fun φ : SpanSheafHom _ _ => φ.h2.toFun true) h2
  have c1 := congrArg (fun φ : F2Hom _ _ => φ.toFun true) h.comm1
  have c2 := congrArg (fun φ : F2Hom _ _ => φ.toFun true) h.comm2
  change (h.h1.toFun true, false) = h.h12.toFun true at c1
  change (false, h.h2.toFun true) = h.h12.toFun true at c2
  change h.h1.toFun true = true at e1
  change h.h2.toFun true = true at e2
  rw [e1, ← c2, e2] at c1
  have := congrArg Prod.fst c1
  exact Bool.noConfusion this

end OMA.S_mo_304615

theorem OMA.solution : type_of% @OMA.S_mo_304615.main := by
  open OMA.S_mo_304615 in
  refine ⟨fun MY MX R => ⟨R.pull_preserves_trivCofib, w3_pushF R⟩,
    fun MY MX R => ⟨⟨fun h => h.1, fun h => ⟨h, R.pull_preserves_trivCofib⟩⟩,
      ⟨fun h => w3_pushTF_of_pullC R h.1,
       fun h => ⟨w3_pullC_of_pushTF R h, R.pull_preserves_trivCofib⟩⟩⟩,
    ⟨fun _ h => h, idF2Adj.pull_preserves_trivCofib⟩, ?_, ?_, w3_cofib01, w3_notCofib,
    fun h => w3_notCofib (h.1 _ w3_cofib01)⟩
  · exact ⟨fun y => ⟨y, rfl⟩, fun y => ⟨true, by cases y; rfl⟩, fun y => ⟨y, rfl⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := h ⟨(true, ()), rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := x
    have hx1 := congrArg (fun z => z.1.1) hx
    change a = true at hx1
    change a = false at hab
    rw [hab] at hx1
    exact Bool.false_ne_true hx1
