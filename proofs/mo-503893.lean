import OMAStatements.S_mo_503893
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_503893

namespace OMA.P_mo_503893

theorem determinant (C : VarCat) (D : ModuliDetData C) :
    (∀ p, ∃ x, C.eval D.det x = p) ∧ IsAlbanese C D.det := by
  have hs (p : C.pt D.P) : ∃ x, C.eval D.det x = p := by
    obtain ⟨m, hm⟩ := D.divisible_r (D.shiftInv p)
    exact ⟨D.cover D.baseFiber m, by rw [D.det_cover, hm, D.shift_right]⟩
  refine ⟨hs, D.P_abelian, fun A ha f => ⟨?_, ?_⟩⟩
  · have hc (m) (e e' : C.pt D.F) : C.eval f (D.cover e m) = C.eval f (D.cover e' m) := by
      obtain ⟨s, he⟩ := D.slice_hom m
      simpa only [C.eval_comp, he] using C.ratConn_to_abelian_const D.F_ratConn ha (C.comp f s) e e'
    obtain ⟨g, hg⟩ := D.descend_isogeny A ha f hc (fun m xi h => by
      rw [hc _ _ (D.twistF xi D.baseFiber), D.cover_torsion _ _ _ h])
    refine ⟨g, C.hom_ext fun x => ?_⟩
    obtain ⟨e, m, rfl⟩ := D.cover_surj x
    rw [C.eval_comp, D.det_cover, hg, hc m D.baseFiber e]
  · intro g g' h h'
    apply C.hom_ext
    intro p
    obtain ⟨x, rfl⟩ := hs p
    simpa only [← C.eval_comp, h, h']

theorem assoc (C : VarCat) {W X Y Z : C.Obj} (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X) :
    C.comp (C.comp h g) f = C.comp h (C.comp g f) :=
  C.hom_ext fun x => by simp only [C.eval_comp]

theorem right_id (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) : C.comp f (C.id X) = f :=
  C.hom_ext fun x => by rw [C.eval_comp, C.eval_id]

theorem left_id (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) : C.comp (C.id Y) f = f :=
  C.hom_ext fun x => by rw [C.eval_comp, C.eval_id]

theorem square (C : VarCat) {M P N Q : C.Obj} (p : C.Hom M P) (q : C.Hom N Q)
    (f : C.Hom M N) (hp : IsAlbanese C p) (hq : IsAlbanese C q) (hf : IsIso C f) :
    ∃ g : C.Hom P Q, C.comp g p = C.comp q f ∧ IsIso C g ∧
      ∀ g', C.comp g' p = C.comp q f → g' = g := by
  obtain ⟨fi, hfi, hif⟩ := hf
  obtain ⟨⟨g, hg⟩, ug⟩ := hp.2 Q hq.1 (C.comp q f)
  obtain ⟨⟨gi, hgi⟩, _⟩ := hq.2 P hp.1 (C.comp p fi)
  refine ⟨g, hg, ⟨gi, ?_, ?_⟩, fun g' h => ug g' g h hg⟩
  · apply (hp.2 P hp.1 p).2 _ _ _ (left_id C p)
    rw [assoc, hg, ← assoc, hgi, assoc, hfi, right_id]
  · apply (hq.2 Q hq.1 q).2 _ _ _ (left_id C q)
    rw [assoc, hgi, ← assoc, hg, assoc, hif, right_id]

abbrev keyCat {O K : Type} (pt : O → Type) (key : ∀ X, pt X → K) : VarCat where
  Obj := O
  pt := pt
  Hom X Y := {f : pt X → pt Y // ∀ x y, key X x = key X y → key Y (f x) = key Y (f y)}
  eval f := f.val
  id _ := ⟨id, fun _ _ h => h⟩
  comp g f := ⟨fun x => g.val (f.val x), fun x y h => g.property _ _ (f.property x y h)⟩
  eval_id _ := rfl
  eval_comp _ _ _ := rfl
  hom_ext h := Subtype.ext (funext h)
  IsAbelian X := Function.Injective (key X)
  IsRatConn X := ∀ x y, key X x = key X y
  ratConn_to_abelian_const hr ha f x y := ha (f.property x y (hr x y))

abbrev J := AddCircle (1 : ℚ)

abbrev grp : AbelianGrp := ⟨J, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_neg_cancel, add_comm⟩

theorem double (m : J) : zsmul grp 2 m = m + m := by
  change (0 + m) + m = _
  rw [zero_add]

theorem divisible (p : J) : ∃ m, zsmul grp 2 m = p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    refine ⟨((a / 2 : ℚ) : J), ?_⟩
    rw [double, ← AddCircle.coe_add]
    change (((a / 2 + a / 2 : ℚ) : J)) = (a : J)
    congr 1
    ring

abbrev pts : ConcreteObj → Type
  | .fiber => Bool
  | .jac | .pic _ => J
  | .mod _ => Bool × J

abbrev key : (X : ConcreteObj) → pts X → J
  | .fiber => fun _ => 0
  | .jac | .pic _ => id
  | .mod _ => Prod.snd

abbrev concrete := keyCat pts key

abbrev data (d : QModZ) : ModuliDetData concrete where
  rank := 2
  M := .mod d
  P := .pic d
  F := .fiber
  J := .jac
  P_abelian := fun _ _ h => h
  F_ratConn := fun _ _ => rfl
  baseFiber := false
  Jgrp := grp
  J_carrier := rfl
  divisible_r := divisible
  shift m := m + (d.val : J)
  shiftInv p := p - (d.val : J)
  shift_left m := add_sub_cancel_right m _
  shift_right p := sub_add_cancel p _
  det := ⟨fun x => x.2 + (d.val : J), fun _ _ h => congrArg (· + (d.val : J)) h⟩
  cover e m := (e, zsmul grp 2 m)
  cover_surj := fun (e, p) => by
    obtain ⟨m, hm⟩ := divisible p
    exact ⟨e, m, congrArg (e, ·) hm⟩
  det_cover _ _ := rfl
  twistF _ := id
  cover_torsion e m xi h := by
    change zsmul grp 2 xi = (0 : J) at h
    have h' : zsmul grp 2 (m + xi) = zsmul grp 2 m := by
      rw [double, add_add_add_comm, ← double m, ← double xi, h, add_zero]
    exact congrArg (e, ·) h'
  slice_hom m := ⟨⟨fun e => (e, zsmul grp 2 m), fun _ _ _ => rfl⟩, fun _ => rfl⟩
  descend_isogeny _ _ f _ _ := by
    refine ⟨⟨fun p => f.val (false, p - (d.val : J)), fun _ _ h => f.property _ _ ?_⟩, ?_⟩
    · exact congrArg (· - (d.val : J)) h
    · intro m
      change f.val (false, (zsmul grp 2 m + (d.val : J)) - (d.val : J)) = f.val (false, zsmul grp 2 m)
      rw [add_sub_cancel_right]

abbrev prodPts : ProdObj → Type
  | .base => Bool
  | .total => Bool × Bool

abbrev prodKey : (X : ProdObj) → prodPts X → Bool × Bool
  | .base => (false, ·)
  | .total => id

theorem product :
    ∃ (C : VarCat) (h : C.Obj = ProdObj)
      (p : C.Hom (h.symm ▸ ProdObj.total) (h.symm ▸ ProdObj.base)),
      C.IsAbelian (h.symm ▸ ProdObj.base) ∧ ¬ IsAlbanese C p := by
  let C := keyCat prodPts prodKey
  let p : C.Hom .total .base := ⟨Prod.snd, fun _ _ h => congrArg (false, ·) (congrArg Prod.snd h)⟩
  refine ⟨C, rfl, p, fun _ _ h => congrArg Prod.snd h, fun h => ?_⟩
  obtain ⟨⟨g, hg⟩, _⟩ := h.2 .total (fun _ _ he => he) (C.id .total)
  have h0 := congrArg (fun (k : C.Hom .total .total) => C.eval k (false, false)) hg
  have h1 := congrArg (fun (k : C.Hom .total .total) => C.eval k (true, false)) hg
  have he : (false, false) = (true, false) := h0.symm.trans h1
  exact Bool.false_ne_true (congrArg Prod.fst he)

end OMA.P_mo_503893

open OMA.P_mo_503893

theorem OMA.solution : type_of% @OMA.S_mo_503893.main := by
  refine ⟨?_, square, ?_, ⟨?_, product⟩⟩
  · intro C D
    obtain ⟨hs, ha⟩ := determinant C D
    refine ⟨?_, hs, ha⟩
    intro A hA f x y h
    obtain ⟨g, hg⟩ := (ha.2 A hA f).1
    rw [← hg, C.eval_comp, C.eval_comp, h]
  · intro C M P Q p q hp hq
    simpa only [right_id] using square C p q (C.id M) hp hq ⟨C.id M, right_id _ _, right_id _ _⟩
  · let d1 : QModZ := ⟨1 / 3, by norm_num, by norm_num⟩
    let d2 : QModZ := ⟨1 / 5, by norm_num, by norm_num⟩
    let f : concrete.Hom (.mod d1) (.mod d2) := ⟨id, fun _ _ h => h⟩
    let g : concrete.Hom (.mod d2) (.mod d1) := ⟨id, fun _ _ h => h⟩
    refine ⟨concrete, rfl, d1, d2, data d1, data d2, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ⟨f, g, rfl, rfl⟩, (determinant _ _).2, (determinant _ _).2⟩
    · intro h
      have he : (1 / 3 : ℚ) = 1 / 5 := congrArg QModZ.val h
      norm_num at he
    · refine ⟨((1 / 2 : ℚ) : J), ?_, ?_⟩
      · letI : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
        exact fun h => (by norm_num : (1 / 2 : ℚ) ≠ 0)
          ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num [Set.mem_Ico] :
            (1 / 2 : ℚ) ∈ Set.Ico 0 1)).1 h)
      · change zsmul grp 2 _ = (0 : J)
        rw [double, ← AddCircle.coe_add]
        convert AddCircle.coe_period (1 : ℚ) using 2 <;> norm_num
    · exact ⟨(false, 0), (true, 0), fun h => Bool.false_ne_true (congrArg Prod.fst h), rfl⟩
