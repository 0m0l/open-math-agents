import OMAStatements.S_mo_453821
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.Subring.Basic

theorem OMA.solution : type_of% @OMA.S_mo_453821.main := by
  intro M _ _ p hp hsp
  let C := {x : M // p * x * p = x}
  have hp_mem : p * p * p = p := by rw [hp, hp]
  have hmul_left : ∀ x : C, p * x.val = x.val := fun x => by
    calc p * x.val = p * (p * x.val * p) := by rw [x.property]
      _ = (p * p) * x.val * p := by simp [mul_assoc]
      _ = p * x.val * p := by rw [hp]
      _ = x.val := x.property
  have hmul_right : ∀ x : C, x.val * p = x.val := fun x => by
    calc x.val * p = (p * x.val * p) * p := by rw [x.property]
      _ = p * x.val * (p * p) := by simp [mul_assoc]
      _ = p * x.val * p := by rw [hp]
      _ = x.val := x.property
  let instZero : Zero C := ⟨⟨0, by simp⟩⟩
  let instOne : One C := ⟨⟨p, hp_mem⟩⟩
  let instAdd : Add C := ⟨fun x y => ⟨x.val + y.val, by
    rw [mul_add, add_mul, x.property, y.property]⟩⟩
  let instNeg : Neg C := ⟨fun x => ⟨-x.val, by
    rw [mul_neg, neg_mul, x.property]⟩⟩
  let instSub : Sub C := ⟨fun x y => ⟨x.val - y.val, by
    rw [mul_sub, sub_mul, x.property, y.property]⟩⟩
  let instMul : Mul C := ⟨fun x y => ⟨x.val * y.val, by
    calc p * (x.val * y.val) * p = (p * x.val) * (y.val * p) := by simp [mul_assoc]
      _ = x.val * y.val := by rw [hmul_left x, hmul_right y]⟩⟩
  let instR : Ring C :=
    { zero := instZero.zero
      one := instOne.one
      add := instAdd.add
      neg := instNeg.neg
      sub := instSub.sub
      mul := instMul.mul
      add_assoc := fun a b c => Subtype.ext (add_assoc a.val b.val c.val)
      zero_add := fun a => Subtype.ext (zero_add a.val)
      add_zero := fun a => Subtype.ext (add_zero a.val)
      add_comm := fun a b => Subtype.ext (add_comm a.val b.val)
      neg_add_cancel := fun a => Subtype.ext (neg_add_cancel a.val)
      sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg a.val b.val)
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := fun a b c => Subtype.ext (mul_assoc a.val b.val c.val)
      one_mul := fun a => Subtype.ext (hmul_left a)
      mul_one := fun a => Subtype.ext (hmul_right a)
      left_distrib := fun a b c => Subtype.ext (left_distrib a.val b.val c.val)
      right_distrib := fun a b c => Subtype.ext (right_distrib a.val b.val c.val)
      zero_mul := fun a => Subtype.ext (zero_mul a.val)
      mul_zero := fun a => Subtype.ext (mul_zero a.val) }
  let instStar : Star C := ⟨fun x => ⟨star x.val, by
    calc p * star x.val * p = star p * star x.val * star p := by rw [hsp]
      _ = star (p * x.val * p) := by simp [star_mul, mul_assoc]
      _ = star x.val := by rw [x.property]⟩⟩
  let instS : @StarRing C instR.toNonUnitalNonAssocSemiring :=
    { star := instStar.star
      star_involutive := fun a => Subtype.ext (star_star a.val)
      star_mul := fun a b => Subtype.ext (star_mul a.val b.val)
      star_add := fun a b => Subtype.ext (star_add a.val b.val) }
  refine ⟨instR, instS, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun x => ⟨hmul_left x, hmul_right x⟩, ?_⟩
  intro N hNstar hpN
  let _ : Ring C := instR
  refine ⟨{
    carrier := {x : C | x.val ∈ N}
    mul_mem' := fun {a b} ha hb => N.mul_mem ha hb
    one_mem' := hpN
    add_mem' := fun {a b} ha hb => N.add_mem ha hb
    zero_mem' := N.zero_mem
    neg_mem' := fun {a} ha => N.neg_mem ha
  }, fun _ => Iff.rfl, fun x hx => hNstar x.val hx⟩
