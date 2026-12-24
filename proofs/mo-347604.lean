import OMAStatements.S_mo_347604
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_347604

universe v

instance homZero (C : AddBraidedCat.{v}) (X Y : C.Obj) : Zero (C.Hom X Y) := ⟨C.zero X Y⟩
instance homAdd (C : AddBraidedCat.{v}) (X Y : C.Obj) : Add (C.Hom X Y) := ⟨C.add⟩
instance homNeg (C : AddBraidedCat.{v}) (X Y : C.Obj) : Neg (C.Hom X Y) := ⟨C.neg⟩

instance homACG (C : AddBraidedCat.{v}) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero := fun f => by
    show C.add f (C.zero X Y) = f
    rw [C.add_comm]; exact C.zero_add f
  add_comm := C.add_comm
  neg_add_cancel := C.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq' (C : AddBraidedCat.{v}) {X Y : C.Obj} (f g : C.Hom X Y) : C.add f g = f + g := rfl
theorem neg_eq' (C : AddBraidedCat.{v}) {X Y : C.Obj} (f : C.Hom X Y) : C.neg f = -f := rfl
theorem zero_eq' (C : AddBraidedCat.{v}) (X Y : C.Obj) : C.zero X Y = 0 := rfl

theorem eq_zero_of_double {G : Type*} [AddCommGroup G] (a : G) (h : a = a + a) : a = 0 := by
  have := congrArg (fun z => z - a) h
  simp only [sub_self, add_sub_cancel_right] at this
  exact this.symm

theorem comp_zero' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (0 : C.Hom X Y) = 0 := by
  apply eq_zero_of_double
  have := C.comp_add g (0 : C.Hom X Y) 0
  rw [add_eq', add_eq', add_zero] at this
  exact this

theorem zero_comp' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (0 : C.Hom Y Z) f = 0 := by
  apply eq_zero_of_double
  have := C.add_comp (0 : C.Hom Y Z) 0 f
  rw [add_eq', add_eq', add_zero] at this
  exact this

theorem comp_add' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f₁ f₂ : C.Hom X Y) :
    C.comp g (f₁ + f₂) = C.comp g f₁ + C.comp g f₂ := C.comp_add g f₁ f₂

theorem add_comp' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g₁ g₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g₁ + g₂) f = C.comp g₁ f + C.comp g₂ f := C.add_comp g₁ g₂ f

theorem comp_neg' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (-f) = -(C.comp g f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← comp_add', neg_add_cancel, comp_zero']

theorem neg_comp' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (-g) f = -(C.comp g f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_comp', neg_add_cancel, zero_comp']

theorem comp_sub' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f₁ f₂ : C.Hom X Y) :
    C.comp g (f₁ - f₂) = C.comp g f₁ - C.comp g f₂ := by
  rw [sub_eq_add_neg, comp_add', comp_neg', ← sub_eq_add_neg]

theorem sub_comp' (C : AddBraidedCat.{v}) {X Y Z : C.Obj} (g₁ g₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g₁ - g₂) f = C.comp g₁ f - C.comp g₂ f := by
  rw [sub_eq_add_neg, add_comp', neg_comp', ← sub_eq_add_neg]

instance endRing (C : AddBraidedCat.{v}) (X : C.Obj) : Ring (C.Hom X X) :=
  { homACG C X X with
    mul := fun g f => C.comp g f
    one := C.id X
    mul_assoc := fun a b c => C.comp_assoc a b c
    one_mul := C.id_comp
    mul_one := C.comp_id
    left_distrib := C.comp_add
    right_distrib := fun a b c => C.add_comp a b c
    zero_mul := fun f => zero_comp' C f
    mul_zero := fun g => comp_zero' C g }

theorem comp_eq_mul (C : AddBraidedCat.{v}) {X : C.Obj} (g f : C.Hom X X) : C.comp g f = g * f := rfl
theorem id_eq_one (C : AddBraidedCat.{v}) (X : C.Obj) : C.id X = 1 := rfl

theorem tensor_neg_left (C : AddBraidedCat.{v}) {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (-f) g = -(C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero_left
  have h0 : C.tensorHom (0 : C.Hom X₁ Y₁) g = 0 := by
    apply eq_zero_of_double
    have := C.tensor_add_left (0 : C.Hom X₁ Y₁) 0 g
    rw [add_eq', add_eq', add_zero] at this; exact this
  have := C.tensor_add_left (-f) f g
  rw [add_eq', add_eq', neg_add_cancel, h0] at this
  exact this.symm

theorem tensor_neg_right (C : AddBraidedCat.{v}) {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom f (-g) = -(C.tensorHom f g) := by
  apply eq_neg_of_add_eq_zero_left
  have h0 : C.tensorHom f (0 : C.Hom X₂ Y₂) = 0 := by
    apply eq_zero_of_double
    have := C.tensor_add_right f (0 : C.Hom X₂ Y₂) 0
    rw [add_eq', add_eq', add_zero] at this; exact this
  have := C.tensor_add_right f (-g) g
  rw [add_eq', add_eq', neg_add_cancel, h0] at this
  exact this.symm

theorem tensor_sub_left (C : AddBraidedCat.{v}) {X₁ Y₁ X₂ Y₂ : C.Obj} (f₁ f₂ : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (f₁ - f₂) g = C.tensorHom f₁ g - C.tensorHom f₂ g := by
  rw [sub_eq_add_neg, ← add_eq', C.tensor_add_left, add_eq', tensor_neg_left, ← sub_eq_add_neg]

theorem tensor_sub_right (C : AddBraidedCat.{v}) {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g₁ g₂ : C.Hom X₂ Y₂) :
    C.tensorHom f (g₁ - g₂) = C.tensorHom f g₁ - C.tensorHom f g₂ := by
  rw [sub_eq_add_neg, ← add_eq', C.tensor_add_right, add_eq', tensor_neg_right, ← sub_eq_add_neg]

-- cast lemmas
theorem castHom_comp (C : AddBraidedCat.{v}) {X X' Y Y' Z Z' : C.Obj} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    castHom C hX hZ (C.comp g f) = C.comp (castHom C hY hZ g) (castHom C hX hY f) := by
  subst hX hY hZ; rfl

theorem castHom_id (C : AddBraidedCat.{v}) {X X' : C.Obj} (hX : X = X') :
    castHom C hX hX (C.id X) = C.id X' := by subst hX; rfl

theorem castHom_add (C : AddBraidedCat.{v}) {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f g : C.Hom X Y) : castHom C hX hY (f + g) = castHom C hX hY f + castHom C hX hY g := by
  subst hX hY; rfl

theorem castHom_neg (C : AddBraidedCat.{v}) {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : castHom C hX hY (-f) = -(castHom C hX hY f) := by
  subst hX hY; rfl

theorem castHom_sub (C : AddBraidedCat.{v}) {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f g : C.Hom X Y) : castHom C hX hY (f - g) = castHom C hX hY f - castHom C hX hY g := by
  subst hX hY; rfl

theorem castHom_inj (C : AddBraidedCat.{v}) {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f g : C.Hom X Y) (h : castHom C hX hY f = castHom C hX hY g) : f = g := by
  subst hX hY; exact h

theorem cast_congrArg₂ (C : AddBraidedCat.{v}) {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : cast (congrArg₂ C.Hom hX hY) f = castHom C hX hY f := by
  subst hX hY; rfl

theorem cast_congrArg (C : AddBraidedCat.{v}) {P Y Y' : C.Obj} (hY : Y = Y')
    (f : C.Hom P Y) : cast (congrArg (C.Hom P) hY) f = castHom C rfl hY f := by
  subst hY; rfl

theorem castHom_trans (C : AddBraidedCat.{v}) {X X' X'' Y Y' Y'' : C.Obj} (h1 : X = X') (h2 : X' = X'')
    (k1 : Y = Y') (k2 : Y' = Y'') (f : C.Hom X Y) :
    castHom C h2 k2 (castHom C h1 k1 f) = castHom C (h1.trans h2) (k1.trans k2) f := by
  subst h1 h2 k1 k2; rfl


theorem jac_ring {R : Type*} [Ring R] (a b : R) (ha : a*a = 1) (hb : b*b = 1) (hyb : b*(a*b) = a*(b*a)) :
    (1 - a*b)*(1 - a)*(1 + a*b + b*a) = 0 := by
  have ha' : ∀ x, a*(a*x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b*(b*x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hyb' : ∀ x, b*(a*(b*x)) = a*(b*(a*x)) := fun x => by have := congrArg (· * x) hyb; simpa only [mul_assoc] using this
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc, ha, hb, ha', hb', hyb, hyb']
  abel

theorem leib_ring {R : Type*} [Ring R] (a b : R) (ha : a*a = 1) (hb : b*b = 1) (hyb : b*(a*b) = a*(b*a)) :
    (1 - b*a)*(1 - b) = (1 - a*b)*(1 - a) + (1 - b*a)*(1 - b)*a := by
  have ha' : ∀ x, a*(a*x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x, b*(b*x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hyb' : ∀ x, b*(a*(b*x)) = a*(b*(a*x)) := fun x => by have := congrArg (· * x) hyb; simpa only [mul_assoc] using this
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc, ha, hb, ha', hb', hyb, hyb']
  abel

theorem sym_ring {R : Type*} [Ring R] (a b : R) (hyb : b*(a*b) = a*(b*a)) :
    let s := ((1 + a) + (b + a*b)) + (b*a + a*(b*a))
    s = ((1 + b) + a*b) * (1 + a) ∧ s = ((1 + a) + b*a) * (1 + b) ∧
    s = (1 + a) * ((1 + b) + b*a) ∧ s = (1 + b) * ((1 + a) + a*b) := by
  intro s
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [s, add_mul, mul_add, one_mul, mul_one, mul_assoc, hyb] <;> abel


theorem castHom_refl (C : AddBraidedCat.{v}) {X Y : C.Obj} (hX : X = X) (hY : Y = Y) (f : C.Hom X Y) :
    castHom C hX hY f = f := rfl

theorem castHom_symm_left (C : AddBraidedCat.{v}) {X X' Y : C.Obj} (h : X = X') (g : C.Hom X' Y) :
    castHom C h.symm rfl g = C.comp g (castHom C rfl h (C.id X)) := by
  subst h; exact (C.comp_id g).symm

section Cat
variable {C : AddBraidedCat.{v}} (M : BraidedMonoid C)

theorem hexL (A : C.Obj) :
    C.braid (C.tensorObj A A) A =
      C.comp (castHom C rfl (C.tensor_assoc A A A) (braid12 C A)) (braid23 C A) := by
  rw [C.hexagon_left, cast_congrArg, cast_congrArg₂]; rfl

theorem hexR (A : C.Obj) :
    C.braid A (C.tensorObj A A) =
      C.comp (castHom C (C.tensor_assoc A A A) rfl (braid23 C A))
        (castHom C (C.tensor_assoc A A A) (C.tensor_assoc A A A) (braid12 C A)) := by
  rw [C.hexagon_right, cast_congrArg C (C.tensor_assoc A A A).symm,
    cast_congrArg₂ C (C.tensor_assoc A A A) (C.tensor_assoc A A A)]
  have e : castHom C rfl (C.tensor_assoc A A A).symm (C.tensorHom (C.id A) (C.braid A A)) =
      castHom C (C.tensor_assoc A A A) rfl (braid23 C A) := by
    unfold braid23; rw [castHom_trans]
  rw [e]; rfl

theorem idc_eq (A : C.Obj) :
    C.tensorHom (C.id A) (C.braid A A) =
      castHom C (C.tensor_assoc A A A) (C.tensor_assoc A A A) (braid23 C A) := by
  unfold braid23; rw [castHom_trans]; rfl

theorem yb (A : C.Obj) :
    braid12 C A * (braid23 C A * braid12 C A) = braid23 C A * (braid12 C A * braid23 C A) := by
  have h := C.tensor_assoc A A A
  have hn := C.braid_nat (C.braid A A) (C.id A)
  rw [hexL, idc_eq] at hn
  apply castHom_inj C rfl (C.tensor_assoc A A A)
  have e1 : castHom C rfl (C.tensor_assoc A A A) (braid12 C A * (braid23 C A * braid12 C A)) =
      C.comp (C.comp (castHom C rfl (C.tensor_assoc A A A) (braid12 C A)) (braid23 C A)) (braid12 C A) := by
    show castHom C rfl _ (C.comp (braid12 C A) (C.comp (braid23 C A) (braid12 C A))) = _
    rw [castHom_comp C rfl rfl (C.tensor_assoc A A A), C.comp_assoc]; rfl
  have e2 : castHom C rfl (C.tensor_assoc A A A) (braid23 C A * (braid12 C A * braid23 C A)) =
      C.comp (castHom C (C.tensor_assoc A A A) (C.tensor_assoc A A A) (braid23 C A))
        (C.comp (castHom C rfl (C.tensor_assoc A A A) (braid12 C A)) (braid23 C A)) := by
    show castHom C rfl _ (C.comp (braid23 C A) (C.comp (braid12 C A) (braid23 C A))) = _
    rw [castHom_comp C rfl (C.tensor_assoc A A A) (C.tensor_assoc A A A),
      castHom_comp C rfl rfl (C.tensor_assoc A A A)]; rfl
  rw [e1, e2]
  exact hn

def mu3 : C.Hom (C.tensorObj (C.tensorObj M.A M.A) M.A) M.A :=
  C.comp M.mul (C.tensorHom M.mul (C.id M.A))

theorem bracket_eq : braidedBracket M = C.comp M.mul (1 - C.braid M.A M.A) := by
  unfold braidedBracket; rw [add_eq', neg_eq', ← sub_eq_add_neg]; rfl

theorem F4 : C.comp M.mul (C.comp (C.braid M.A M.A) (C.tensorHom M.mul (C.id M.A))) =
    C.comp (mu3 M) (braid12 C M.A * braid23 C M.A) := by
  rw [C.braid_nat, hexL]
  have e : castHom C rfl (C.tensor_assoc M.A M.A M.A) (braid12 C M.A) =
      C.comp (castHom C rfl (C.tensor_assoc M.A M.A M.A) (C.id _)) (braid12 C M.A) := by
    have := castHom_comp C rfl rfl (C.tensor_assoc M.A M.A M.A) (C.id _) (braid12 C M.A)
    rw [C.id_comp] at this; exact this
  rw [e, mu3, M.mul_assoc]
  simp only [C.comp_assoc]; rfl

theorem tens_one_sub (X : C.Obj) (f : C.Hom (C.tensorObj X X) (C.tensorObj X X)) :
    C.tensorHom (1 - f) (C.id X) = 1 - C.tensorHom f (C.id X) := by
  rw [tensor_sub_left]; congr 1; exact C.tensor_id _ _

theorem bracketRight_eq : bracketRight M =
    C.comp (mu3 M) ((1 - braid12 C M.A * braid23 C M.A) * (1 - braid12 C M.A)) := by
  unfold bracketRight
  rw [bracket_eq]
  have e1 : C.tensorHom (C.comp M.mul (1 - C.braid M.A M.A)) (C.id M.A) =
      C.comp (C.tensorHom M.mul (C.id M.A)) (1 - braid12 C M.A) := by
    have := C.tensor_comp M.mul (1 - C.braid M.A M.A) (C.id M.A) (C.id M.A)
    rw [C.comp_id] at this; rw [this, tens_one_sub]; rfl
  rw [e1]
  set c := C.braid M.A M.A
  set P := C.comp (C.tensorHom M.mul (C.id M.A)) (1 - braid12 C M.A)
  calc C.comp (C.comp M.mul (1 - c)) P = C.comp M.mul (C.comp (1 - c) P) := C.comp_assoc _ _ _
    _ = C.comp M.mul P - C.comp M.mul (C.comp c P) := by
        rw [sub_comp', comp_sub']; congr 2; exact C.id_comp P
    _ = C.comp (mu3 M) (1 - braid12 C M.A) - C.comp (mu3 M) (braid12 C M.A * braid23 C M.A * (1 - braid12 C M.A)) := by
        congr 1
        · exact (C.comp_assoc _ _ _).symm
        · rw [show C.comp M.mul (C.comp c P) = C.comp (C.comp M.mul (C.comp c
              (C.tensorHom M.mul (C.id M.A)))) (1 - braid12 C M.A) by simp only [P, C.comp_assoc], F4,
            C.comp_assoc]; rfl
    _ = _ := by rw [← comp_sub']; congr 1; noncomm_ring

theorem bracketLeft_eq : bracketLeft M =
    C.comp (mu3 M) ((1 - braid23 C M.A * braid12 C M.A) * (1 - braid23 C M.A)) := by
  unfold bracketLeft
  rw [bracket_eq]
  set h := C.tensor_assoc M.A M.A M.A
  set c := C.braid M.A M.A
  set K := castHom C rfl h (C.id (C.tensorObj (C.tensorObj M.A M.A) M.A))
  have e1 : C.tensorHom (C.id M.A) (C.comp M.mul (1 - c)) =
      C.comp (C.tensorHom (C.id M.A) M.mul) (1 - C.tensorHom (C.id M.A) c) := by
    have := C.tensor_comp (C.id M.A) (C.id M.A) M.mul (1 - c)
    rw [C.comp_id] at this; rw [this, tensor_sub_right]
    congr 2; exact C.tensor_id _ _
  have e4 : castHom C h.symm h.symm (1 - C.tensorHom (C.id M.A) c) = 1 - braid23 C M.A := by
    rw [castHom_sub]; congr 1; exact castHom_id C h.symm
  have e5 : castHom C h.symm rfl (C.comp (C.tensorHom (C.id M.A) M.mul) (1 - C.tensorHom (C.id M.A) c)) =
      C.comp (C.comp (C.tensorHom (C.id M.A) M.mul) K) (1 - braid23 C M.A) := by
    rw [castHom_comp C h.symm h.symm rfl, e4, castHom_symm_left]
  rw [e1, e5]
  set P := C.comp (C.comp (C.tensorHom (C.id M.A) M.mul) K) (1 - braid23 C M.A)
  have m1 : C.comp M.mul (C.comp (C.tensorHom (C.id M.A) M.mul) K) = mu3 M := by
    rw [mu3, M.mul_assoc]
  have m2 : C.comp c (C.comp (C.tensorHom (C.id M.A) M.mul) K) =
      C.comp (C.tensorHom M.mul (C.id M.A)) (braid23 C M.A * braid12 C M.A) := by
    rw [← C.comp_assoc, C.braid_nat, hexR, C.comp_assoc, C.comp_assoc]
    congr 1
    have q1 : C.comp (castHom C h h (braid12 C M.A)) K = castHom C rfl h (braid12 C M.A) := by
      have := castHom_comp C rfl h h (braid12 C M.A) (C.id _)
      rw [C.comp_id] at this; exact this.symm
    rw [q1]
    have q2 := castHom_comp C rfl h rfl (braid23 C M.A) (braid12 C M.A)
    exact q2.symm
  calc C.comp (C.comp M.mul (1 - c)) P = C.comp M.mul (C.comp (1 - c) P) := C.comp_assoc _ _ _
    _ = C.comp M.mul P - C.comp M.mul (C.comp c P) := by
        rw [sub_comp', comp_sub']; congr 2; exact C.id_comp P
    _ = C.comp (mu3 M) (1 - braid23 C M.A) - C.comp (mu3 M) (braid23 C M.A * braid12 C M.A * (1 - braid23 C M.A)) := by
        congr 1
        · rw [← m1]; simp only [P, C.comp_assoc]
        · rw [show C.comp M.mul (C.comp c P) = C.comp (C.comp M.mul (C.comp c
              (C.comp (C.tensorHom (C.id M.A) M.mul) K))) (1 - braid23 C M.A) by simp only [P, C.comp_assoc], m2]
          simp only [mu3, C.comp_assoc]; rfl
    _ = _ := by rw [← comp_sub']; congr 1; noncomm_ring

theorem c12_sq (hc : C.comp (C.braid M.A M.A) (C.braid M.A M.A) = C.id _) :
    braid12 C M.A * braid12 C M.A = 1 := by
  show C.comp (C.tensorHom (C.braid M.A M.A) (C.id M.A)) (C.tensorHom (C.braid M.A M.A) (C.id M.A)) = C.id _
  rw [← C.tensor_comp, hc, C.comp_id, C.tensor_id]

theorem c23_sq (hc : C.comp (C.braid M.A M.A) (C.braid M.A M.A) = C.id _) :
    braid23 C M.A * braid23 C M.A = 1 := by
  show C.comp (braid23 C M.A) (braid23 C M.A) = C.id _
  unfold braid23
  rw [← castHom_comp, ← C.tensor_comp, hc, C.comp_id, C.tensor_id, castHom_id]

end Cat

end OMA.S_mo_347604

namespace OMA.S_mo_347604

def gadd (a b : Fin 4) : Fin 4 := ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] a b
def gmul (a b : Fin 4) : Fin 4 := ![![0,0,0,0],![0,1,2,3],![0,2,3,1],![0,3,1,2]] a b
def gsig (a : Fin 4) : Fin 4 := ![0,1,3,2] a

def gfCat : AddBraidedCat.{v} where
  Obj := PUnit.{v+1}
  Hom _ _ := ULift.{v} (Fin 4)
  id _ := ⟨1⟩
  comp g f := ⟨gmul g.down f.down⟩
  zero _ _ := ⟨0⟩
  add f g := ⟨gadd f.down g.down⟩
  neg f := f
  comp_assoc := by rintro W X Y Z ⟨h⟩ ⟨g⟩ ⟨f⟩; revert h g f; decide
  id_comp := by rintro X Y ⟨f⟩; revert f; decide
  comp_id := by rintro X Y ⟨f⟩; revert f; decide
  add_assoc := by rintro X Y ⟨f⟩ ⟨g⟩ ⟨h⟩; revert h g f; decide
  add_comm := by rintro X Y ⟨f⟩ ⟨g⟩; revert g f; decide
  zero_add := by rintro X Y ⟨f⟩; revert f; decide
  add_left_neg := by rintro X Y ⟨f⟩; revert f; decide
  comp_add := by rintro X Y Z ⟨g⟩ ⟨f₁⟩ ⟨f₂⟩; revert g f₁ f₂; decide
  add_comp := by rintro X Y Z ⟨g₁⟩ ⟨g₂⟩ ⟨f⟩; revert g₁ g₂ f; decide
  tensorObj _ _ := PUnit.unit
  unitObj := PUnit.unit
  tensor_assoc _ _ _ := rfl
  tensor_unit_left _ := rfl
  tensor_unit_right _ := rfl
  tensorHom f g := ⟨gmul (gsig f.down) (gsig g.down)⟩
  tensor_id _ _ := rfl
  tensor_comp := by
    rintro X₁ Y₁ Z₁ X₂ Y₂ Z₂ ⟨g₁⟩ ⟨f₁⟩ ⟨g₂⟩ ⟨f₂⟩; revert g₁ f₁ g₂ f₂; decide
  tensor_add_left := by rintro X₁ Y₁ X₂ Y₂ ⟨f₁⟩ ⟨f₂⟩ ⟨g⟩; revert f₁ f₂ g; decide
  tensor_add_right := by rintro X₁ Y₁ X₂ Y₂ ⟨f⟩ ⟨g₁⟩ ⟨g₂⟩; revert f g₁ g₂; decide
  braid _ _ := ⟨2⟩
  braidInv _ _ := ⟨3⟩
  braid_inv_left _ _ := rfl
  braid_inv_right _ _ := rfl
  braid_nat := by rintro X₁ Y₁ X₂ Y₂ ⟨f⟩ ⟨g⟩; revert f g; decide
  hexagon_left _ _ _ := rfl
  hexagon_right _ _ _ := rfl

def gfMon : BraidedMonoid (gfCat.{v}) where
  A := PUnit.unit
  mul := ⟨1⟩
  one := ⟨1⟩
  mul_assoc := rfl
  one_mul := rfl
  mul_one := rfl

theorem counterex : ∃ (C : AddBraidedCat.{v}) (M : BraidedMonoid C),
      C.comp (C.braid M.A M.A) (C.braid M.A M.A) ≠ C.id (C.tensorObj M.A M.A) ∧
      C.comp (braidedBracket M) (C.braid M.A M.A) ≠ C.neg (braidedBracket M) ∧
      bracketLeft M ≠ C.add (bracketRight M) (C.comp (bracketLeft M) (braid12 C M.A)) := by
  refine ⟨gfCat, gfMon, ?_, ?_, ?_⟩
  · intro h; have := congrArg ULift.down h; revert this; decide
  · intro h; have := congrArg ULift.down h; revert this; decide
  · intro h; have := congrArg ULift.down h; revert this; decide

end OMA.S_mo_347604

namespace OMA.S_mo_347604

theorem part1 : ∀ (C : AddBraidedCat.{v}) (M : BraidedMonoid C),
      C.comp (C.braid M.A M.A) (C.braid M.A M.A) = C.id (C.tensorObj M.A M.A) →
      let b := braidedBracket M
      let c := C.braid M.A M.A
      let c12 := braid12 C M.A
      let c23 := braid23 C M.A
      let e3 := C.id (C.tensorObj (C.tensorObj M.A M.A) M.A)
      C.comp b c = C.neg b ∧
      C.comp (bracketRight M) (C.add (C.add e3 (C.comp c12 c23)) (C.comp c23 c12)) =
        C.zero (C.tensorObj (C.tensorObj M.A M.A) M.A) M.A ∧
      bracketLeft M = C.add (bracketRight M) (C.comp (bracketLeft M) c12) ∧
      C.comp b (C.add (C.id (C.tensorObj M.A M.A)) c) =
        C.zero (C.tensorObj M.A M.A) M.A := by
  intro C M hc
  dsimp only
  have ha := c12_sq M hc
  have hb := c23_sq M hc
  have hyb := (yb (C := C) M.A).symm
  have hcc : C.braid M.A M.A * C.braid M.A M.A = 1 := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bracket_eq, neg_eq', C.comp_assoc, comp_eq_mul (C := C) (1 - _), ← comp_neg']
    congr 1
    rw [sub_mul, hcc, one_mul]; abel
  · rw [bracketRight_eq, C.comp_assoc, add_eq', add_eq', comp_eq_mul, comp_eq_mul, comp_eq_mul,
      id_eq_one, jac_ring _ _ ha hb hyb, zero_eq']
    exact comp_zero' C _
  · rw [bracketLeft_eq, bracketRight_eq, C.comp_assoc, add_eq', ← comp_add', comp_eq_mul]
    congr 1
    exact leib_ring _ _ ha hb hyb
  · rw [bracket_eq, C.comp_assoc, add_eq', id_eq_one, comp_eq_mul, zero_eq']
    have : (1 - C.braid M.A M.A) * (1 + C.braid M.A M.A) = 0 := by
      rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hcc]; abel
    rw [this]; exact comp_zero' C _

theorem part2a : ∀ (C : AddBraidedCat.{v}) (M : BraidedMonoid C),
      (C.comp M.mul (C.braid M.A M.A) = M.mul →
        C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A))
          (C.neg (C.comp (C.braid M.A M.A) (C.braid M.A M.A)))) =
          C.zero (C.tensorObj M.A M.A) M.A) ∧
      C.add (C.comp (braidedBracket M) (C.braid M.A M.A)) (braidedBracket M) =
        C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A))
          (C.neg (C.comp (C.braid M.A M.A) (C.braid M.A M.A)))) := by
  intro C M
  refine ⟨fun h => ?_, ?_⟩
  · rw [add_eq', neg_eq', comp_add', comp_neg', ← C.comp_assoc, h, h, C.comp_id, zero_eq']
    exact add_neg_cancel _
  · rw [bracket_eq, add_eq', neg_eq', id_eq_one, comp_eq_mul (C := C) (C.braid M.A M.A), C.comp_assoc,
      ← comp_add', comp_eq_mul]
    congr 1
    show _ = 1 + -(C.braid M.A M.A * C.braid M.A M.A)
    noncomm_ring

theorem part4 : ∀ (C : AddBraidedCat.{v}) (X : C.Obj),
      let e3 := C.id (C.tensorObj (C.tensorObj X X) X)
      let c12 := braid12 C X
      let c23 := braid23 C X
      let s3 := quantumSym3 C X
      s3 = C.comp (C.add (C.add e3 c23) (C.comp c12 c23)) (C.add e3 c12) ∧
      s3 = C.comp (C.add (C.add e3 c12) (C.comp c23 c12)) (C.add e3 c23) ∧
      s3 = C.comp (C.add e3 c12) (C.add (C.add e3 c23) (C.comp c23 c12)) ∧
      s3 = C.comp (C.add e3 c23) (C.add (C.add e3 c12) (C.comp c12 c23)) := by
  intro C X
  have h := sym_ring (braid12 C X) (braid23 C X) (yb (C := C) X).symm
  exact h

end OMA.S_mo_347604

namespace OMA.S_mo_347604

theorem eq_zero_of_double3 {G : Type*} [AddCommGroup G] (a : G) (h : a = a + a) : a = 0 := by
  have := congrArg (fun z => z - a) h
  simp only [sub_self, add_sub_cancel_right] at this
  exact this.symm

instance rZero (R : CommRingObj.{v}) : Zero R.Carrier := ⟨R.zero⟩
instance rAdd (R : CommRingObj.{v}) : Add R.Carrier := ⟨R.add⟩
instance rNeg (R : CommRingObj.{v}) : Neg R.Carrier := ⟨R.neg⟩
instance rMul (R : CommRingObj.{v}) : Mul R.Carrier := ⟨R.mul⟩
instance rOne (R : CommRingObj.{v}) : One R.Carrier := ⟨R.one⟩

instance rAG (R : CommRingObj.{v}) : AddCommGroup R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by
    show R.add a R.zero = a
    rw [R.add_comm]; exact R.zero_add a
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem r_right_distrib (R : CommRingObj.{v}) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]

theorem r_mul_zero (R : CommRingObj.{v}) (a : R.Carrier) : R.mul a 0 = 0 := by
  apply eq_zero_of_double3
  have := R.left_distrib a 0 0
  rw [show R.add (0 : R.Carrier) 0 = 0 + 0 from rfl, add_zero] at this
  exact this

instance rCR (R : CommRingObj.{v}) : CommRing R.Carrier :=
  { rAG R with
    mul := R.mul
    one := R.one
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := fun a => by
      show R.mul a R.one = a
      rw [R.mul_comm]; exact R.one_mul a
    left_distrib := R.left_distrib
    right_distrib := r_right_distrib R
    zero_mul := fun a => by
      show R.mul 0 a = 0
      rw [R.mul_comm]; exact r_mul_zero R a
    mul_zero := r_mul_zero R
    mul_comm := R.mul_comm }

theorem radd_eq (R : CommRingObj.{v}) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem rmul_eq (R : CommRingObj.{v}) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem rneg_eq (R : CommRingObj.{v}) (a : R.Carrier) : R.neg a = -a := rfl
theorem rone_eq (R : CommRingObj.{v}) : R.one = 1 := rfl
theorem rzero_eq (R : CommRingObj.{v}) : R.zero = 0 := rfl

section Q
variable {R : CommRingObj.{v}} {I : Type v} (q : I → I → R.Carrier)

def crSetoid : Setoid (FreeAlg R I) :=
  ⟨CommRel q, ⟨CommRel.refl, CommRel.symm, CommRel.trans⟩⟩

abbrev QQ := Quotient (crSetoid q)

def piQ (x : FreeAlg R I) : QQ q := Quotient.mk _ x

instance qAdd : Add (QQ q) :=
  ⟨Quotient.map₂ fAdd (fun _ _ h1 _ _ h2 => CommRel.add_congr h1 h2)⟩
instance qZero : Zero (QQ q) := ⟨piQ q []⟩

instance qACM : AddCommMonoid (QQ q) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (piQ q) (List.append_assoc a b c)
  zero_add := by
    rintro ⟨a⟩
    rfl
  add_zero := by
    rintro ⟨a⟩
    exact congrArg (piQ q) (List.append_nil a)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (CommRel.add_comm a b)
  nsmul := nsmulRec

theorem piQ_append (x y : FreeAlg R I) : piQ q (x ++ y) = piQ q x + piQ q y := rfl
theorem piQ_cons (p : R.Carrier × List I) (x : FreeAlg R I) :
    piQ q (p :: x) = piQ q [p] + piQ q x := rfl
theorem piQ_nil : piQ q ([] : FreeAlg R I) = 0 := rfl
theorem piQ_sound {x y : FreeAlg R I} (h : CommRel q x y) : piQ q x = piQ q y := Quotient.sound h
theorem piQ_exact {x y : FreeAlg R I} (h : piQ q x = piQ q y) : CommRel q x y := Quotient.exact h

def tQ (r : R.Carrier) (w : List I) : QQ q := piQ q [(r, w)]

theorem tQ_add (r s : R.Carrier) (w : List I) : tQ q (r + s) w = tQ q r w + tQ q s w :=
  (piQ_sound q (CommRel.add_combine r s w)).symm

theorem tQ_zero (w : List I) : tQ q 0 w = 0 := piQ_sound q (CommRel.add_zero_term w)

theorem tQ_congr {r s : R.Carrier} {w w' : List I} (h1 : r = s) (h2 : w = w') :
    tQ q r w = tQ q s w' := by subst h1; subst h2; rfl

theorem piQ_neg (z : FreeAlg R I) : piQ q (fNeg z) + piQ q z = 0 := by
  induction z with
  | nil => rfl
  | cons p z ih =>
    show (tQ q (R.neg p.1) p.2 + piQ q (fNeg z)) + (tQ q p.1 p.2 + piQ q z) = 0
    rw [add_add_add_comm, ih, add_zero, ← tQ_add]
    rw [show R.neg p.1 + p.1 = 0 from neg_add_cancel p.1]
    exact tQ_zero q _

theorem tQ_swap (r : R.Carrier) (w1 w2 : List I) (i j : I) :
    tQ q r (w1 ++ i :: j :: w2) = tQ q (r * q i j) (w1 ++ j :: i :: w2) := by
  have h := piQ_sound q (CommRel.mul_congr (CommRel.mul_congr (CommRel.refl [(r, w1)])
    (CommRel.comm_gen (q := q) i j)) (CommRel.refl [(R.one, w2)]))
  simp only [fMul, fBraidedComm, fGen, fAdd, fNeg, wordBraid, wordBraid1, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, List.singleton_append, List.append_assoc] at h
  rw [piQ_cons] at h
  change tQ q _ _ + tQ q _ _ = piQ q [] at h
  rw [piQ_nil] at h
  calc tQ q r (w1 ++ i :: j :: w2)
      = tQ q (R.mul (R.mul r (R.mul R.one R.one)) R.one) (w1 ++ i :: j :: w2) + 0 := by
        rw [add_zero]; apply tQ_congr q _ rfl
        simp only [rmul_eq, rone_eq]; ring
    _ = tQ q (R.mul (R.mul r (R.mul R.one R.one)) R.one) (w1 ++ i :: j :: w2) +
        (tQ q (R.mul (R.mul r (R.neg (R.mul (R.mul R.one R.one)
          (R.mul (R.mul (q i j) R.one) R.one)))) R.one) (w1 ++ j :: i :: w2) +
         tQ q (r * q i j) (w1 ++ j :: i :: w2)) := by
        rw [← tQ_add, ← tQ_zero q (w1 ++ j :: i :: w2)]
        congr 1
        apply tQ_congr q _ rfl
        simp only [rmul_eq, rone_eq, rneg_eq]; ring
    _ = tQ q (r * q i j) (w1 ++ j :: i :: w2) := by
        rw [← add_assoc, h, zero_add]

end Q

end OMA.S_mo_347604

namespace OMA.S_mo_347604
section Q2
variable {R : CommRingObj.{v}} {I : Type v} (q : I → I → R.Carrier)

theorem tQ_move (a : I) (v : List I) : ∀ (r : R.Carrier) (w1 w2 : List I),
    tQ q r (w1 ++ a :: (v ++ w2)) = tQ q (r * wordBraid1 q a v) (w1 ++ v ++ a :: w2) := by
  induction v with
  | nil =>
    intro r w1 w2
    apply tQ_congr q
    · show r = r * R.one
      rw [rone_eq, mul_one]
    · simp
  | cons b v ih =>
    intro r w1 w2
    rw [show w1 ++ a :: (b :: v ++ w2) = w1 ++ a :: b :: (v ++ w2) by simp, tQ_swap,
      show w1 ++ b :: a :: (v ++ w2) = (w1 ++ [b]) ++ a :: (v ++ w2) by simp, ih]
    apply tQ_congr q
    · show _ = r * R.mul (q a b) (wordBraid1 q a v)
      rw [rmul_eq]; ring
    · simp

theorem tQ_star (u : List I) : ∀ (r : R.Carrier) (w1 v w2 : List I),
    tQ q r (w1 ++ u ++ v ++ w2) = tQ q (r * wordBraid q u v) (w1 ++ v ++ u ++ w2) := by
  induction u with
  | nil =>
    intro r w1 v w2
    apply tQ_congr q
    · show r = r * R.one
      rw [rone_eq, mul_one]
    · simp
  | cons a u ih =>
    intro r w1 v w2
    rw [show w1 ++ a :: u ++ v ++ w2 = (w1 ++ [a]) ++ u ++ v ++ w2 by simp, ih,
      show w1 ++ [a] ++ v ++ u ++ w2 = w1 ++ a :: (v ++ (u ++ w2)) by simp, tQ_move]
    apply tQ_congr q
    · show _ = r * R.mul (wordBraid1 q a v) (wordBraid q u v)
      rw [rmul_eq]; ring
    · simp

theorem piQ_mul_swap (x y : FreeAlg R I) :
    piQ q (fMul x y) = piQ q (x.flatMap (fun p =>
      y.map (fun t => (R.mul (R.mul p.1 t.1) (wordBraid q p.2 t.2), t.2 ++ p.2)))) := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    unfold fMul at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, piQ_append, piQ_append, ih]
    congr 1
    clear ih
    induction y with
    | nil => rfl
    | cons t y ihy =>
      have := tQ_star q p.2 (R.mul p.1 t.1) [] t.2 []
      simp only [List.nil_append, List.append_nil] at this
      rw [List.map_cons, List.map_cons]
      show tQ q _ _ + piQ q (List.map _ y) = tQ q _ _ + piQ q (List.map _ y)
      rw [ihy, this]; rfl

theorem piQ_bc (x y : FreeAlg R I) : piQ q (fBraidedComm q x y) = 0 := by
  unfold fBraidedComm fAdd
  rw [piQ_append, piQ_mul_swap, add_comm]
  exact piQ_neg q _

theorem full_of_comm {x y : FreeAlg R I} (h : CommRel q x y) : FullCommRel q x y := by
  induction h with
  | refl x => exact FullCommRel.refl x
  | symm _ ih => exact FullCommRel.symm ih
  | trans _ _ ih1 ih2 => exact FullCommRel.trans ih1 ih2
  | add_congr _ _ ih1 ih2 => exact FullCommRel.add_congr ih1 ih2
  | mul_congr _ _ ih1 ih2 => exact FullCommRel.mul_congr ih1 ih2
  | add_comm x y => exact FullCommRel.add_comm x y
  | add_zero_term w => exact FullCommRel.add_zero_term w
  | add_combine r s w => exact FullCommRel.add_combine r s w
  | comm_gen i j => exact FullCommRel.comm_all _ _

theorem comm_of_full {x y : FreeAlg R I} (h : FullCommRel q x y) : CommRel q x y := by
  induction h with
  | refl x => exact CommRel.refl x
  | symm _ ih => exact CommRel.symm ih
  | trans _ _ ih1 ih2 => exact CommRel.trans ih1 ih2
  | add_congr _ _ ih1 ih2 => exact CommRel.add_congr ih1 ih2
  | mul_congr _ _ ih1 ih2 => exact CommRel.mul_congr ih1 ih2
  | add_comm x y => exact CommRel.add_comm x y
  | add_zero_term w => exact CommRel.add_zero_term w
  | add_combine r s w => exact CommRel.add_combine r s w
  | comm_all x y => exact piQ_exact q (piQ_bc q x y)

theorem collapse (i j : I) : CommRel q
    (fScale (R.add R.one (R.neg (R.mul (q i j) (q j i)))) (fMul (fGen i) (fGen j))) [] := by
  apply piQ_exact q
  have hs : ∀ r : R.Carrier, tQ q r [i, j] = tQ q (r * q i j * q j i) [i, j] := by
    intro r
    have h1 := tQ_swap q r [] [] i j
    have h2 := tQ_swap q (r * q i j) [] [] j i
    simp only [List.nil_append] at h1 h2
    rw [h1, h2]
  show tQ q (R.mul (R.add R.one (R.neg (R.mul (q i j) (q j i)))) (R.mul R.one R.one)) ([i] ++ [j]) = 0
  simp only [radd_eq, rmul_eq, rneg_eq, rone_eq, List.singleton_append]
  rw [show (1 + -(q i j * q j i)) * (1 * 1) = 1 + -(q i j * q j i) by ring, tQ_add, hs 1, ← tQ_add,
    show 1 * q i j * q j i + -(q i j * q j i) = 0 by ring]
  exact tQ_zero q _

end Q2
end OMA.S_mo_347604

namespace OMA.S_mo_347604

instance aZero {R : CommRingObj.{v}} (A : RAlg R) : Zero A.Carrier := ⟨A.zero⟩
instance aAdd {R : CommRingObj.{v}} (A : RAlg R) : Add A.Carrier := ⟨A.add⟩
instance aNeg {R : CommRingObj.{v}} (A : RAlg R) : Neg A.Carrier := ⟨A.neg⟩

instance aAG {R : CommRingObj.{v}} (A : RAlg R) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

section U
variable {R : CommRingObj.{v}} {I : Type v} {A : RAlg R}

theorem aadd_eq (a b : A.Carrier) : A.add a b = a + b := rfl
theorem azero_eq : A.zero = 0 := rfl

theorem a_mul_zero (a : A.Carrier) : A.mul a 0 = 0 := by
  apply eq_zero_of_double3
  have := A.left_distrib a 0 0
  rw [aadd_eq, aadd_eq, add_zero] at this
  exact this

theorem a_zero_mul (a : A.Carrier) : A.mul 0 a = 0 := by
  apply eq_zero_of_double3
  have := A.right_distrib 0 0 a
  rw [aadd_eq, aadd_eq, add_zero] at this
  exact this

theorem a_neg_smul (r : R.Carrier) (a : A.Carrier) : A.smul (-r) a = -(A.smul r a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← aadd_eq, ← A.add_smul, radd_eq, neg_add_cancel]
  exact A.zero_smul a

theorem eval_append (f : I → A.Carrier) (x y : FreeAlg R I) :
    evalFree f (x ++ y) = evalFree f x + evalFree f y := by
  induction x with
  | nil => exact (zero_add _).symm
  | cons p x ih =>
    obtain ⟨r, w⟩ := p
    show A.smul r (evalWord f w) + evalFree f (x ++ y) = (A.smul r (evalWord f w) + evalFree f x) + evalFree f y
    rw [ih, add_assoc]

theorem evalWord_append (f : I → A.Carrier) (u v : List I) :
    evalWord f (u ++ v) = A.mul (evalWord f u) (evalWord f v) := by
  induction u with
  | nil => exact (A.one_mul _).symm
  | cons i u ih =>
    show A.mul (f i) (evalWord f (u ++ v)) = A.mul (A.mul (f i) (evalWord f u)) (evalWord f v)
    rw [ih, A.mul_assoc]

theorem eval_map (f : I → A.Carrier) (p : R.Carrier × List I) (y : FreeAlg R I) :
    evalFree f (y.map (fun t => (R.mul p.1 t.1, p.2 ++ t.2))) =
      A.smul p.1 (A.mul (evalWord f p.2) (evalFree f y)) := by
  induction y with
  | nil =>
    show (0 : A.Carrier) = A.smul p.1 (A.mul (evalWord f p.2) 0)
    rw [a_mul_zero]; exact (A.smul_zero _).symm
  | cons t y ih =>
    obtain ⟨s, w⟩ := t
    rw [List.map_cons]
    show A.smul (R.mul p.1 s) (evalWord f (p.2 ++ w)) + evalFree f (List.map _ y) =
      A.smul p.1 (A.mul (evalWord f p.2) (A.smul s (evalWord f w) + evalFree f y))
    rw [ih, evalWord_append, show A.smul s (evalWord f w) + evalFree f y =
      A.add (A.smul s (evalWord f w)) (evalFree f y) from rfl, A.left_distrib, A.smul_add, A.mul_smul, A.smul_mul_right]
    rfl

theorem eval_mul (f : I → A.Carrier) (x y : FreeAlg R I) :
    evalFree f (fMul x y) = A.mul (evalFree f x) (evalFree f y) := by
  induction x with
  | nil => exact (a_zero_mul _).symm
  | cons p x ih =>
    unfold fMul at ih ⊢
    rw [List.flatMap_cons, eval_append, ih, eval_map]
    obtain ⟨r, w⟩ := p
    show _ = A.mul (A.add (A.smul r (evalWord f w)) (evalFree f x)) (evalFree f y)
    rw [A.right_distrib, A.smul_mul_left]; rfl

theorem eval_respects (q : I → I → R.Carrier) (f : I → A.Carrier)
    (hf : ∀ i j, A.mul (f i) (f j) = A.smul (q i j) (A.mul (f j) (f i)))
    {x y : FreeAlg R I} (h : CommRel q x y) : evalFree f x = evalFree f y := by
  induction h with
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => unfold fAdd; rw [eval_append, eval_append, ih1, ih2]
  | mul_congr _ _ ih1 ih2 => rw [eval_mul, eval_mul, ih1, ih2]
  | add_comm x y => unfold fAdd; rw [eval_append, eval_append, add_comm]
  | add_zero_term w =>
    show A.smul R.zero (evalWord f w) + 0 = 0
    rw [A.zero_smul, add_zero]; rfl
  | add_combine r s w =>
    show A.smul r (evalWord f w) + (A.smul s (evalWord f w) + 0) = A.smul (R.add r s) (evalWord f w) + 0
    rw [A.add_smul, add_zero, add_zero]; rfl
  | comm_gen i j =>
    show A.smul (R.mul R.one R.one) (A.mul (f i) (A.mul (f j) A.one)) +
      (A.smul (R.neg (R.mul (R.mul R.one R.one) (R.mul (R.mul (q i j) R.one) R.one)))
        (A.mul (f j) (A.mul (f i) A.one)) + 0) = 0
    rw [A.mul_one, A.mul_one, rneg_eq, a_neg_smul, hf,
      show R.mul (R.mul R.one R.one) (R.mul (R.mul (q i j) R.one) R.one) = q i j by
        simp only [rmul_eq, rone_eq]; ring,
      show R.mul R.one R.one = R.one by simp only [rmul_eq, rone_eq]; ring, A.one_smul]
    abel

theorem eval_unique (q : I → I → R.Carrier) (f : I → A.Carrier) (g : FreeAlg R I → A.Carrier)
    (h0 : g [] = A.zero) (h1 : g [(R.one, [])] = A.one)
    (hadd : ∀ x y, g (fAdd x y) = A.add (g x) (g y))
    (hsm : ∀ r x, g (fScale r x) = A.smul r (g x))
    (hmul : ∀ x y, g (fMul x y) = A.mul (g x) (g y))
    (hgen : ∀ i, g (fGen i) = f i) : ∀ x, g x = evalFree f x := by
  have hw : ∀ w, g [(R.one, w)] = evalWord f w := by
    intro w
    induction w with
    | nil => exact h1
    | cons i w ih =>
      have e : ([(R.one, i :: w)] : FreeAlg R I) = fMul (fGen i) [(R.one, w)] := by
        simp only [fMul, fGen, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.singleton_append, rmul_eq, rone_eq, mul_one]
      rw [e, hmul, hgen, ih]; rfl
  have ht : ∀ r w, g [(r, w)] = A.smul r (evalWord f w) := by
    intro r w
    have e : ([(r, w)] : FreeAlg R I) = fScale r [(R.one, w)] := by
      simp only [fScale, List.map_cons, List.map_nil, rmul_eq, rone_eq, mul_one]
    rw [e, hsm, hw]
  intro x
  induction x with
  | nil => exact h0
  | cons p x ih =>
    obtain ⟨r, w⟩ := p
    have := hadd [(r, w)] x
    rw [ht, ih] at this
    exact this

end U

end OMA.S_mo_347604

namespace OMA.S_mo_347604

section QP
variable (R : CommRingObj.{v})

abbrev VV := ℕ → ℕ → R.Carrier

abbrev EE := Module.End R.Carrier (VV R)

abbrev endAlg : RAlg R where
  Carrier := EE R
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r • a
  mul := fun a b => a * b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_zero := fun r => smul_zero r
  zero_smul := fun a => zero_smul R.Carrier a
  one_smul := fun a => one_smul R.Carrier a
  smul_add := fun r a b => smul_add r a b
  add_smul := fun r s a => add_smul r s a
  mul_smul := fun r s a => mul_smul r s a
  smul_mul_left := fun r a b => smul_mul_assoc r a b
  smul_mul_right := fun r a b => mul_smul_comm r a b

def opX : Module.End R.Carrier (VV R) where
  toFun := fun φ i j => φ (i + 1) j
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def opY (c : R.Carrier) : Module.End R.Carrier (VV R) where
  toFun := fun φ i j => c ^ i * φ i (j + 1)
  map_add' := by
    intro φ ψ; funext i j; simp only [Pi.add_apply, mul_add]
  map_smul' := by
    intro r φ; funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def fQ (c : R.Carrier) : ULift.{v} Bool → (endAlg R).Carrier := fun i => cond i.down (opY R c) (opX R)

def qP (q₀ q₀Inv : R.Carrier) : ULift.{v} Bool → ULift.{v} Bool → R.Carrier := fun i j =>
  match i.down, j.down with
  | false, true => q₀
  | true, false => q₀Inv
  | _, _ => R.one

theorem fQ_rel (q₀ q₀Inv : R.Carrier) (hq : R.mul q₀ q₀Inv = R.one) :
    ∀ i j, (endAlg R).mul (fQ R q₀ i) (fQ R q₀ j) =
      (endAlg R).smul (qP R q₀ q₀Inv i j) ((endAlg R).mul (fQ R q₀ j) (fQ R q₀ i)) := by
  have hq' : q₀ * q₀Inv = 1 := hq
  rintro ⟨i⟩ ⟨j⟩
  cases i <;> cases j
  · exact (one_smul R.Carrier ((opX R : EE R) * opX R)).symm
  · apply LinearMap.ext; intro φ; funext a b
    show q₀ ^ (a + 1) * φ (a + 1) (b + 1) = q₀ * (q₀ ^ a * φ (a + 1) (b + 1))
    ring
  · apply LinearMap.ext; intro φ; funext a b
    show q₀ ^ a * φ (a + 1) (b + 1) = q₀Inv * (q₀ ^ (a + 1) * φ (a + 1) (b + 1))
    rw [pow_succ]
    calc q₀ ^ a * φ (a + 1) (b + 1) = q₀ ^ a * (q₀ * q₀Inv) * φ (a + 1) (b + 1) := by rw [hq', mul_one]
      _ = _ := by ring
  · exact (one_smul R.Carrier ((opY R q₀ : EE R) * opY R q₀)).symm

theorem evw_false (c : R.Carrier) (φ : VV R) (a : ℕ) (w : List (ULift.{v} Bool)) : ∀ i j,
    (evalWord (A := endAlg R) (fQ R c) (List.replicate a (ULift.up false) ++ w) : EE R) φ i j =
      (evalWord (A := endAlg R) (fQ R c) w : EE R) φ (i + a) j := by
  induction a with
  | zero => intro i j; rfl
  | succ a ih =>
    intro i j
    rw [List.replicate_succ, List.cons_append]
    show (evalWord (A := endAlg R) (fQ R c) (List.replicate a (ULift.up false) ++ w) : EE R) φ (i + 1) j = _
    rw [ih, show i + 1 + a = i + (a + 1) by omega]

theorem evw_true (c : R.Carrier) (φ : VV R) (b : ℕ) : ∀ i j,
    (evalWord (A := endAlg R) (fQ R c) (List.replicate b (ULift.up true)) : EE R) φ i j =
      c ^ (i * b) * φ i (j + b) := by
  induction b with
  | zero => intro i j; show φ i j = c ^ (i * 0) * φ i (j + 0); simp
  | succ b ih =>
    intro i j
    rw [List.replicate_succ]
    show c ^ i * (evalWord (A := endAlg R) (fQ R c) (List.replicate b (ULift.up true)) : EE R) φ i (j + 1) = _
    rw [ih, show j + 1 + b = j + (b + 1) by omega, show i * (b + 1) = i * b + i by ring, pow_add]
    ring

theorem qplane_sep (hne : R.one ≠ R.zero) (q₀ q₀Inv : R.Carrier) (hq : R.mul q₀ q₀Inv = R.one)
    (a b a' b' : ℕ) (h : CommRel (qP R q₀ q₀Inv) (qPlaneMonomial R a b) (qPlaneMonomial R a' b')) :
    a = a' ∧ b = b' := by
  have he := eval_respects (A := endAlg R) (qP R q₀ q₀Inv) (fQ R q₀) (fQ_rel R q₀ q₀Inv hq) h
  let δ : VV R := fun x y => if x = a ∧ y = b then 1 else 0
  have hv : ∀ a b : ℕ, (evalFree (A := endAlg R) (fQ R q₀) (qPlaneMonomial R a b) : EE R) δ 0 0 =
      q₀ ^ (a * b) * δ a b := by
    intro a b
    show ((1 : R.Carrier) • (evalWord (A := endAlg R) (fQ R q₀)
      (List.replicate a (ULift.up false) ++ List.replicate b (ULift.up true)) : EE R) + 0) δ 0 0 = _
    rw [add_zero, one_smul, evw_false, evw_true]
    simp only [zero_add]
  have := congrArg (fun T : EE R => T δ 0 0) he
  simp only [hv] at this
  have hpow : q₀ ^ (a * b) ≠ 0 := by
    intro h0
    apply hne
    have hq' : q₀ * q₀Inv = 1 := hq
    calc R.one = (q₀ * q₀Inv) ^ (a * b) := by rw [hq', one_pow]; rfl
      _ = q₀ ^ (a * b) * q₀Inv ^ (a * b) := mul_pow _ _ _
      _ = R.zero := by rw [h0, zero_mul]; rfl
  by_contra hc
  have hd : δ a' b' = 0 := by
    simp only [δ]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨h1.symm, h2.symm⟩
  have hd1 : δ a b = 1 := by simp [δ]
  rw [hd, hd1, mul_zero, mul_one] at this
  exact hpow this

end QP

end OMA.S_mo_347604

theorem OMA.solution : type_of% @OMA.S_mo_347604.main := by
  refine ⟨OMA.S_mo_347604.part1, ⟨OMA.S_mo_347604.part2a, OMA.S_mo_347604.counterex⟩, ?_,
    OMA.S_mo_347604.part4⟩
  intro R
  refine ⟨fun I q => ⟨fun x y => ⟨OMA.S_mo_347604.full_of_comm q, OMA.S_mo_347604.comm_of_full q⟩,
    fun A f hf => ⟨fun x y h => OMA.S_mo_347604.eval_respects q f hf h,
      fun g _ h0 h1 hadd hsm hmul hgen => OMA.S_mo_347604.eval_unique q f g h0 h1 hadd hsm hmul hgen⟩,
    fun i j => OMA.S_mo_347604.collapse q i j⟩, ?_⟩
  intro hne q0 q0Inv hq
  intro qPlane a b a' b' h
  exact OMA.S_mo_347604.qplane_sep R hne q0 q0Inv hq a b a' b' h
