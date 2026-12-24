import OMAStatements.S_mo_327444
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8G

open OMA.S_mo_327444

universe u

instance s1Zero (D : S1DGA.{u}) : Zero D.A := ⟨D.zero⟩
instance s1Add (D : S1DGA.{u}) : Add D.A := ⟨D.add⟩
instance s1Neg (D : S1DGA.{u}) : Neg D.A := ⟨D.neg⟩

instance s1AddGrp (D : S1DGA.{u}) : AddCommGroup D.A where
  add_assoc := D.add_assoc
  zero_add := D.zero_add
  add_zero := fun x => by
    show D.add x D.zero = x
    rw [D.add_comm]; exact D.zero_add x
  add_comm := D.add_comm
  neg_add_cancel := D.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma s1_zero_mul (D : S1DGA.{u}) (x : D.A) : D.mul D.zero x = D.zero := by
  have h : D.mul D.zero x = D.mul D.zero x + D.mul D.zero x := by
    have := D.right_distrib D.zero D.zero x
    rw [D.zero_add] at this
    exact this
  have : D.mul D.zero x = (0 : D.A) := by
    have h2 := congrArg (fun z => z - D.mul D.zero x) h
    simp only [sub_self, add_sub_cancel_right] at h2
    exact h2.symm
  exact this

lemma s1_mul_zero (D : S1DGA.{u}) (x : D.A) : D.mul x D.zero = D.zero := by
  have h : D.mul x D.zero = D.mul x D.zero + D.mul x D.zero := by
    have := D.left_distrib x D.zero D.zero
    rw [D.zero_add] at this
    exact this
  have : D.mul x D.zero = (0 : D.A) := by
    have h2 := congrArg (fun z => z - D.mul x D.zero) h
    simp only [sub_self, add_sub_cancel_right] at h2
    exact h2.symm
  exact this

instance s1Ring (D : S1DGA.{u}) : Ring D.A :=
  { s1AddGrp D with
    mul := D.mul
    one := D.one
    mul_assoc := D.mul_assoc
    one_mul := D.one_mul
    mul_one := D.mul_one
    left_distrib := D.left_distrib
    right_distrib := D.right_distrib
    zero_mul := s1_zero_mul D
    mul_zero := s1_mul_zero D }

variable {D : S1DGA.{u}}

lemma add_cv (x y : D.A) : D.add x y = x + y := rfl
lemma neg_cv (x : D.A) : D.neg x = -x := rfl
lemma mul_cv (x y : D.A) : D.mul x y = x * y := rfl
lemma zero_cv : D.zero = (0 : D.A) := rfl
lemma one_cv : D.one = (1 : D.A) := rfl
lemma sub_cv (x y : D.A) : sub D x y = x - y := (sub_eq_add_neg x y).symm
lemma lie_cv (x : D.A) : lie D x = D.d (D.iota x) + D.iota (D.d x) := rfl

lemma d_add' (x y : D.A) : D.d (x + y) = D.d x + D.d y := D.d_add x y
lemma i_add' (x y : D.A) : D.iota (x + y) = D.iota x + D.iota y := D.iota_add x y

lemma d_zero' : D.d (0 : D.A) = 0 := by
  have h := d_add' (D := D) 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun z => z - D.d 0) h
  simp only [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

lemma i_zero' : D.iota (0 : D.A) = 0 := D.iota_deg0 (D.deg_zero 0)

lemma d_neg' (x : D.A) : D.d (-x) = -D.d x := by
  have h := d_add' (D := D) (-x) x
  rw [neg_add_cancel, d_zero'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma i_neg' (x : D.A) : D.iota (-x) = -D.iota x := by
  have h := i_add' (D := D) (-x) x
  rw [neg_add_cancel, i_zero'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma d_sub' (x y : D.A) : D.d (x - y) = D.d x - D.d y := by
  rw [sub_eq_add_neg, d_add', d_neg', ← sub_eq_add_neg]

lemma i_sub' (x y : D.A) : D.iota (x - y) = D.iota x - D.iota y := by
  rw [sub_eq_add_neg, i_add', i_neg', ← sub_eq_add_neg]

lemma dd' (x : D.A) : D.d (D.d x) = 0 := D.d_sq x
lemma ii' (x : D.A) : D.iota (D.iota x) = 0 := D.iota_sq x

lemma dm0 {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) (hp : p % 2 = 0) :
    D.d (x * y) = D.d x * y + x * D.d y := by
  have := D.d_mul (y := y) hx
  rw [if_neg (by omega)] at this
  exact this

lemma dm1 {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) (hp : p % 2 = 1) :
    D.d (x * y) = D.d x * y - x * D.d y := by
  have := D.d_mul (y := y) hx
  rw [if_pos hp] at this
  rw [sub_eq_add_neg]
  exact this

lemma im0 {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) (hp : p % 2 = 0) :
    D.iota (x * y) = D.iota x * y + x * D.iota y := by
  have := D.iota_mul (y := y) hx
  rw [if_neg (by omega)] at this
  exact this

lemma im1 {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) (hp : p % 2 = 1) :
    D.iota (x * y) = D.iota x * y - x * D.iota y := by
  have := D.iota_mul (y := y) hx
  rw [if_pos hp] at this
  rw [sub_eq_add_neg]
  exact this

lemma gcomm {p q : Nat} {x y : D.A} (hx : D.Deg p x) (hy : D.Deg q y) (h : p % 2 = 0 ∨ q % 2 = 0) :
    x * y = y * x := by
  have := D.graded_comm hx hy
  rw [if_neg (by omega)] at this
  exact this

lemma lie_add' (x y : D.A) : lie D (x + y) = lie D x + lie D y := by
  simp only [lie_cv, d_add', i_add']; abel

lemma lie_neg' (x : D.A) : lie D (-x) = -lie D x := by
  simp only [lie_cv, d_neg', i_neg']; abel

lemma lie_sub' (x y : D.A) : lie D (x - y) = lie D x - lie D y := by
  simp only [lie_cv, d_sub', i_sub']; abel

lemma lie_zero' : lie D (0 : D.A) = 0 := by
  simp only [lie_cv, d_zero', i_zero']; abel

lemma lie_iota (x : D.A) : lie D (D.iota x) = D.iota (lie D x) := by
  simp only [lie_cv, ii', d_zero', i_add', zero_add, add_zero]

lemma lie_d (x : D.A) : lie D (D.d x) = D.d (lie D x) := by
  simp only [lie_cv, dd', i_zero', d_add', zero_add, add_zero]

lemma inv_iota {x : D.A} (h : lie D x = 0) : lie D (D.iota x) = 0 := by
  rw [lie_iota, h, i_zero']

lemma inv_d {x : D.A} (h : lie D x = 0) : lie D (D.d x) = 0 := by
  rw [lie_d, h, d_zero']

lemma id_of_inv {x : D.A} (h : lie D x = 0) : D.iota (D.d x) = -D.d (D.iota x) := by
  rw [lie_cv] at h
  exact eq_neg_of_add_eq_zero_right h

lemma lie_mul' {p : Nat} {x : D.A} (y : D.A) (hx : D.Deg p x) :
    lie D (x * y) = lie D x * y + x * lie D y := by
  have hdx : D.Deg (p + 1) (D.d x) := D.deg_d hx
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have e1 : D.d (D.iota x * y) = D.d (D.iota x) * y - D.iota x * D.d y := by
      rcases p with _ | p'
      · rw [D.iota_deg0 hx]
        show D.d (0 * y) = D.d 0 * y - 0 * D.d y
        rw [zero_mul, d_zero', zero_mul, zero_mul, sub_zero]
      · exact dm1 y (D.deg_iota hx) (by omega)
    have e2 : D.iota (D.d x * y) = D.iota (D.d x) * y - D.d x * D.iota y :=
      im1 y hdx (by omega)
    simp only [lie_cv]
    rw [im0 y hx hp, dm0 y hx hp, d_add', i_add', e1, e2, dm0 _ hx hp, im0 _ hx hp]
    noncomm_ring
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have e1 : D.d (D.iota x * y) = D.d (D.iota x) * y + D.iota x * D.d y :=
      dm0 y (D.deg_iota hx) (by omega)
    have e2 : D.iota (D.d x * y) = D.iota (D.d x) * y + D.d x * D.iota y :=
      im0 y hdx (by omega)
    simp only [lie_cv]
    rw [im1 y hx hp, dm1 y hx hp, d_sub', i_sub', e1, e2, dm1 _ hx hp, im1 _ hx hp]
    noncomm_ring

end OMA.X210w8G
namespace OMA.X210w8G

open OMA.S_mo_327444

universe u

variable {D : S1DGA.{u}}

lemma d_one' : D.d (1 : D.A) = 0 := by
  have h := dm0 (D := D) (x := (1 : D.A)) (1 : D.A) D.deg_one (by norm_num)
  simp only [one_mul, mul_one] at h
  calc D.d (1 : D.A) = (D.d 1 + D.d 1) - D.d 1 := by abel
    _ = D.d 1 - D.d 1 := by rw [← h]
    _ = 0 := sub_self _

lemma i_one' : D.iota (1 : D.A) = 0 := D.iota_deg0 D.deg_one

lemma hor_mul {p : Nat} {x y : D.A} (hx : D.Deg p x) (h1 : D.iota x = 0) (h2 : D.iota y = 0) :
    D.iota (x * y) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [im0 y hx hp, h1, h2]; simp
  · rw [im1 y hx hp, h1, h2]; simp

lemma basic_iff (x : D.A) : IsBasic D x ↔ lie D x = 0 ∧ D.iota x = 0 := Iff.rfl

lemma basic_mul' {p : Nat} {x y : D.A} (hx : D.Deg p x) (bx : IsBasic D x) (by' : IsBasic D y) :
    IsBasic D (x * y) := by
  rw [basic_iff] at *
  refine ⟨?_, hor_mul hx bx.2 by'.2⟩
  rw [lie_mul' y hx, bx.1, by'.1]; simp

lemma basic_d' {x : D.A} (bx : IsBasic D x) : IsBasic D (D.d x) := by
  rw [basic_iff] at *
  refine ⟨inv_d bx.1, ?_⟩
  rw [id_of_inv bx.1, bx.2, d_zero', neg_zero]

lemma part1 (D : S1DGA.{u}) :
      (IsBasic D D.zero ∧ IsBasic D D.one ∧
        (∀ x y, IsBasic D x → IsBasic D y → IsBasic D (D.add x y)) ∧
        (∀ x, IsBasic D x → IsBasic D (D.neg x)) ∧
        (∀ {p q x y}, D.Deg p x → D.Deg q y → IsBasic D x → IsBasic D y → IsBasic D (D.mul x y)) ∧
        (∀ x, IsBasic D x → IsBasic D (D.d x)) ∧
        (∀ f1 f2 f3, D.Deg 0 f1 → D.Deg 0 f2 → D.Deg 0 f3 →
          IsBasic D f1 → IsBasic D f2 → IsBasic D f3 →
          D.Deg 2 (D.mul f1 (D.mul (D.d f2) (D.d f3))) ∧
          IsBasic D (D.mul f1 (D.mul (D.d f2) (D.d f3)))) ∧
        (∀ f1 f2 f3 f4, D.Deg 0 f1 → D.Deg 0 f2 → D.Deg 0 f3 → D.Deg 0 f4 →
          IsBasic D f1 → IsBasic D f2 → IsBasic D f3 → IsBasic D f4 →
          D.Deg 3 (D.mul f1 (D.mul (D.d f2) (D.mul (D.d f3) (D.d f4)))) ∧
          IsBasic D (D.mul f1 (D.mul (D.d f2) (D.mul (D.d f3) (D.d f4)))))) ∧
      ((∀ a0, D.Deg 0 a0 → IsInv D a0 →
          D.Deg 1 (dEq0 D a0) ∧ IsInv D (dEq0 D a0) ∧
          dEq1 D (dEq0 D a0) = (D.zero, D.zero)) ∧
        (∀ a1, D.Deg 1 a1 → IsInv D a1 →
          D.Deg 2 (dEq1 D a1).1 ∧ IsInv D (dEq1 D a1).1 ∧
          D.Deg 0 (dEq1 D a1).2 ∧ IsInv D (dEq1 D a1).2 ∧
          dEq2 D (dEq1 D a1).1 (dEq1 D a1).2 = (D.zero, D.zero)) ∧
        (∀ a2 a0, D.Deg 2 a2 → IsInv D a2 → D.Deg 0 a0 → IsInv D a0 →
          D.Deg 3 (dEq2 D a2 a0).1 ∧ IsInv D (dEq2 D a2 a0).1 ∧
          D.Deg 1 (dEq2 D a2 a0).2 ∧ IsInv D (dEq2 D a2 a0).2 ∧
          dEq3 D (dEq2 D a2 a0).1 (dEq2 D a2 a0).2 = (D.zero, D.zero, D.zero))) ∧
      ((∀ a2 a0,
          (dEq2 D a2 a0 = (D.zero, D.zero) ↔ D.d a2 = D.zero ∧ D.d a0 = D.iota a2)) ∧
        (∀ a3 a1, IsInv D a1 →
          (dEq3 D a3 a1 = (D.zero, D.zero, D.zero) ↔
            D.d a3 = D.zero ∧ D.d a1 = D.iota a3 ∧ IsBasic D a1))) := by
  have bzero : IsBasic D D.zero := ⟨lie_zero', i_zero'⟩
  have bone : IsBasic D D.one := by
    refine ⟨?_, i_one'⟩
    show lie D 1 = 0
    rw [lie_cv, i_one', d_zero', d_one', i_zero', add_zero]
  have badd : ∀ x y, IsBasic D x → IsBasic D y → IsBasic D (D.add x y) := by
    intro x y bx by'
    rw [basic_iff] at bx by' ⊢
    rw [add_cv, lie_add', i_add', bx.1, by'.1, bx.2, by'.2]
    simp
  have bneg : ∀ x, IsBasic D x → IsBasic D (D.neg x) := by
    intro x bx
    rw [basic_iff] at bx ⊢
    rw [neg_cv, lie_neg', i_neg', bx.1, bx.2]
    simp
  have bmul : ∀ {p q : Nat} {x y : D.A}, D.Deg p x → D.Deg q y → IsBasic D x → IsBasic D y →
      IsBasic D (D.mul x y) := fun hx _ bx by' => basic_mul' hx bx by'
  have bd : ∀ x, IsBasic D x → IsBasic D (D.d x) := fun x bx => basic_d' bx
  have izero_deg0 : ∀ {a : D.A}, D.Deg 0 a → IsInv D a → D.iota (D.d a) = 0 := by
    intro a ha hi
    have hi' : lie D a = 0 := hi
    rw [id_of_inv hi', D.iota_deg0 ha, zero_cv, d_zero', neg_zero]
  refine ⟨⟨bzero, bone, badd, bneg, bmul, bd, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f1 f2 f3 h1 h2 h3 b1 b2 b3
    have e2 := D.deg_d h2
    have e3 := D.deg_d h3
    exact ⟨D.deg_mul h1 (D.deg_mul e2 e3), bmul h1 (D.deg_mul e2 e3) b1
      (bmul e2 e3 (bd _ b2) (bd _ b3))⟩
  · intro f1 f2 f3 f4 h1 h2 h3 h4 b1 b2 b3 b4
    have e2 := D.deg_d h2
    have e3 := D.deg_d h3
    have e4 := D.deg_d h4
    exact ⟨D.deg_mul h1 (D.deg_mul e2 (D.deg_mul e3 e4)), bmul h1 (D.deg_mul e2 (D.deg_mul e3 e4)) b1
      (bmul e2 (D.deg_mul e3 e4) (bd _ b2) (bmul e3 e4 (bd _ b3) (bd _ b4)))⟩
  · intro a0 h0 i0
    refine ⟨D.deg_d h0, inv_d (D := D) i0, ?_⟩
    unfold dEq1 dEq0
    rw [dd', izero_deg0 h0 i0]
    simp only [neg_cv, neg_zero]
    rfl
  · intro a1 h1 i1
    have i1' : lie D a1 = 0 := i1
    refine ⟨D.deg_d h1, inv_d i1, D.deg_neg (D.deg_iota h1), ?_, ?_⟩
    · show lie D (-D.iota a1) = 0
      rw [lie_neg', inv_iota i1', neg_zero]
    · unfold dEq2 dEq1
      simp only [neg_cv, sub_cv]
      rw [dd', d_neg', id_of_inv i1']
      simp only [sub_neg_eq_add, neg_add_cancel]
      rfl
  · intro a2 a0 h2 i2 h0 i0
    have i2' : lie D a2 = 0 := i2
    have i0' : lie D a0 = 0 := i0
    refine ⟨D.deg_d h2, inv_d i2, ?_, ?_, ?_⟩
    · exact D.deg_add (D.deg_d h0) (D.deg_neg (D.deg_iota h2))
    · show lie D (D.d a0 - D.iota a2) = 0
      rw [lie_sub', inv_d i0', inv_iota i2', sub_zero]
    · unfold dEq3 dEq2
      simp only [neg_cv, sub_cv]
      rw [dd', d_sub', dd', id_of_inv i2', i_sub', izero_deg0 h0 i0, ii']
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show 0 - D.d (D.iota a2) - -D.d (D.iota a2) = 0
        abel
      · show -(0 - 0) = (0 : D.A)
        simp
  · intro a2 a0
    unfold dEq2
    simp only [sub_cv, zero_cv, Prod.mk.injEq, sub_eq_zero]
  · intro a3 a1 i1
    unfold dEq3 IsBasic IsHor
    simp only [sub_cv, neg_cv, zero_cv, Prod.mk.injEq, sub_eq_zero, neg_eq_zero]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, i1, c⟩
    · rintro ⟨a, b, _, c⟩; exact ⟨a, b, c⟩

end OMA.X210w8G
namespace OMA.X210w8G

open OMA.S_mo_327444

universe u

variable {D : S1DGA.{u}}

lemma hor_cv (C : S1Connection D) (x : D.A) : hor D C x = x - C.theta * D.iota x :=
  sub_cv _ _

lemma part2 (D : S1DGA.{u}) (C : S1Connection D) :
      (D.Deg 2 (D.d C.theta) ∧ IsBasic D (D.d C.theta) ∧ D.d (D.d C.theta) = D.zero) ∧
      ((∀ a1, D.Deg 1 a1 → IsInv D a1 →
          D.Deg 1 (cw1 D C a1) ∧ IsBasic D (cw1 D C a1) ∧
          D.d (cw1 D C a1) = cw2 D C (dEq1 D a1).1 (dEq1 D a1).2) ∧
        (∀ a2 a0, D.Deg 2 a2 → IsInv D a2 → D.Deg 0 a0 → IsInv D a0 →
          D.Deg 2 (cw2 D C a2 a0) ∧ IsBasic D (cw2 D C a2 a0) ∧
          D.d (cw2 D C a2 a0) = cw3 D C (dEq2 D a2 a0).1 (dEq2 D a2 a0).2) ∧
        (∀ a3 a1, D.Deg 3 a3 → IsInv D a3 → D.Deg 1 a1 → IsInv D a1 →
          D.Deg 3 (cw3 D C a3 a1) ∧ IsBasic D (cw3 D C a3 a1) ∧
          D.d (cw3 D C a3 a1) = cw4 D C (dEq3 D a3 a1).1 (dEq3 D a3 a1).2.1 (dEq3 D a3 a1).2.2)) ∧
      (∀ β, IsBasic D β → cw2 D C β D.zero = β ∧ cw3 D C β D.zero = β) ∧
      ((∀ a2 a0, D.Deg 0 a0 → IsInv D a0 →
          dEq2 D a2 a0 = (D.zero, D.zero) →
          ∃ b1, D.Deg 1 b1 ∧ IsInv D b1 ∧
            a2 = D.add (cw2 D C a2 a0) (dEq1 D b1).1 ∧
            a0 = (dEq1 D b1).2) ∧
        (∀ a3 a1, D.Deg 1 a1 → IsInv D a1 →
          dEq3 D a3 a1 = (D.zero, D.zero, D.zero) →
          ∃ b2 b0, D.Deg 2 b2 ∧ IsInv D b2 ∧ D.Deg 0 b0 ∧ IsInv D b0 ∧
            a3 = D.add (cw3 D C a3 a1) (dEq2 D b2 b0).1 ∧
            a1 = (dEq2 D b2 b0).2)) := by
  obtain ⟨θ, hθ, iθ, ιθ⟩ := C
  have iθ' : lie D θ = 0 := iθ
  have ιθ' : D.iota θ = 1 := ιθ
  set F := D.d θ with hFdef
  have hF : D.Deg 2 F := D.deg_d hθ
  have iF : D.iota F = 0 := by rw [hFdef, id_of_inv iθ', ιθ', d_one', neg_zero]
  have lF : lie D F = 0 := inv_d iθ'
  have dF : D.d F = 0 := dd' θ
  -- horizontal projection facts
  have ihor : ∀ x : D.A, D.iota (x - θ * D.iota x) = 0 := by
    intro x
    rw [i_sub', im1 _ hθ (by norm_num), ιθ', ii']
    simp
  have lhor : ∀ x : D.A, lie D x = 0 → lie D (x - θ * D.iota x) = 0 := by
    intro x hx
    rw [lie_sub', lie_mul' _ hθ, iθ', inv_iota hx, hx]
    simp
  have dθm : ∀ y : D.A, D.d (θ * y) = F * y - θ * D.d y := fun y => dm1 y hθ (by norm_num)
  have iθm : ∀ y : D.A, D.iota (θ * y) = y - θ * D.iota y := by
    intro y; rw [im1 y hθ (by norm_num), ιθ', one_mul]
  have i0d : ∀ {a : D.A}, D.Deg 0 a → lie D a = 0 → D.iota (D.d a) = 0 := by
    intro a ha hi
    rw [id_of_inv hi, D.iota_deg0 ha, zero_cv, d_zero', neg_zero]
  refine ⟨⟨hF, ⟨lF, iF⟩, dF⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a1 h1 i1
    have i1' : lie D a1 = 0 := i1
    have hd : D.Deg 1 (a1 - θ * D.iota a1) :=
      D.deg_add h1 (D.deg_neg (D.deg_mul hθ (D.deg_iota h1)))
    refine ⟨hd, ⟨lhor a1 i1', ihor a1⟩, ?_⟩
    unfold cw1 cw2 dEq1
    simp only [hor_cv, add_cv, mul_cv, neg_cv]
    have c1 : -D.iota a1 * F = F * -D.iota a1 := gcomm (D.deg_neg (D.deg_iota h1)) hF (by norm_num)
    rw [d_sub', dθm, id_of_inv i1', c1]
    noncomm_ring
  · intro a2 a0 h2 i2 h0 i0
    have i2' : lie D a2 = 0 := i2
    have i0' : lie D a0 = 0 := i0
    have ia0 : D.iota a0 = 0 := D.iota_deg0 h0
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact D.deg_add (D.deg_add h2 (D.deg_neg (D.deg_mul hθ (D.deg_iota h2)))) (D.deg_mul h0 hF)
    · show lie D ((a2 - θ * D.iota a2) + a0 * F) = 0
      rw [lie_add', lhor a2 i2', lie_mul' _ h0, i0', lF]
      simp
    · show D.iota ((a2 - θ * D.iota a2) + a0 * F) = 0
      rw [i_add', ihor, im0 _ h0 (by norm_num), ia0, iF]
      simp
    · unfold cw2 cw3 dEq2
      simp only [hor_cv, add_cv, mul_cv, sub_cv]
      have c1 : D.iota a2 * F = F * D.iota a2 := gcomm (D.deg_iota h2) hF (by norm_num)
      rw [d_add', d_sub', dθm, dm0 _ h0 (by norm_num), dF, id_of_inv i2', i_sub', i0d h0 i0', ii',
        ← hFdef, ← c1]
      noncomm_ring
  · intro a3 a1 h3 i3 h1 i1
    have i3' : lie D a3 = 0 := i3
    have i1' : lie D a1 = 0 := i1
    have hh1 : D.Deg 1 (a1 - θ * D.iota a1) :=
      D.deg_add h1 (D.deg_neg (D.deg_mul hθ (D.deg_iota h1)))
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact D.deg_add (D.deg_add h3 (D.deg_neg (D.deg_mul hθ (D.deg_iota h3)))) (D.deg_mul hh1 hF)
    · show lie D ((a3 - θ * D.iota a3) + (a1 - θ * D.iota a1) * F) = 0
      rw [lie_add', lhor a3 i3', lie_mul' _ hh1, lhor a1 i1', lF]
      simp
    · show D.iota ((a3 - θ * D.iota a3) + (a1 - θ * D.iota a1) * F) = 0
      rw [i_add', ihor, im1 _ hh1 (by norm_num), ihor, iF]
      simp
    · unfold cw3 cw4 dEq3
      simp only [hor_cv, add_cv, mul_cv, sub_cv, neg_cv]
      have c1 : D.iota a3 * F = F * D.iota a3 := gcomm (D.deg_iota h3) hF (by norm_num)
      have c2 : D.iota a1 * F = F * D.iota a1 := gcomm (D.deg_iota h1) hF (by norm_num)
      rw [d_add', d_sub', dθm, dm1 _ hh1 (by norm_num), d_sub', dθm, dF, id_of_inv i3', i_sub',
        id_of_inv i1', ii']
      rw [← hFdef, ← c1, ← c2]
      noncomm_ring
  · intro β bβ
    have bβ' : lie D β = 0 ∧ D.iota β = 0 := bβ
    unfold cw2 cw3
    simp only [hor_cv, add_cv, mul_cv, zero_cv, bβ'.2, i_zero']
    constructor <;> noncomm_ring
  · intro a2 a0 h0 i0 he
    have i0' : lie D a0 = 0 := i0
    have ia0 : D.iota a0 = 0 := D.iota_deg0 h0
    unfold dEq2 at he
    simp only [sub_cv, zero_cv, Prod.mk.injEq, sub_eq_zero] at he
    refine ⟨-(θ * a0), D.deg_neg (D.deg_mul hθ h0), ?_, ?_, ?_⟩
    · show lie D (-(θ * a0)) = 0
      rw [lie_neg', lie_mul' _ hθ, iθ', i0']
      simp
    · unfold cw2 dEq1
      simp only [hor_cv, add_cv, mul_cv]
      have c1 : a0 * F = F * a0 := gcomm h0 hF (by norm_num)
      rw [d_neg', dθm, he.2, c1]
      noncomm_ring
    · unfold dEq1
      simp only [neg_cv]
      rw [i_neg', iθm, ia0]
      simp
  · intro a3 a1 h1 i1 he
    have i1' : lie D a1 = 0 := i1
    unfold dEq3 at he
    simp only [sub_cv, zero_cv, neg_cv, Prod.mk.injEq, sub_eq_zero, neg_eq_zero] at he
    refine ⟨-(θ * a1), D.zero, D.deg_neg (D.deg_mul hθ h1), ?_, D.deg_zero 0, lie_zero', ?_, ?_⟩
    · show lie D (-(θ * a1)) = 0
      rw [lie_neg', lie_mul' _ hθ, iθ', i1']
      simp
    · unfold cw3 dEq2
      simp only [hor_cv, add_cv, mul_cv]
      have c1 : a1 * F = F * a1 := gcomm h1 hF (by norm_num)
      rw [d_neg', dθm, he.2.1, he.2.2, ← hFdef, ← c1]
      noncomm_ring
    · unfold dEq2
      simp only [sub_cv, zero_cv]
      rw [d_zero', i_neg', iθm, he.2.2]
      simp

end OMA.X210w8G
namespace OMA.X210w8G

open OMA.S_mo_327444

structure HV where
  p0 : ℤ
  p1 : ℤ
  p2 : ℤ
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ

lemma hv_ext {x y : HV} (h0 : x.p0 = y.p0) (h1 : x.p1 = y.p1) (h2 : x.p2 = y.p2)
    (h3 : x.q0 = y.q0) (h4 : x.q1 = y.q1) (h5 : x.q2 = y.q2) : x = y := by
  cases x; cases y; simp_all

def hzero : HV := ⟨0, 0, 0, 0, 0, 0⟩
def hone : HV := ⟨1, 0, 0, 0, 0, 0⟩
def hadd (x y : HV) : HV := ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2, x.q0 + y.q0, x.q1 + y.q1, x.q2 + y.q2⟩
def hneg (x : HV) : HV := ⟨-x.p0, -x.p1, -x.p2, -x.q0, -x.q1, -x.q2⟩
def hmul (x y : HV) : HV :=
  ⟨x.p0 * y.p0, x.p0 * y.p1 + x.p1 * y.p0, x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0,
   x.p0 * y.q0 + x.q0 * y.p0, x.p0 * y.q1 + x.p1 * y.q0 + x.q0 * y.p1 + x.q1 * y.p0,
   x.p0 * y.q2 + x.p1 * y.q1 + x.p2 * y.q0 + x.q0 * y.p2 + x.q1 * y.p1 + x.q2 * y.p0⟩
def hd (x : HV) : HV := ⟨0, x.q0, x.q1, 0, 0, 0⟩
def hi (x : HV) : HV := ⟨x.q0, x.q1, x.q2, 0, 0, 0⟩
def hdeg (p : Nat) (x : HV) : Prop :=
  (p ≠ 0 → x.p0 = 0) ∧ (p ≠ 2 → x.p1 = 0) ∧ (p ≠ 4 → x.p2 = 0) ∧
  (p ≠ 1 → x.q0 = 0) ∧ (p ≠ 3 → x.q1 = 0) ∧ (p ≠ 5 → x.q2 = 0)

lemma hz {p q i j : Nat} {u v : ℤ} (hu : p ≠ i → u = 0) (hv : q ≠ j → v = 0)
    (h : p + q ≠ i + j) : u * v = 0 := by
  by_cases hp : p = i
  · rw [hv (by omega), mul_zero]
  · rw [hu hp, zero_mul]

lemma hdeg_mul {p q : Nat} {x y : HV} (hx : hdeg p x) (hy : hdeg q y) : hdeg (p + q) (hmul x y) := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [hmul]
  · exact hz x0 y0 (by omega)
  · rw [hz x0 y1 (by omega), hz x1 y0 (by omega)]; ring
  · rw [hz x0 y2 (by omega), hz x1 y1 (by omega), hz x2 y0 (by omega)]; ring
  · rw [hz x0 y3 (by omega), hz x3 y0 (by omega)]; ring
  · rw [hz x0 y4 (by omega), hz x1 y3 (by omega), hz x3 y1 (by omega), hz x4 y0 (by omega)]; ring
  · rw [hz x0 y5 (by omega), hz x1 y4 (by omega), hz x2 y3 (by omega), hz x3 y2 (by omega),
      hz x4 y1 (by omega), hz x5 y0 (by omega)]; ring

def hopf : S1DGA.{0} where
  A := HV
  zero := hzero
  one := hone
  add := hadd
  neg := hneg
  mul := hmul
  add_assoc := fun x y z => hv_ext (by simp [hadd]; ring) (by simp [hadd]; ring) (by simp [hadd]; ring)
    (by simp [hadd]; ring) (by simp [hadd]; ring) (by simp [hadd]; ring)
  add_comm := fun x y => hv_ext (by simp [hadd]; ring) (by simp [hadd]; ring) (by simp [hadd]; ring)
    (by simp [hadd]; ring) (by simp [hadd]; ring) (by simp [hadd]; ring)
  zero_add := fun x => hv_ext (by simp [hadd, hzero]) (by simp [hadd, hzero]) (by simp [hadd, hzero])
    (by simp [hadd, hzero]) (by simp [hadd, hzero]) (by simp [hadd, hzero])
  add_left_neg := fun x => hv_ext (by simp [hadd, hneg, hzero]) (by simp [hadd, hneg, hzero])
    (by simp [hadd, hneg, hzero]) (by simp [hadd, hneg, hzero]) (by simp [hadd, hneg, hzero])
    (by simp [hadd, hneg, hzero])
  mul_assoc := fun x y z => hv_ext (by simp [hmul]; ring) (by simp [hmul]; ring)
    (by simp [hmul]; ring) (by simp [hmul]; ring) (by simp [hmul]; ring) (by simp [hmul]; ring)
  one_mul := fun x => hv_ext (by simp [hmul, hone]) (by simp [hmul, hone]) (by simp [hmul, hone])
    (by simp [hmul, hone]) (by simp [hmul, hone]) (by simp [hmul, hone])
  mul_one := fun x => hv_ext (by simp [hmul, hone]) (by simp [hmul, hone]) (by simp [hmul, hone])
    (by simp [hmul, hone]) (by simp [hmul, hone]) (by simp [hmul, hone])
  left_distrib := fun x y z => hv_ext (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring)
    (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring)
    (by simp [hmul, hadd]; ring)
  right_distrib := fun x y z => hv_ext (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring)
    (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring) (by simp [hmul, hadd]; ring)
    (by simp [hmul, hadd]; ring)
  Deg := hdeg
  deg_zero := fun p => by simp [hdeg, hzero]
  deg_one := by simp [hdeg, hone]
  deg_add := fun hx hy => by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hy
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [hadd] <;> simp [*]
  deg_neg := fun hx => by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [hneg] <;> simp [*]
  deg_mul := hdeg_mul
  graded_comm := fun {p q x y} hx hy => by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hy
    split_ifs with h
    · have a0 := x0 (by omega); have a1 := x1 (by omega); have a2 := x2 (by omega)
      have b0 := y0 (by omega); have b1 := y1 (by omega); have b2 := y2 (by omega)
      apply hv_ext <;> simp [hmul, hneg, a0, a1, a2, b0, b1, b2]
    · apply hv_ext <;> simp only [hmul] <;> ring
  odd_sq_zero := fun {x} hx => by
    obtain ⟨x0, x1, x2, _, _, _⟩ := hx
    have a0 := x0 (by omega); have a1 := x1 (by omega); have a2 := x2 (by omega)
    apply hv_ext <;> simp [hmul, hzero, a0, a1, a2]
  d := hd
  d_add := fun x y => hv_ext (by simp [hd, hadd]) (by simp [hd, hadd]) (by simp [hd, hadd])
    (by simp [hd, hadd]) (by simp [hd, hadd]) (by simp [hd, hadd])
  d_sq := fun x => hv_ext (by simp [hd, hzero]) (by simp [hd, hzero]) (by simp [hd, hzero])
    (by simp [hd, hzero]) (by simp [hd, hzero]) (by simp [hd, hzero])
  deg_d := fun {p x} hx => by
    obtain ⟨_, _, _, x3, x4, _⟩ := hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [hd]
    · exact x3 (by omega)
    · exact x4 (by omega)
  d_mul := fun {p x y} hx => by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    split_ifs with h
    · have a0 := x0 (by omega); have a1 := x1 (by omega); have a2 := x2 (by omega)
      apply hv_ext <;> simp [hmul, hneg, hd, hadd, a0, a1, a2] <;> ring
    · have a0 := x3 (by omega); have a1 := x4 (by omega); have a2 := x5 (by omega)
      apply hv_ext <;> simp [hmul, hd, hadd, a0, a1, a2] <;> ring
  iota := hi
  iota_add := fun x y => hv_ext (by simp [hi, hadd]) (by simp [hi, hadd]) (by simp [hi, hadd])
    (by simp [hi, hadd]) (by simp [hi, hadd]) (by simp [hi, hadd])
  iota_sq := fun x => hv_ext (by simp [hi, hzero]) (by simp [hi, hzero]) (by simp [hi, hzero])
    (by simp [hi, hzero]) (by simp [hi, hzero]) (by simp [hi, hzero])
  iota_deg0 := fun {x} hx => by
    obtain ⟨_, _, _, x3, x4, x5⟩ := hx
    have a0 := x3 (by omega); have a1 := x4 (by omega); have a2 := x5 (by omega)
    apply hv_ext <;> simp [hi, hzero, a0, a1, a2]
  deg_iota := fun {p x} hx => by
    obtain ⟨_, _, _, x3, x4, x5⟩ := hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [hi]
    · exact x3 (by omega)
    · exact x4 (by omega)
    · exact x5 (by omega)
  iota_mul := fun {p x y} hx => by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    split_ifs with h
    · have a0 := x0 (by omega); have a1 := x1 (by omega); have a2 := x2 (by omega)
      apply hv_ext <;> simp [hmul, hneg, hi, hadd, a0, a1, a2] <;> ring
    · have a0 := x3 (by omega); have a1 := x4 (by omega); have a2 := x5 (by omega)
      apply hv_ext <;> simp [hmul, hi, hadd, a0, a1, a2] <;> ring

end OMA.X210w8G
namespace OMA.X210w8G

open OMA.S_mo_327444

def hconn : S1Connection hopf where
  theta := ⟨0, 0, 0, 1, 0, 0⟩
  deg_theta := by simp [hopf, hdeg]
  inv_theta := by
    unfold IsInv lie
    apply hv_ext <;> simp [hopf, hd, hi, hadd, hzero]
  iota_theta := by
    apply hv_ext <;> simp [hopf, hi, hone]

lemma hopf_part :
    (∃ (H : S1DGA.{0}) (C : S1Connection H),
      let F := H.d C.theta
      F ≠ H.zero ∧ H.Deg 2 F ∧ IsBasic H F ∧ H.d F = H.zero ∧
      (¬ ∃ β, H.Deg 1 β ∧ IsBasic H β ∧ H.d β = F) ∧
      (¬ ∃ f1 f2 f3, H.Deg 0 f1 ∧ H.Deg 0 f2 ∧ H.Deg 0 f3 ∧
        IsBasic H f1 ∧ IsBasic H f2 ∧ IsBasic H f3 ∧
        H.mul f1 (H.mul (H.d f2) (H.d f3)) = F) ∧
      dEq2 H F H.zero = (H.zero, H.zero) ∧
      dEq2 H H.zero H.one = (H.zero, H.zero) ∧
      (∃ b1, H.Deg 1 b1 ∧ IsInv H b1 ∧
        sub H F H.zero = (dEq1 H b1).1 ∧ sub H H.zero H.one = (dEq1 H b1).2) ∧
      (¬ ∃ b1, H.Deg 1 b1 ∧ IsInv H b1 ∧ dEq1 H b1 = (F, H.zero)) ∧
      (∀ a3 a1, H.Deg 3 a3 → H.Deg 1 a1 →
        dEq3 H a3 a1 = (H.zero, H.zero, H.zero) →
        ∃ b2 b0, H.Deg 2 b2 ∧ IsInv H b2 ∧ H.Deg 0 b0 ∧ IsInv H b0 ∧
          dEq2 H b2 b0 = (a3, a1))) := by
  refine ⟨hopf, hconn, ?_⟩
  dsimp only
  have zinv : IsInv hopf hzero := by
    unfold IsInv lie
    apply hv_ext <;> simp [hopf, hd, hi, hadd, hzero]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg HV.p1 h
    simp [hopf, hconn, hd, hzero] at this
  · simp [hopf, hconn, hdeg, hd]
  · unfold IsInv lie
    apply hv_ext <;> simp [hopf, hconn, hd, hi, hadd, hzero]
  · unfold IsHor
    apply hv_ext <;> simp [hopf, hconn, hd, hi, hzero]
  · apply hv_ext <;> simp [hopf, hconn, hd, hzero]
  · rintro ⟨β, _, ⟨_, hι⟩, hdβ⟩
    have e1 := congrArg HV.p0 hι
    have e2 := congrArg HV.p1 hdβ
    simp [hopf, hconn, hd, hi, hzero] at e1 e2
    rw [e1] at e2
    exact absurd e2 (by norm_num)
  · rintro ⟨f1, f2, f3, _, h2, _, _, _, _, he⟩
    have e := congrArg HV.p1 he
    obtain ⟨_, _, _, z0, _, _⟩ := h2
    have z0' := z0 (by omega)
    simp [hopf, hconn, hd, hmul, z0'] at e
  · refine Prod.ext ?_ ?_ <;> apply hv_ext <;>
      simp [dEq2, sub, hopf, hconn, hd, hi, hzero, hadd, hneg]
  · refine Prod.ext ?_ ?_ <;> apply hv_ext <;>
      simp [dEq2, sub, hopf, hd, hi, hzero, hadd, hneg, hone]
  · refine ⟨hconn.theta, hconn.deg_theta, hconn.inv_theta, ?_, ?_⟩ <;> apply hv_ext <;>
      simp [dEq1, sub, hopf, hconn, hd, hi, hzero, hadd, hneg, hone]
  · rintro ⟨b1, _, _, he⟩
    have e1 := congrArg (fun z => z.1.p1) he
    have e2 := congrArg (fun z => z.2.p0) he
    simp [dEq1, hopf, hconn, hd, hi, hzero, hneg] at e1 e2
    rw [e1] at e2
    exact absurd e2 (by norm_num)
  · intro a3 a1 h3 h1 he
    have e1 := congrArg (fun z => z.1.p2) he
    have e2 := congrArg (fun z => z.2.2.p0) he
    simp [dEq3, hopf, hd, hi, hzero, hneg] at e1 e2
    obtain ⟨u0, u1, u2, u3, _, u5⟩ := h3
    obtain ⟨v0, v1, v2, _, v4, v5⟩ := h1
    have u0' := u0 (by omega); have u1' := u1 (by omega); have u2' := u2 (by omega)
    have u3' := u3 (by omega); have u5' := u5 (by omega)
    have v0' := v0 (by omega); have v1' := v1 (by omega); have v2' := v2 (by omega)
    have v4' := v4 (by omega); have v5' := v5 (by omega)
    refine ⟨hzero, hzero, hopf.deg_zero 2, zinv, hopf.deg_zero 0, zinv, ?_⟩
    refine Prod.ext ?_ ?_ <;> apply hv_ext <;>
      simp [dEq2, sub, hopf, hd, hi, hzero, hadd, hneg, *]

end OMA.X210w8G
namespace OMA.X210w8G

open OMA.S_mo_327444

universe u

theorem solution' : type_of% @OMA.S_mo_327444.main.{u} :=
  ⟨fun D => part1 D, fun D C => part2 D C, hopf_part⟩

end OMA.X210w8G

theorem OMA.solution : type_of% @OMA.S_mo_327444.main := OMA.X210w8G.solution'
