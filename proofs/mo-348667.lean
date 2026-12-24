import OMAStatements.S_mo_348667
import Mathlib
-- Credit: @pankajarm

namespace OMA.X119w4
open OMA.S_mo_348667

def mAnd {n : Nat} (s t : Mask n) : Mask n := fun i => s i && t i

theorem tail_xor {n : Nat} (s t : Mask (n+1)) : maskTail (maskXor s t) = maskXor (maskTail s) (maskTail t) := rfl
theorem tail_and {n : Nat} (s t : Mask (n+1)) : maskTail (mAnd s t) = mAnd (maskTail s) (maskTail t) := rfl

theorem par_xor : ∀ (n : Nat) (s t : Mask n),
    maskParity n (maskXor s t) = xor (maskParity n s) (maskParity n t) := by
  intro n; induction n with
  | zero => intro s t; rfl
  | succ n ih =>
    intro s t
    simp only [maskParity, tail_xor, ih]
    change xor (xor (s 0) (t 0)) _ = _
    generalize s 0 = a; generalize t 0 = b
    generalize maskParity n (maskTail s) = c; generalize maskParity n (maskTail t) = d
    revert a b c d; decide

theorem sb_cocycle : ∀ (n : Nat) (s t u : Mask n),
    xor (signBool n s t) (signBool n (maskXor s t) u) =
      xor (signBool n t u) (signBool n s (maskXor t u)) := by
  intro n; induction n with
  | zero => intro s t u; rfl
  | succ n ih =>
    intro s t u
    simp only [signBool, tail_xor, par_xor]
    have := ih (maskTail s) (maskTail t) (maskTail u)
    generalize signBool n (maskTail s) (maskTail t) = A at *
    generalize signBool n (maskXor (maskTail s) (maskTail t)) (maskTail u) = B at *
    generalize signBool n (maskTail t) (maskTail u) = C at *
    generalize signBool n (maskTail s) (maskXor (maskTail t) (maskTail u)) = D at *
    generalize maskParity (n+1) s = ps; generalize maskParity (n+1) t = pt
    show _ = xor _ (xor (ps && xor (t 0) (u 0)) _)
    generalize t 0 = t0; generalize u 0 = u0
    revert A B C D ps pt t0 u0; decide

theorem sb_swap : ∀ (n : Nat) (s t : Mask n),
    xor (signBool n s t) (signBool n t s) =
      xor (maskParity n s && maskParity n t) (maskParity n (mAnd s t)) := by
  intro n; induction n with
  | zero => intro s t; rfl
  | succ n ih =>
    intro s t
    simp only [signBool, maskParity, tail_and]
    have := ih (maskTail s) (maskTail t)
    generalize signBool n (maskTail s) (maskTail t) = A at *
    generalize signBool n (maskTail t) (maskTail s) = B at *
    generalize maskParity n (maskTail s) = ps at *
    generalize maskParity n (maskTail t) = pt at *
    generalize maskParity n (mAnd (maskTail s) (maskTail t)) = pa at *
    show _ = xor _ (xor (s 0 && t 0) pa)
    generalize s 0 = a; generalize t 0 = b
    revert A B ps pt pa a b; decide

theorem rev_xor : ∀ (n : Nat) (s t : Mask n),
    revBool n (maskXor s t) = xor (xor (revBool n s) (revBool n t))
      (xor (signBool n s t) (signBool n t s)) := by
  intro n; induction n with
  | zero => intro s t; rfl
  | succ n ih =>
    intro s t
    simp only [revBool, signBool, tail_xor, ih, maskParity, par_xor]
    generalize signBool n (maskTail s) (maskTail t) = A
    generalize signBool n (maskTail t) (maskTail s) = B
    generalize maskParity n (maskTail s) = ps
    generalize maskParity n (maskTail t) = pt
    generalize revBool n (maskTail s) = rs
    generalize revBool n (maskTail t) = rt
    change xor (xor ps pt && xor (s 0) (t 0)) _ = _
    generalize s 0 = a; generalize t 0 = b
    revert A B ps pt rs rt a b; decide

theorem sb_self : ∀ (n : Nat) (s : Mask n),
    signBool n s s = xor (revBool n s) (maskParity n s) := by
  intro n; induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [signBool, revBool, maskParity, ih]
    generalize maskParity n (maskTail s) = ps
    generalize revBool n (maskTail s) = rs
    generalize s 0 = a
    revert ps rs a; decide


theorem bf_add_zero (F : BaseField) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem bf_mul_one (F : BaseField) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem bf_right_distrib (F : BaseField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem bf_neg_add (F : BaseField) (a : F.carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm]; exact F.add_neg a

theorem bf_mul_zero (F : BaseField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  simp only [F.add_neg, F.add_assoc] at h2
  rw [bf_add_zero] at h2
  exact h2.symm

abbrev bfRing (F : BaseField) : CommRing F.carrier where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := bf_add_zero F
  add_comm := F.add_comm
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := bf_mul_one F
  left_distrib := F.left_distrib
  right_distrib := bf_right_distrib F
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact bf_mul_zero F a
  mul_zero := bf_mul_zero F
  neg_add_cancel := bf_neg_add F
  mul_comm := F.mul_comm
  nsmul := @nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩
  zsmul := @zsmulRec _ ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩)
  sub := fun a b => F.add a (F.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance bfCR (F : BaseField) : CommRing F.carrier := bfRing F

instance bfNT (F : BaseField) : Nontrivial F.carrier := ⟨⟨F.one, F.zero, F.one_ne_zero⟩⟩

theorem bf_nzd (F : BaseField) (a b : F.carrier) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a * F.inv a = 1 := F.mul_inv a ha
    calc b = a * F.inv a * b := by rw [h1, one_mul]
      _ = F.inv a * (a * b) := by ring
      _ = 0 := by rw [h, mul_zero]

instance bfNZD (F : BaseField) : NoZeroDivisors F.carrier := ⟨fun h => bf_nzd F _ _ h⟩

instance bfDom (F : BaseField) : IsDomain F.carrier := NoZeroDivisors.to_isDomain _

theorem two_ne (F : BaseField) : (2 : F.carrier) ≠ 0 := by
  rw [← one_add_one_eq_two]; exact F.two_ne_zero

theorem eq_zero_of_eq_neg (F : BaseField) (a : F.carrier) (h : a = -a) : a = 0 := by
  have : (2 : F.carrier) * a = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h2 | h2
  · exact absurd h2 (two_ne F)
  · exact h2

theorem neg_one_ne_one (F : BaseField) : (-1 : F.carrier) ≠ 1 := by
  intro h
  have := eq_zero_of_eq_neg F 1 h.symm
  exact one_ne_zero this

def sg (F : BaseField) (b : Bool) : F.carrier := if b then -1 else 1

theorem sg_xor (F : BaseField) (a b : Bool) : sg F (xor a b) = sg F a * sg F b := by
  cases a <;> cases b <;> simp [sg]

theorem sg_sq (F : BaseField) (a : Bool) : sg F a * sg F a = 1 := by
  cases a <;> simp [sg]

theorem applySign_eq (F : BaseField) (b : Bool) (a : F.carrier) : applySign F b a = sg F b * a := by
  cases b
  · simp [applySign, sg]
  · show F.neg a = (-1) * a
    rw [neg_one_mul]; rfl

theorem maskCons_eq {n : Nat} (b : Bool) (s : Mask n) : maskCons b s = Fin.cons b s := by
  funext i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

theorem sumMask_eq (F : BaseField) : ∀ (n : Nat) (f : Mask n → F.carrier),
    sumMask F n f = ∑ s, f s := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [Fintype.sum_unique (fun s => f s)]
    · rfl
  | succ n ih =>
    intro f
    rw [sumMask, ih, ih]
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp only [maskCons_eq]
    show F.add _ _ = F.add _ _
    rw [F.add_comm]
    rfl

theorem sumFin_eq (F : BaseField) : ∀ (n : Nat) (f : Fin n → F.carrier),
    sumFin F n f = ∑ i, f i := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [sumFin, ih, Fin.sum_univ_succ]; rfl

theorem maskEq_iff : ∀ (n : Nat) (s t : Mask n), maskEq n s t = true ↔ s = t := by
  intro n; induction n with
  | zero => intro s t; simp only [maskEq, true_iff]; funext i; exact i.elim0
  | succ n ih =>
    intro s t
    simp only [maskEq, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h0, h1⟩
      rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t]
      exact congr (congrArg _ h0) h1
    · rintro rfl; exact ⟨rfl, rfl⟩

/-- xor algebra -/
theorem xor_self' {n : Nat} (s : Mask n) : maskXor s s = maskEmpty n := by
  funext i; simp [maskXor, maskEmpty]
theorem xor_empty {n : Nat} (s : Mask n) : maskXor s (maskEmpty n) = s := by
  funext i; simp [maskXor, maskEmpty]
theorem empty_xor {n : Nat} (s : Mask n) : maskXor (maskEmpty n) s = s := by
  funext i; simp [maskXor, maskEmpty]
theorem xor_comm' {n : Nat} (s t : Mask n) : maskXor s t = maskXor t s := by
  funext i; simp [maskXor, Bool.xor_comm]
theorem xor_assoc' {n : Nat} (s t u : Mask n) : maskXor (maskXor s t) u = maskXor s (maskXor t u) := by
  funext i; simp [maskXor, Bool.xor_assoc]
theorem xor_cancel_left {n : Nat} (s t : Mask n) : maskXor s (maskXor s t) = t := by
  rw [← xor_assoc', xor_self', empty_xor]
theorem xor_cancel_right {n : Nat} (s t : Mask n) : maskXor (maskXor t s) s = t := by
  rw [xor_assoc', xor_self', xor_empty]

def xorEquiv {n : Nat} (a : Mask n) : Mask n ≃ Mask n where
  toFun s := maskXor s a
  invFun s := maskXor s a
  left_inv s := xor_cancel_right a s
  right_inv s := xor_cancel_right a s

theorem sum_xor (F : BaseField) {n : Nat} (a : Mask n) (f : Mask n → F.carrier) :
    ∑ s, f s = ∑ s, f (maskXor s a) :=
  ((xorEquiv a).sum_comp f).symm

theorem par_empty : ∀ (m : Nat), maskParity m (maskEmpty m) = false := by
  intro m; induction m with
  | zero => rfl
  | succ m ihm => show xor false (maskParity m (maskEmpty m)) = false; rw [ihm]; rfl

theorem rev_empty : ∀ (m : Nat), revBool m (maskEmpty m) = false := by
  intro m; induction m with
  | zero => rfl
  | succ m ihm =>
    show xor (maskParity m (maskEmpty m) && false) (revBool m (maskEmpty m)) = false
    rw [ihm]; simp

theorem sb_empty_left : ∀ (n : Nat) (t : Mask n), signBool n (maskEmpty n) t = false := by
  intro n; induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    show xor (maskParity (n+1) (maskEmpty (n+1)) && t 0) (signBool n (maskEmpty n) (maskTail t)) = false
    rw [par_empty, ih]; rfl

theorem sb_empty_right : ∀ (n : Nat) (s : Mask n), signBool n s (maskEmpty n) = false := by
  intro n; induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro s
    simp only [signBool]
    rw [show maskEmpty (n+1) 0 = false from rfl, Bool.and_false, Bool.false_xor]
    exact ih _

/-! The algebra. -/
def CA (n : Nat) (F : BaseField) := Mask n → F.carrier

instance caACG (n : Nat) (F : BaseField) : AddCommGroup (CA n F) :=
  inferInstanceAs (AddCommGroup (Mask n → F.carrier))

instance caMod (n : Nat) (F : BaseField) : Module F.carrier (CA n F) :=
  inferInstanceAs (Module F.carrier (Mask n → F.carrier))

instance caMul (n : Nat) (F : BaseField) : Mul (CA n F) := ⟨clMul n F⟩
instance caOne (n : Nat) (F : BaseField) : One (CA n F) := ⟨clOne n F⟩

theorem add_apply' {n : Nat} {F : BaseField} (x y : CA n F) (s : Mask n) : (x + y) s = x s + y s := rfl
theorem neg_apply' {n : Nat} {F : BaseField} (x : CA n F) (s : Mask n) : (-x) s = -(x s) := rfl
theorem sub_apply' {n : Nat} {F : BaseField} (x y : CA n F) (s : Mask n) : (x - y) s = x s - y s := rfl
theorem zero_apply' {n : Nat} {F : BaseField} (s : Mask n) : (0 : CA n F) s = 0 := rfl
theorem smul_apply' {n : Nat} {F : BaseField} (c : F.carrier) (x : CA n F) (s : Mask n) :
    (c • x) s = c * x s := rfl
theorem sum_apply' {n : Nat} {F : BaseField} {ι : Type} (S : Finset ι) (f : ι → CA n F) (s : Mask n) :
    (∑ i ∈ S, f i) s = ∑ i ∈ S, f i s := Finset.sum_apply s S f

theorem mul_apply' {n : Nat} {F : BaseField} (x y : CA n F) (u : Mask n) :
    (x * y) u = ∑ s, sg F (signBool n s (maskXor s u)) * (x s * y (maskXor s u)) := by
  show clMul n F x y u = _
  unfold clMul; rw [sumMask_eq]
  simp only [applySign_eq]; rfl

theorem ca_ext {n : Nat} {F : BaseField} {x y : CA n F} (h : ∀ s, x s = y s) : x = y := funext h

theorem one_apply' {n : Nat} {F : BaseField} (s : Mask n) :
    (1 : CA n F) s = if s = maskEmpty n then 1 else 0 := by
  show (if maskEq n s (maskEmpty n) then F.one else F.zero) = _
  by_cases h : s = maskEmpty n
  · rw [if_pos ((maskEq_iff n _ _).mpr h), if_pos h]; rfl
  · rw [if_neg (by rw [maskEq_iff]; exact h), if_neg h]; rfl

theorem ca_mul_assoc {n : Nat} {F : BaseField} (x y z : CA n F) : x * y * z = x * (y * z) := by
  apply ca_ext; intro u
  simp only [mul_apply', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [sum_xor F s]
  apply Finset.sum_congr rfl; intro t _
  have e1 : maskXor s (maskXor t s) = t := by rw [xor_comm' t s, xor_cancel_left]
  have e2 : maskXor (maskXor t s) u = maskXor t (maskXor s u) := by
    rw [xor_comm' t s, xor_assoc', ← xor_assoc' s t, xor_comm' s t, xor_assoc']
  rw [e1, e2]
  have c := sb_cocycle n s t (maskXor t (maskXor s u))
  rw [xor_cancel_left] at c
  have hc := congrArg (sg F) c
  rw [sg_xor, sg_xor, xor_comm' s t] at hc
  linear_combination (x s * y t * z (maskXor t (maskXor s u))) * hc

theorem ca_one_mul {n : Nat} {F : BaseField} (x : CA n F) : 1 * x = x := by
  apply ca_ext; intro u
  rw [mul_apply', Finset.sum_eq_single (maskEmpty n)]
  · rw [one_apply', if_pos rfl, empty_xor, sb_empty_left]; simp [sg]
  · intro b _ hb; rw [one_apply', if_neg hb]; simp
  · simp

theorem ca_mul_one {n : Nat} {F : BaseField} (x : CA n F) : x * 1 = x := by
  apply ca_ext; intro u
  rw [mul_apply', Finset.sum_eq_single u]
  · rw [xor_self', one_apply', if_pos rfl, sb_empty_right]; simp [sg]
  · intro b _ hb
    rw [one_apply', if_neg]; · simp
    intro h; apply hb
    have := congrArg (fun m => maskXor m u) h
    simp only [xor_cancel_right, empty_xor] at this; exact this
  · simp

theorem ca_left_distrib {n : Nat} {F : BaseField} (x y z : CA n F) : x * (y + z) = x * y + x * z := by
  apply ca_ext; intro u
  simp only [mul_apply', add_apply', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; ring

theorem ca_right_distrib {n : Nat} {F : BaseField} (x y z : CA n F) : (x + y) * z = x * z + y * z := by
  apply ca_ext; intro u
  simp only [mul_apply', add_apply', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; ring

theorem ca_zero_mul {n : Nat} {F : BaseField} (x : CA n F) : 0 * x = 0 := by
  apply ca_ext; intro u; simp [mul_apply', zero_apply']

theorem ca_mul_zero {n : Nat} {F : BaseField} (x : CA n F) : x * 0 = 0 := by
  apply ca_ext; intro u; simp [mul_apply', zero_apply']

instance caRing (n : Nat) (F : BaseField) : Ring (CA n F) :=
  { caACG n F, caMul n F, caOne n F with
    mul_assoc := ca_mul_assoc
    one_mul := ca_one_mul
    mul_one := ca_mul_one
    left_distrib := ca_left_distrib
    right_distrib := ca_right_distrib
    zero_mul := ca_zero_mul
    mul_zero := ca_mul_zero }

theorem smul_mul' {n : Nat} {F : BaseField} (c : F.carrier) (x y : CA n F) : (c • x) * y = c • (x * y) := by
  apply ca_ext; intro u
  simp only [mul_apply', smul_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

theorem mul_smul' {n : Nat} {F : BaseField} (c : F.carrier) (x y : CA n F) : x * (c • y) = c • (x * y) := by
  apply ca_ext; intro u
  simp only [mul_apply', smul_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring


theorem half (F : BaseField) {a b : F.carrier} (h : a + a = 2 * b) : a = b :=
  mul_left_cancel₀ (two_ne F) (by linear_combination h)

def bas {n : Nat} (F : BaseField) (s : Mask n) : CA n F := clBasis n F s

theorem bas_apply {n : Nat} {F : BaseField} (s t : Mask n) : bas F s t = if t = s then 1 else 0 := by
  show (if maskEq n t s then F.one else F.zero) = _
  by_cases h : t = s
  · rw [if_pos ((maskEq_iff n _ _).mpr h), if_pos h]; rfl
  · rw [if_neg (by rw [maskEq_iff]; exact h), if_neg h]; rfl

theorem bas_empty {n : Nat} {F : BaseField} : bas F (maskEmpty n) = (1 : CA n F) := rfl

theorem mul_bas_apply {n : Nat} {F : BaseField} (x : CA n F) (t u : Mask n) :
    (x * bas F t) u = sg F (signBool n (maskXor u t) t) * x (maskXor u t) := by
  rw [mul_apply', Finset.sum_eq_single (maskXor u t)]
  · rw [xor_assoc', xor_comm' t u, xor_cancel_left, bas_apply, if_pos rfl, mul_one]
  · intro b _ hb
    rw [bas_apply, if_neg, mul_zero, mul_zero]
    intro h; apply hb; rw [← h, xor_comm' b u, xor_cancel_left]
  · simp

theorem bas_mul_apply {n : Nat} {F : BaseField} (x : CA n F) (t u : Mask n) :
    (bas F t * x) u = sg F (signBool n t (maskXor t u)) * x (maskXor t u) := by
  rw [mul_apply', Finset.sum_eq_single t]
  · rw [bas_apply, if_pos rfl, one_mul]
  · intro b _ hb
    rw [bas_apply, if_neg hb, zero_mul, mul_zero]
  · simp

theorem bas_mul_bas {n : Nat} {F : BaseField} (s t : Mask n) :
    bas F s * bas F t = sg F (signBool n s t) • bas F (maskXor s t) := by
  apply ca_ext; intro u
  rw [bas_mul_apply, smul_apply', bas_apply, bas_apply]
  have hiff : maskXor s u = t ↔ u = maskXor s t := by
    constructor
    · intro h; rw [← h, xor_cancel_left]
    · intro h; rw [h, xor_cancel_left]
  by_cases h : maskXor s u = t
  · rw [if_pos h, if_pos (hiff.mp h), h]
  · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]; simp only [mul_zero]

theorem expand {n : Nat} {F : BaseField} (x : CA n F) : x = ∑ s, x s • bas F s := by
  apply ca_ext; intro u
  rw [sum_apply', Finset.sum_eq_single u]
  · rw [smul_apply', bas_apply, if_pos rfl, mul_one]
  · intro b _ hb; rw [smul_apply', bas_apply, if_neg (Ne.symm hb), mul_zero]
  · simp

/-- commutation with a basis element, coefficientwise -/
theorem bas_comm_iff_coef {n : Nat} {F : BaseField} (x : CA n F) (t : Mask n)
    (h : ∀ S, x S ≠ 0 → signBool n t S = signBool n S t) : bas F t * x = x * bas F t := by
  apply ca_ext; intro u
  rw [bas_mul_apply, mul_bas_apply, xor_comm' u t]
  by_cases hx : x (maskXor t u) = 0
  · rw [hx]; ring
  · rw [h _ hx]

theorem coef_of_comm {n : Nat} {F : BaseField} (x : CA n F) (t : Mask n)
    (h : bas F t * x = x * bas F t) (S : Mask n) (hS : signBool n t S ≠ signBool n S t) :
    x S = 0 := by
  have := congrFun h (maskXor t S)
  rw [bas_mul_apply, mul_bas_apply, xor_cancel_left, xor_comm' t S, xor_cancel_right] at this
  have h2 : sg F (signBool n t S) = - sg F (signBool n S t) := by
    cases h1 : signBool n t S <;> cases h2 : signBool n S t <;> simp_all [sg]
  rw [h2] at this
  have h3 : sg F (signBool n S t) * x S = 0 := by
    apply eq_zero_of_eq_neg; linear_combination -this
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exfalso; revert h4; cases signBool n S t <;> simp [sg]
  · exact h4

/-! singletons -/
theorem single_zero (n : Nat) : (maskSingle (0 : Fin (n+1))) 0 = true := by simp [maskSingle]
theorem single_zero_tail (n : Nat) : maskTail (maskSingle (0 : Fin (n+1))) = maskEmpty n := by
  funext j; simp [maskSingle, maskTail, maskEmpty, Fin.succ_ne_zero]
theorem single_succ (n : Nat) (i : Fin n) : (maskSingle i.succ) 0 = false := by
  simp [maskSingle, (Fin.succ_ne_zero i).symm]
theorem single_succ_tail (n : Nat) (i : Fin n) : maskTail (maskSingle i.succ) = maskSingle i := by
  funext j; simp [maskSingle, maskTail]

theorem par_single : ∀ (n : Nat) (i : Fin n), maskParity n (maskSingle i) = true := by
  intro n; induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show xor _ (maskParity n (maskTail _)) = true
      rw [single_zero, single_zero_tail, par_empty]; rfl
    · show xor _ (maskParity n (maskTail _)) = true
      rw [single_succ, single_succ_tail, ih]; rfl

theorem rev_single : ∀ (n : Nat) (i : Fin n), revBool n (maskSingle i) = false := by
  intro n; induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show xor (maskParity n (maskTail _) && _) (revBool n (maskTail _)) = false
      rw [single_zero, single_zero_tail, par_empty, rev_empty]; rfl
    · show xor (maskParity n (maskTail _) && _) (revBool n (maskTail _)) = false
      rw [single_succ, single_succ_tail, ih]; simp

theorem and_single {n : Nat} (s : Mask n) (i : Fin n) :
    mAnd s (maskSingle i) = if s i then maskSingle i else maskEmpty n := by
  funext j
  by_cases hj : j = i
  · subst hj; cases h : s j <;> simp [mAnd, maskSingle, maskEmpty, h]
  · cases h : s i <;> simp [mAnd, maskSingle, maskEmpty, hj]

theorem par_and_single {n : Nat} (s : Mask n) (i : Fin n) :
    maskParity n (mAnd s (maskSingle i)) = s i := by
  rw [and_single]; cases s i
  · simp [par_empty]
  · simp [par_single]

theorem and_xor {n : Nat} (s t u : Mask n) : mAnd s (maskXor t u) = maskXor (mAnd s t) (mAnd s u) := by
  funext j; simp only [mAnd, maskXor]; cases s j <;> cases t j <;> cases u j <;> rfl

theorem sb_single_self {n : Nat} (i : Fin n) : signBool n (maskSingle i) (maskSingle i) = true := by
  rw [sb_self, rev_single, par_single]; rfl

theorem sb_single_swap {n : Nat} (i j : Fin n) (h : i ≠ j) :
    xor (signBool n (maskSingle i) (maskSingle j)) (signBool n (maskSingle j) (maskSingle i)) = true := by
  rw [sb_swap, par_single, par_single, par_and_single]
  simp [maskSingle, Ne.symm h]

def e {n : Nat} (F : BaseField) (i : Fin n) : CA n F := bas F (maskSingle i)

theorem e_sq {n : Nat} {F : BaseField} (i : Fin n) : e F i * e F i = -1 := by
  unfold e; rw [bas_mul_bas, sb_single_self, xor_self', bas_empty]; simp [sg]

theorem e_anti {n : Nat} {F : BaseField} (i j : Fin n) (h : i ≠ j) : e F i * e F j = -(e F j * e F i) := by
  unfold e; rw [bas_mul_bas, bas_mul_bas, xor_comm' (maskSingle j)]
  have := congrArg (sg F) (sb_single_swap i j h)
  rw [sg_xor] at this
  have h2 : sg F (signBool n (maskSingle i) (maskSingle j)) = - sg F (signBool n (maskSingle j) (maskSingle i)) := by
    generalize signBool n (maskSingle i) (maskSingle j) = A at this ⊢
    generalize signBool n (maskSingle j) (maskSingle i) = B at this ⊢
    have hne := neg_one_ne_one F
    cases A <;> cases B <;> simp only [sg, Bool.false_eq_true, if_false, if_true, mul_one, one_mul, neg_neg, mul_neg] at this ⊢
    · exact absurd this.symm hne
    · exact absurd this.symm hne
  rw [h2, neg_smul]

theorem e_anticomm {n : Nat} {F : BaseField} (i j : Fin n) :
    e F i * e F j + e F j * e F i = (if i = j then (-2 : F.carrier) else 0) • (1 : CA n F) := by
  by_cases h : i = j
  · subst h; rw [e_sq, if_pos rfl]; apply ca_ext; intro s
    simp only [add_apply', neg_apply', smul_apply']; ring
  · rw [e_anti i j h, if_neg h, zero_smul]; abel

theorem clVec_eq {n : Nat} {F : BaseField} (v : Fin n → F.carrier) :
    (clVec n F v : CA n F) = ∑ i, v i • e F i := by
  apply ca_ext; intro s
  show sumFin F n _ = _
  rw [sumFin_eq, sum_apply']
  apply Finset.sum_congr rfl; intro i _
  rw [smul_apply']; unfold e; rw [bas_apply]
  by_cases h : s = maskSingle i
  · rw [if_pos ((maskEq_iff n _ _).mpr h), if_pos h, mul_one]
  · rw [if_neg (by rw [maskEq_iff]; exact h), if_neg h, mul_zero]; rfl

def ip {n : Nat} (F : BaseField) (a b : Fin n → F.carrier) : F.carrier := ∑ i, a i * b i

def vec {n : Nat} (F : BaseField) (v : Fin n → F.carrier) : CA n F := clVec n F v

theorem vec_eq {n : Nat} {F : BaseField} (v : Fin n → F.carrier) : vec F v = ∑ i, v i • e F i := clVec_eq v

theorem vec_mul_vec {n : Nat} {F : BaseField} (a b : Fin n → F.carrier) :
    vec F a * vec F b = ∑ x, ∑ y, (a x * b y) • (e F x * e F y) := by
  rw [vec_eq, vec_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [smul_mul', mul_smul', smul_smul]

theorem vec_anticomm {n : Nat} {F : BaseField} (a b : Fin n → F.carrier) :
    vec F a * vec F b + vec F b * vec F a = (-2 * ip F a b) • (1 : CA n F) := by
  rw [vec_mul_vec, vec_mul_vec]
  rw [Finset.sum_comm (f := fun x y => (b x * a y) • (e F x * e F y))]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have : ∀ x y : Fin n, (a x * b y) • (e F x * e F y) + (b y * a x) • (e F y * e F x)
      = (if x = y then -2 * (a x * b x) else 0) • (1 : CA n F) := by
    intro x y
    rw [mul_comm (b y), ← smul_add, e_anticomm, smul_smul]
    by_cases h : x = y
    · subst h; rw [if_pos rfl, if_pos rfl]; ring_nf
    · rw [if_neg h, if_neg h]; simp
  simp only [this, ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold ip; rw [Finset.mul_sum]


/-! reversion -/
def rv {n : Nat} {F : BaseField} (x : CA n F) : CA n F := clRev n F x

theorem rv_apply {n : Nat} {F : BaseField} (x : CA n F) (s : Mask n) : rv x s = sg F (revBool n s) * x s :=
  applySign_eq F _ _

theorem rv_mul {n : Nat} {F : BaseField} (x y : CA n F) : rv (x * y) = rv y * rv x := by
  apply ca_ext; intro u
  rw [rv_apply, mul_apply', mul_apply', Finset.mul_sum, sum_xor F u]
  apply Finset.sum_congr rfl; intro s _
  rw [xor_cancel_right, rv_apply, rv_apply]
  have hc := congrArg (sg F) (rev_xor n s (maskXor s u))
  rw [xor_cancel_left] at hc
  simp only [sg_xor] at hc
  linear_combination (sg F (signBool n (maskXor s u) s) * x (maskXor s u) * y s) * hc +
    (sg F (revBool n s) * sg F (revBool n (maskXor s u)) * sg F (signBool n s (maskXor s u)) *
      x (maskXor s u) * y s) * sg_sq F (signBool n (maskXor s u) s)

theorem rv_add {n : Nat} {F : BaseField} (x y : CA n F) : rv (x + y) = rv x + rv y := by
  apply ca_ext; intro u; simp only [rv_apply, add_apply']; ring

theorem rv_neg {n : Nat} {F : BaseField} (x : CA n F) : rv (-x) = -rv x := by
  apply ca_ext; intro u; simp only [rv_apply, neg_apply']; ring

theorem rv_smul {n : Nat} {F : BaseField} (c : F.carrier) (x : CA n F) : rv (c • x) = c • rv x := by
  apply ca_ext; intro u; simp only [rv_apply, smul_apply']; ring

theorem rv_bas {n : Nat} {F : BaseField} (s : Mask n) : rv (bas F s) = sg F (revBool n s) • bas F s := by
  apply ca_ext; intro u; rw [rv_apply, smul_apply', bas_apply]
  by_cases h : u = s
  · subst h; simp
  · simp [h]

theorem rv_one {n : Nat} {F : BaseField} : rv (1 : CA n F) = 1 := by
  rw [← bas_empty, rv_bas, rev_empty]; simp [sg]

theorem rv_e {n : Nat} {F : BaseField} (i : Fin n) : rv (e F i) = e F i := by
  unfold e; rw [rv_bas, rev_single]; simp [sg]

theorem vec_apply {n : Nat} {F : BaseField} (v : Fin n → F.carrier) (u : Mask n) :
    vec F v u = ∑ i, if u = maskSingle i then v i else 0 := by
  show sumFin F n _ = _
  rw [sumFin_eq]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : u = maskSingle i
  · rw [if_pos ((maskEq_iff n _ _).mpr h), if_pos h]
  · rw [if_neg (by rw [maskEq_iff]; exact h), if_neg h]; rfl

theorem rv_vec {n : Nat} {F : BaseField} (v : Fin n → F.carrier) : rv (vec F v) = vec F v := by
  apply ca_ext; intro u; rw [rv_apply, vec_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : u = maskSingle i
  · rw [if_pos h, h, rev_single]; simp [sg]
  · rw [if_neg h, mul_zero]

theorem vec_supp {n : Nat} {F : BaseField} (v : Fin n → F.carrier) (u : Mask n) (h : vec F v u ≠ 0) :
    ∃ i, u = maskSingle i := by
  rw [vec_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases h2 : u = maskSingle i
  · exact ⟨i, h2⟩
  · rw [if_neg h2] at hi; exact absurd rfl hi

theorem vec_sub_smul {n : Nat} {F : BaseField} (w u : Fin n → F.carrier) (c : F.carrier) :
    vec F (fun i => w i - c * u i) = vec F w - c • vec F u := by
  rw [vec_eq, vec_eq, vec_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [sub_smul, smul_smul]

theorem half_ca {n : Nat} {F : BaseField} (X : CA n F) (c : F.carrier)
    (h : X + X = (2 * c) • (1 : CA n F)) : X = c • 1 := by
  apply ca_ext; intro s
  have := congrFun h s
  simp only [add_apply', smul_apply'] at this
  rw [smul_apply']; apply half F; linear_combination this

theorem vec_sq {n : Nat} {F : BaseField} (v : Fin n → F.carrier) (hv : ip F v v = 1) :
    vec F v * vec F v = -1 := by
  have := vec_anticomm v v
  rw [hv] at this
  have h2 := half_ca _ (-1) (by rw [this]; congr 1; ring)
  rw [h2, neg_one_smul]

theorem reflect {n : Nat} {F : BaseField} (v w : Fin n → F.carrier) (hv : ip F v v = 1) :
    vec F v * vec F w * vec F v = vec F (fun i => w i - (2 * ip F w v) * v i) := by
  rw [vec_sub_smul]
  have h1 := vec_anticomm w v
  have h2 : vec F w * vec F v = (-2 * ip F w v) • (1 : CA n F) - vec F v * vec F w := by
    rw [← h1]; abel
  rw [mul_assoc, h2, mul_sub, mul_smul', mul_one, ← mul_assoc, vec_sq v hv]
  rw [neg_one_mul, neg_mul, neg_smul]; abel

theorem isUnit_ip {n : Nat} {F : BaseField} (v : Fin n → F.carrier) (h : IsUnitVec n F v) : ip F v v = 1 := by
  unfold IsUnitVec at h; rw [sumFin_eq] at h; exact h

/-! parity support -/
def PS {n : Nat} {F : BaseField} (p : Bool) (x : CA n F) : Prop := ∀ s, x s ≠ 0 → maskParity n s = p

theorem PS_mul {n : Nat} {F : BaseField} {p q : Bool} {x y : CA n F} (hx : PS p x) (hy : PS q y) :
    PS (xor p q) (x * y) := by
  intro u hu
  rw [mul_apply'] at hu
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 : x s ≠ 0 := by intro h; apply hs; rw [h]; ring
  have h2 : y (maskXor s u) ≠ 0 := by intro h; apply hs; rw [h]; ring
  have := par_xor n s (maskXor s u)
  rw [xor_cancel_left, hx s h1, hy _ h2] at this
  exact this

theorem PS_vec {n : Nat} {F : BaseField} (v : Fin n → F.carrier) : PS true (vec F v) := by
  intro u hu
  obtain ⟨i, rfl⟩ := vec_supp v u hu
  exact par_single n i

theorem PS_rv {n : Nat} {F : BaseField} {p : Bool} {x : CA n F} (hx : PS p x) : PS p (rv x) := by
  intro u hu; rw [rv_apply] at hu; apply hx; intro h; apply hu; rw [h, mul_zero]

theorem PS_one {n : Nat} {F : BaseField} : PS false (1 : CA n F) := by
  intro u hu; rw [one_apply'] at hu
  by_cases h : u = maskEmpty n
  · rw [h, par_empty]
  · rw [if_neg h] at hu; exact absurd rfl hu

/-! Spin invariants -/
def toCA {n : Nat} {F : BaseField} (x : Cl n F) : CA n F := x

theorem toCA_one {n : Nat} {F : BaseField} : toCA (clOne n F) = (1 : CA n F) := rfl
theorem toCA_pair {n : Nat} {F : BaseField} (v w : Fin n → F.carrier) (g : Cl n F) :
    toCA (clMul n F (clMul n F (clVec n F v) (clVec n F w)) g) = vec F v * vec F w * toCA g := rfl

theorem spin_inv {n : Nat} {F : BaseField} (g : Cl n F) (hg : IsSpin n F g) :
    rv (toCA g) * toCA g = 1 ∧ toCA g * rv (toCA g) = 1 ∧ PS false (toCA g) ∧
      ∀ w : Fin n → F.carrier, ∃ w', toCA g * vec F w * rv (toCA g) = vec F w' := by
  induction hg with
  | one =>
    rw [toCA_one, rv_one, mul_one]
    exact ⟨rfl, rfl, PS_one, fun w => ⟨w, by rw [mul_one, one_mul]⟩⟩
  | mul_pair v w hv hw g _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hv' := isUnit_ip v hv
    have hw' := isUnit_ip w hw
    rw [toCA_pair]
    have hr : rv (vec F v * vec F w * toCA g) = rv (toCA g) * vec F w * vec F v := by
      rw [rv_mul, rv_mul, rv_vec, rv_vec, mul_assoc]
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc rv (toCA g) * vec F w * vec F v * (vec F v * vec F w * toCA g)
          = rv (toCA g) * (vec F w * (vec F v * vec F v) * vec F w) * toCA g := by noncomm_ring
        _ = 1 := by rw [vec_sq v hv', mul_neg_one, neg_mul, vec_sq w hw', neg_neg, mul_one, i1]
    · calc vec F v * vec F w * toCA g * (rv (toCA g) * vec F w * vec F v)
          = vec F v * (vec F w * (toCA g * rv (toCA g)) * vec F w) * vec F v := by noncomm_ring
        _ = 1 := by rw [i2, mul_one, vec_sq w hw', mul_neg_one, neg_mul, vec_sq v hv', neg_neg]
    · have := PS_mul (PS_mul (PS_vec v) (PS_vec w)) i3
      simpa using this
    · intro u
      obtain ⟨y, hy⟩ := i4 u
      refine ⟨fun i => (fun i => y i - (2 * ip F y w) * w i) i -
        (2 * ip F (fun i => y i - (2 * ip F y w) * w i) v) * v i, ?_⟩
      rw [← reflect v _ hv', ← reflect w _ hw', ← hy]
      noncomm_ring

/-! weights and bivectors -/
theorem weight_eq : ∀ (n : Nat) (s : Mask n), maskWeight n s = ∑ i, if s i then 1 else 0 := by
  intro n; induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [Fin.sum_univ_succ, maskWeight, ih]; rfl

theorem weight_card {n : Nat} (s : Mask n) :
    maskWeight n s = (Finset.univ.filter (fun i => s i = true)).card := by
  rw [weight_eq, Finset.card_filter]

theorem par_weight : ∀ (n : Nat) (s : Mask n), maskParity n s = decide (maskWeight n s % 2 = 1) := by
  intro n; induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [maskParity, maskWeight, ih]
    rcases Nat.mod_two_eq_zero_or_one (maskWeight n (maskTail s)) with h | h <;>
    by_cases h0 : s 0 = true <;> simp_all [Nat.add_mod]

theorem weight_two {n : Nat} (s : Mask n) (h : maskWeight n s = 2) :
    ∃ i j, i ≠ j ∧ s = maskXor (maskSingle i) (maskSingle j) := by
  rw [weight_card, Finset.card_eq_two] at h
  obtain ⟨x, y, hxy, hs⟩ := h
  refine ⟨x, y, hxy, ?_⟩
  funext k
  have hk : s k = true ↔ k = x ∨ k = y := by
    have := congrArg (k ∈ ·) hs; simpa using this
  simp only [maskXor, maskSingle]
  by_cases h1 : k = x
  · subst h1; have := hk.mpr (Or.inl rfl); simp [this, hxy]
  · by_cases h2 : k = y
    · subst h2; have := hk.mpr (Or.inr rfl); simp [this, h1]
    · have : s k = false := by
        cases h3 : s k
        · rfl
        · exact absurd (hk.mp h3) (by tauto)
      simp [this, h1, h2]

theorem weight_pair {n : Nat} (i j : Fin n) (h : i ≠ j) :
    maskWeight n (maskXor (maskSingle i) (maskSingle j)) = 2 := by
  rw [weight_card]
  have : Finset.univ.filter (fun k => maskXor (maskSingle i) (maskSingle j) k = true) = {i, j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, maskXor, maskSingle]
    by_cases h1 : k = i
    · subst h1; simp [h]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [this, Finset.card_pair h]

theorem pair_ne_empty {n : Nat} (i j : Fin n) (h : i ≠ j) :
    maskXor (maskSingle i) (maskSingle j) ≠ maskEmpty n := by
  intro h2; have := congrFun h2 i; simp [maskXor, maskSingle, maskEmpty, h] at this

def Bv {n : Nat} {F : BaseField} (x : CA n F) : Prop := ∀ s, maskWeight n s ≠ 2 → x s = 0

theorem Bv_add {n : Nat} {F : BaseField} {x y : CA n F} (hx : Bv x) (hy : Bv y) : Bv (x + y) := by
  intro s hs; rw [add_apply', hx s hs, hy s hs, add_zero]
theorem Bv_smul {n : Nat} {F : BaseField} (c : F.carrier) {x : CA n F} (hx : Bv x) : Bv (c • x) := by
  intro s hs; rw [smul_apply', hx s hs, mul_zero]
theorem Bv_neg {n : Nat} {F : BaseField} {x : CA n F} (hx : Bv x) : Bv (-x) := by
  intro s hs; rw [neg_apply', hx s hs, neg_zero]
theorem Bv_sum {n : Nat} {F : BaseField} (S : Finset (Mask n)) (f : Mask n → CA n F)
    (h : ∀ s ∈ S, Bv (f s)) : Bv (∑ s ∈ S, f s) := by
  intro u hu; rw [sum_apply']; exact Finset.sum_eq_zero (fun s hs => h s hs u hu)

theorem sc_comm {n : Nat} {F : BaseField} (x y : CA n F) : (x * y) (maskEmpty n) = (y * x) (maskEmpty n) := by
  rw [mul_apply', mul_apply']
  apply Finset.sum_congr rfl; intro s _
  rw [xor_empty]; ring

theorem e_eq_vec {n : Nat} {F : BaseField} (i : Fin n) : e F i = vec F (fun k => if k = i then 1 else 0) := by
  rw [vec_eq]; simp [ite_smul]

theorem e_unit {n : Nat} {F : BaseField} (i : Fin n) : IsUnitVec n F (fun k => if k = i then 1 else 0) := by
  unfold IsUnitVec; rw [sumFin_eq]
  show ∑ x, (if x = i then (1:F.carrier) else 0) * (if x = i then 1 else 0) = 1
  simp

theorem bas_pair {n : Nat} {F : BaseField} (i j : Fin n) :
    bas F (maskXor (maskSingle i) (maskSingle j)) = sg F (signBool n (maskSingle i) (maskSingle j)) • (e F i * e F j) := by
  unfold e; rw [bas_mul_bas, smul_smul, sg_sq, one_smul]

theorem vecvec_biv {n : Nat} {F : BaseField} (A B : Fin n → F.carrier) (u : Mask n)
    (hu : u ≠ maskEmpty n) (hw : maskWeight n u ≠ 2) : (vec F A * vec F B) u = 0 := by
  rw [mul_apply']
  apply Finset.sum_eq_zero; intro s _
  by_cases h1 : vec F A s = 0
  · rw [h1]; ring
  by_cases h2 : vec F B (maskXor s u) = 0
  · rw [h2]; ring
  exfalso
  obtain ⟨k, hk⟩ := vec_supp A s h1
  obtain ⟨l, hl⟩ := vec_supp B _ h2
  have hu' : u = maskXor (maskSingle k) (maskSingle l) := by rw [← hk, ← hl, xor_cancel_left]
  by_cases hkl : k = l
  · subst hkl; rw [xor_self'] at hu'; exact hu hu'
  · exact hw (hu' ▸ weight_pair k l hkl)

theorem refl_biv {n : Nat} {F : BaseField} (v : Fin n → F.carrier) (hv : ip F v v = 1) (x : CA n F)
    (hx : Bv x) : Bv (vec F v * x * vec F v) := by
  rw [expand x]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul', smul_mul']
  apply Bv_sum; intro s _
  by_cases hs : x s = 0
  · rw [hs, zero_smul]; intro u _; rfl
  apply Bv_smul
  have hw : maskWeight n s = 2 := by by_contra h; exact hs (hx s h)
  obtain ⟨i, j, hij, rfl⟩ := weight_two s hw
  rw [bas_pair, mul_smul', smul_mul']
  apply Bv_smul
  have key : vec F v * (e F i * e F j) * vec F v =
      -((vec F v * e F i * vec F v) * (vec F v * e F j * vec F v)) := by
    have : (vec F v * e F i * vec F v) * (vec F v * e F j * vec F v) =
        vec F v * e F i * (vec F v * vec F v) * e F j * vec F v := by noncomm_ring
    rw [this, vec_sq v hv]; noncomm_ring
  rw [key]
  apply Bv_neg
  rw [e_eq_vec i, e_eq_vec j, reflect v _ hv, reflect v _ hv]
  intro u hu
  by_cases h0 : u = maskEmpty n
  · subst h0
    rw [← reflect v _ hv, ← reflect v _ hv, ← e_eq_vec, ← e_eq_vec]
    have : vec F v * e F i * vec F v * (vec F v * e F j * vec F v) =
        vec F v * (e F i * (vec F v * vec F v) * e F j * vec F v) := by noncomm_ring
    rw [this, vec_sq v hv, sc_comm]
    have h2 : e F i * -1 * e F j * vec F v * vec F v = -(e F i * e F j * (vec F v * vec F v)) := by
      noncomm_ring
    rw [h2, vec_sq v hv, mul_neg_one, neg_neg]
    unfold e; rw [bas_mul_bas, smul_apply', bas_apply, if_neg (pair_ne_empty i j hij).symm, mul_zero]
  · exact vecvec_biv _ _ u h0 hu

theorem spin_conj_biv {n : Nat} {F : BaseField} (g : Cl n F) (hg : IsSpin n F g) (x : CA n F) (hx : Bv x) :
    Bv (toCA g * x * rv (toCA g)) := by
  induction hg with
  | one => rw [toCA_one, rv_one, one_mul, mul_one]; exact hx
  | mul_pair v w hv hw g _ ih =>
    rw [toCA_pair, rv_mul, rv_mul, rv_vec, rv_vec]
    have : vec F v * vec F w * toCA g * x * (rv (toCA g) * (vec F w * vec F v)) =
        vec F v * (vec F w * (toCA g * x * rv (toCA g)) * vec F w) * vec F v := by noncomm_ring
    rw [this]; exact refl_biv v (isUnit_ip v hv) _ (refl_biv w (isUnit_ip w hw) _ ih)

def SP {n : Nat} {F : BaseField} (x : CA n F) : Prop := IsSpin n F x

theorem SP_mul {n : Nat} {F : BaseField} {x y : CA n F} (hx : SP x) (hy : SP y) : SP (x * y) := by
  unfold SP at *
  induction hx with
  | one => have : clMul n F (clOne n F) y = y := ca_one_mul y
           show IsSpin n F (clMul n F (clOne n F) y)
           rw [this]; exact hy
  | mul_pair v w hv hw g _ ih =>
    have : clMul n F (clMul n F (clMul n F (clVec n F v) (clVec n F w)) g) y =
        clMul n F (clMul n F (clVec n F v) (clVec n F w)) (clMul n F g y) :=
      ca_mul_assoc (vec F v * vec F w) (toCA g) y
    show IsSpin n F (clMul n F (clMul n F (clMul n F (clVec n F v) (clVec n F w)) g) y)
    rw [this]; exact IsSpin.mul_pair v w hv hw _ ih

theorem SP_one {n : Nat} {F : BaseField} : SP (1 : CA n F) := IsSpin.one

theorem SP_ee {n : Nat} {F : BaseField} (i j : Fin n) : SP (e F i * e F j) := by
  unfold SP
  rw [show e F i * e F j = vec F (fun k => if k = i then 1 else 0) * vec F (fun k => if k = j then 1 else 0) * 1 by
    rw [mul_one, ← e_eq_vec, ← e_eq_vec]]
  exact IsSpin.mul_pair _ _ (e_unit i) (e_unit j) _ IsSpin.one

theorem ee_sq {n : Nat} {F : BaseField} (i j : Fin n) (h : i ≠ j) : (e F i * e F j) * (e F i * e F j) = -1 := by
  have : (e F i * e F j) * (e F i * e F j) = e F i * (e F j * e F i) * e F j := by noncomm_ring
  rw [this, ← neg_neg (e F j * e F i), ← e_anti i j h]
  have : e F i * -(e F i * e F j) * e F j = -((e F i * e F i) * (e F j * e F j)) := by noncomm_ring
  rw [this, e_sq, e_sq]; noncomm_ring

theorem SP_neg_one {n : Nat} {F : BaseField} (hn : 2 ≤ n) : SP (-1 : CA n F) := by
  rw [← ee_sq (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
  exact SP_mul (SP_ee _ _) (SP_ee _ _)

theorem SP_neg {n : Nat} {F : BaseField} (hn : 2 ≤ n) {x : CA n F} (hx : SP x) : SP (-x) := by
  rw [← neg_one_mul]; exact SP_mul (SP_neg_one hn) hx

theorem sg_smul {n : Nat} {F : BaseField} (b : Bool) (x : CA n F) : sg F b • x = if b then -x else x := by
  cases b <;> simp [sg]

theorem SP_sg {n : Nat} {F : BaseField} (hn : 2 ≤ n) (b : Bool) {x : CA n F} (hx : SP x) : SP (sg F b • x) := by
  rw [sg_smul]; cases b
  · exact hx
  · exact SP_neg hn hx

theorem SP_bas_pair {n : Nat} {F : BaseField} (hn : 2 ≤ n) (i j : Fin n) :
    SP (bas F (maskXor (maskSingle i) (maskSingle j))) := by
  rw [bas_pair]; exact SP_sg hn _ (SP_ee i j)

theorem SP_bas_xor {n : Nat} {F : BaseField} (hn : 2 ≤ n) {s t : Mask n} (hs : SP (bas F s)) (ht : SP (bas F t)) :
    SP (bas F (maskXor s t)) := by
  have : bas F (maskXor s t) = sg F (signBool n s t) • (bas F s * bas F t) := by
    rw [bas_mul_bas, smul_smul, sg_sq, one_smul]
  rw [this]; exact SP_sg hn _ (SP_mul hs ht)

def mk {n : Nat} (k : Nat) : Mask n := fun i => decide (i.val < 2 * k)

theorem SP_mk {n : Nat} {F : BaseField} (hn : 2 ≤ n) : ∀ k, 2 * k ≤ n → SP (bas F (mk (n := n) k)) := by
  intro k; induction k with
  | zero =>
    intro _
    have : mk (n := n) 0 = maskEmpty n := by funext i; simp [mk, maskEmpty]
    rw [this, bas_empty]; exact SP_one
  | succ k ih =>
    intro hk
    have : mk (n := n) (k+1) = maskXor (mk k) (maskXor (maskSingle ⟨2*k, by omega⟩) (maskSingle ⟨2*k+1, by omega⟩)) := by
      funext i
      rcases i with ⟨i, hi⟩
      simp only [mk, maskXor, maskSingle, Fin.mk.injEq]
      by_cases h1 : i < 2 * k
      · have : i < 2 * (k+1) := by omega
        simp [h1, this, show i ≠ 2*k by omega, show i ≠ 2*k+1 by omega]
      · by_cases h2 : i = 2 * k
        · subst h2; simp
        · by_cases h3 : i = 2 * k + 1
          · subst h3; have : 2*k+1 < 2*(k+1) := by omega
            simp [this]
          · have : ¬ i < 2 * (k+1) := by omega
            simp [h1, h2, h3, this]
    rw [this]
    exact SP_bas_xor hn (ih (by omega)) (SP_bas_pair hn _ _)

def om (n : Nat) (F : BaseField) : CA n F := bas F (maskFull n)

theorem SP_om {n : Nat} {F : BaseField} (hn : 2 ≤ n) (he : n % 2 = 0) : SP (om n F) := by
  have : maskFull n = mk (n / 2) := by
    funext i; simp only [maskFull, mk]; rcases i with ⟨i, hi⟩; simp only; symm
    simp only [decide_eq_true_eq]; omega
  unfold om; rw [this]; exact SP_mk hn _ (by omega)

theorem par_full : ∀ n, maskParity n (maskFull n) = decide (n % 2 = 1) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    show xor true (maskParity n (maskFull n)) = _
    rw [ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem rev_full : ∀ n, revBool n (maskFull n) = decide (n % 4 = 2 ∨ n % 4 = 3) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    show xor (maskParity n (maskFull n) && true) (revBool n (maskFull n)) = _
    rw [ih, par_full]
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h
    · have h1 : n % 2 = 0 := by omega
      have h2 : (n+1) % 4 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n+1) % 4 = 2 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 0 := by omega
      have h2 : (n+1) % 4 = 3 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n+1) % 4 = 0 := by omega
      simp [h, h1, h2]

theorem om_sq {n : Nat} {F : BaseField} :
    om n F * om n F = sg F (xor (revBool n (maskFull n)) (maskParity n (maskFull n))) • (1 : CA n F) := by
  unfold om; rw [bas_mul_bas, xor_self', sb_self, bas_empty]

theorem rv_om {n : Nat} {F : BaseField} : rv (om n F) = sg F (revBool n (maskFull n)) • om n F := rv_bas _

theorem and_full {n : Nat} (s : Mask n) : mAnd (maskFull n) s = s := by
  funext i; simp [mAnd, maskFull]

theorem om_comm_even {n : Nat} {F : BaseField} (x : CA n F) (hx : PS false x) : om n F * x = x * om n F := by
  apply bas_comm_iff_coef; intro S hS
  have := sb_swap n (maskFull n) S
  rw [and_full, hx S hS, Bool.and_false, Bool.false_xor] at this
  revert this; cases signBool n (maskFull n) S <;> cases signBool n S (maskFull n) <;> simp

theorem om_anti_e {n : Nat} {F : BaseField} (he : n % 2 = 0) (i : Fin n) : om n F * e F i = -(e F i * om n F) := by
  unfold om e
  rw [bas_mul_bas, bas_mul_bas, xor_comm' (maskSingle i)]
  have := sb_swap n (maskFull n) (maskSingle i)
  rw [and_full, par_single, par_full, show decide (n % 2 = 1) = false by simp; omega] at this
  simp only [Bool.false_and, Bool.false_xor] at this
  rw [← neg_smul]; congr 1
  revert this; cases signBool n (maskFull n) (maskSingle i) <;> cases signBool n (maskSingle i) (maskFull n) <;> simp [sg]

theorem empty_ne_full {n : Nat} (hn : 1 ≤ n) : maskEmpty n ≠ maskFull n := by
  intro h; have := congrFun h ⟨0, by omega⟩; simp [maskEmpty, maskFull] at this

theorem cent_zero {n : Nat} {F : BaseField} (hn : 2 ≤ n) (z : CA n F)
    (hz : ∀ h : Cl n F, IsSpin n F h → clMul n F z h = clMul n F h z) (S : Mask n)
    (h0 : S ≠ maskEmpty n) (h1 : S ≠ maskFull n) : z S = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, S i = true := by
    by_contra H; push Not at H; apply h0; funext k; simpa [maskEmpty] using H k
  obtain ⟨j, hj⟩ : ∃ j, S j = false := by
    by_contra H; push Not at H; apply h1; funext k; simpa [maskFull] using H k
  have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; exact Bool.noConfusion hj
  have hc : z * bas F (maskXor (maskSingle i) (maskSingle j)) = bas F (maskXor (maskSingle i) (maskSingle j)) * z :=
    hz _ (SP_bas_pair hn i j)
  apply coef_of_comm z _ hc.symm S
  have := sb_swap n (maskXor (maskSingle i) (maskSingle j)) S
  have e1 : mAnd (maskXor (maskSingle i) (maskSingle j)) S = mAnd S (maskXor (maskSingle i) (maskSingle j)) := by
    funext k; simp [mAnd, Bool.and_comm]
  rw [e1, and_xor, par_xor, par_xor, par_single, par_single, par_and_single, par_and_single, hi, hj] at this
  simp only [Bool.xor_self, Bool.false_and, Bool.true_xor, Bool.false_xor, Bool.not_false] at this
  intro h; rw [h, Bool.xor_self] at this; exact Bool.noConfusion this

theorem cent_form {n : Nat} {F : BaseField} (hn : 2 ≤ n) (z : CA n F)
    (hz : ∀ h : Cl n F, IsSpin n F h → clMul n F z h = clMul n F h z) :
    z = z (maskEmpty n) • (1 : CA n F) + z (maskFull n) • om n F := by
  have hne := empty_ne_full (show 1 ≤ n by omega)
  apply ca_ext; intro s
  rw [add_apply', smul_apply', smul_apply', one_apply', om, bas_apply]
  by_cases h0 : s = maskEmpty n
  · subst h0; simp [hne]
  by_cases h1 : s = maskFull n
  · subst h1; simp [Ne.symm hne]
  simp [h0, h1, cent_zero hn z hz s h0 h1]

theorem ev_empty {n : Nat} {F : BaseField} (hn : 1 ≤ n) (c d : F.carrier) :
    (c • (1 : CA n F) + d • om n F) (maskEmpty n) = c := by
  rw [add_apply', smul_apply', smul_apply', one_apply', om, bas_apply]
  simp [empty_ne_full hn]

theorem ev_full {n : Nat} {F : BaseField} (hn : 1 ≤ n) (c d : F.carrier) :
    (c • (1 : CA n F) + d • om n F) (maskFull n) = d := by
  rw [add_apply', smul_apply', smul_apply', one_apply', om, bas_apply]
  simp [Ne.symm (empty_ne_full hn)]

theorem prod_form {n : Nat} {F : BaseField} (a b c d : F.carrier) (q : F.carrier)
    (hq : om n F * om n F = q • (1 : CA n F)) :
    (a • (1 : CA n F) + b • om n F) * (c • 1 + d • om n F) = (a * c + b * d * q) • 1 + (a * d + b * c) • om n F := by
  simp only [add_mul, mul_add, smul_mul', mul_smul', one_mul, mul_one, hq, smul_smul, add_smul]
  abel_nf; module

theorem mul_self_one (F : BaseField) (a : F.carrier) (h : a * a = 1) : a = 1 ∨ a = -1 :=
  mul_self_eq_one_iff.mp h

theorem vec_cond {n : Nat} {F : BaseField} (hn : 3 ≤ n) (he : n % 2 = 0) (a b : F.carrier)
    (w' : Fin n → F.carrier)
    (h : (a • (1 : CA n F) + b • om n F) * e F ⟨0, by omega⟩ * (a • 1 + (-b) • om n F) = vec F w') :
    a * b = 0 := by
  set e0 := e F (⟨0, by omega⟩ : Fin n) with he0
  set m : Mask n := maskXor (maskSingle (⟨0, by omega⟩ : Fin n)) (maskFull n) with hm
  have hq := om_sq (n := n) (F := F)
  have hanti := om_anti_e (F := F) he (⟨0, by omega⟩ : Fin n)
  rw [← he0] at hanti
  have exp : (a • (1 : CA n F) + b • om n F) * e0 * (a • 1 + (-b) • om n F) =
      (a * a) • e0 + (a * -b) • (e0 * om n F) + (b * a) • (om n F * e0) + (b * -b) • (om n F * e0 * om n F) := by
    simp only [add_mul, mul_add, smul_mul', mul_smul', one_mul, mul_one, smul_smul]; abel_nf; module
  rw [exp, hanti, neg_mul, mul_assoc, hq, mul_smul', mul_one] at h
  have hv := congrFun h m
  simp only [add_apply', smul_apply', neg_apply'] at hv
  have hm1 : m ⟨1, by omega⟩ = true := by simp [hm, maskXor, maskSingle, maskFull, Fin.ext_iff]
  have hm2 : m ⟨2, by omega⟩ = true := by simp [hm, maskXor, maskSingle, maskFull, Fin.ext_iff]
  have hz : vec F w' m = 0 := by
    by_contra H
    obtain ⟨j, hj⟩ := vec_supp w' m H
    rw [hj] at hm1 hm2
    simp [maskSingle, Fin.ext_iff] at hm1 hm2; omega
  have he0m : e0 m = 0 := by
    rw [he0]; unfold e; rw [bas_apply, if_neg]; intro H; rw [H] at hm1; simp [maskSingle, Fin.ext_iff] at hm1
  have hom : (e0 * om n F) m = sg F (signBool n (maskSingle ⟨0, by omega⟩) (maskFull n)) := by
    rw [he0]; unfold e om; rw [bas_mul_bas, smul_apply', bas_apply, if_pos hm, mul_one]
  rw [hz, he0m, hom] at hv
  have : (a * b) * (2 * sg F (signBool n (maskSingle ⟨0, by omega⟩) (maskFull n))) = 0 := by
    linear_combination -hv
  rcases mul_eq_zero.mp this with h1 | h1
  · exact h1
  · exfalso; rcases mul_eq_zero.mp h1 with h2 | h2
    · exact two_ne F h2
    · revert h2; cases signBool n (maskSingle ⟨0, by omega⟩) (maskFull n) <;> simp [sg]

theorem center_cases {n : Nat} {F : BaseField} (hn : 3 ≤ n) (z : Cl n F) (hz : InCenter n F z) :
    (n % 2 = 1 → toCA z = 1 ∨ toCA z = -1) ∧
    (n % 2 = 0 → toCA z = 1 ∨ toCA z = -1 ∨ toCA z = om n F ∨ toCA z = -om n F) := by
  obtain ⟨hs, hc⟩ := hz
  have hf := cent_form (by omega) (toCA z) hc
  obtain ⟨i1, i2, i3, i4⟩ := spin_inv z hs
  obtain ⟨a, ha⟩ : ∃ a, toCA z (maskEmpty n) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, toCA z (maskFull n) = b := ⟨_, rfl⟩
  have hb0 : b ≠ 0 → maskParity n (maskFull n) = false := fun h => i3 _ (by rw [hb]; exact h)
  rw [ha, hb] at hf
  have hrv : rv (toCA z) = a • 1 + (b * sg F (revBool n (maskFull n))) • om n F := by
    rw [hf, rv_add, rv_smul, rv_smul, rv_one, rv_om, smul_smul]
  have hzz := i2
  rw [hrv, hf, prod_form _ _ _ _ _ om_sq] at hzz
  have e1 := congrFun hzz (maskEmpty n)
  have e2 := congrFun hzz (maskFull n)
  rw [ev_empty (by omega), one_apply', if_pos rfl] at e1
  rw [ev_full (by omega), one_apply', if_neg (empty_ne_full (by omega)).symm] at e2
  rw [par_full] at e1
  constructor
  · intro ho
    have hb' : b = 0 := by
      by_contra H; have := hb0 H; rw [par_full] at this; simp [ho] at this
    subst hb'
    rw [hf]
    simp only [zero_mul, add_zero, mul_zero] at e1
    rcases mul_self_one F a e1 with h | h
    · left; subst h; simp
    · right; subst h; simp
  · intro he
    have hab : a * b = 0 ∧ a * a + b * b = 1 := by
      have : n % 4 = 0 ∨ n % 4 = 2 := by omega
      have hpar : decide (n % 2 = 1) = false := by simp [he]
      rw [hpar] at e1
      rcases this with h4 | h4
      · have hr : revBool n (maskFull n) = false := by rw [rev_full]; simp; omega
        rw [hr] at e1 e2
        simp only [sg, Bool.false_xor, Bool.false_eq_true, if_false, mul_one] at e1 e2
        constructor
        · apply mul_left_cancel₀ (two_ne F); linear_combination e2
        · exact e1
      · have hr : revBool n (maskFull n) = true := by rw [rev_full]; simp; omega
        rw [hr] at e1 e2 hrv
        simp only [sg, Bool.true_xor, Bool.not_false, if_true] at e1 e2 hrv
        constructor
        · obtain ⟨w', hw'⟩ := i4 (fun k => if k = (⟨0, by omega⟩ : Fin n) then 1 else 0)
          rw [← e_eq_vec, hrv, hf, mul_neg_one] at hw'
          exact vec_cond hn he a b w' hw'
        · linear_combination e1
    obtain ⟨hab1, hab2⟩ := hab
    rw [hf]
    rcases mul_eq_zero.mp hab1 with h | h
    · subst h
      rcases mul_self_one F b (by linear_combination hab2) with h2 | h2
      · right; right; left; subst h2; simp
      · right; right; right; subst h2; simp
    · subst h
      rcases mul_self_one F a (by linear_combination hab2) with h2 | h2
      · left; subst h2; simp
      · right; left; subst h2; simp

theorem cen_one {n : Nat} {F : BaseField} : InCenter n F (clOne n F) :=
  ⟨IsSpin.one, fun h _ => by show (1 : CA n F) * toCA h = toCA h * 1; rw [one_mul, mul_one]⟩

theorem cen_neg_one {n : Nat} {F : BaseField} (hn : 2 ≤ n) : InCenter n F (clNeg n F (clOne n F)) :=
  ⟨SP_neg_one hn, fun h _ => by show (-1 : CA n F) * toCA h = toCA h * -1; rw [neg_one_mul, mul_neg_one]⟩

theorem cen_om {n : Nat} {F : BaseField} (hn : 2 ≤ n) (he : n % 2 = 0) : InCenter n F (clVol n F) :=
  ⟨SP_om hn he, fun h hh => by
    show om n F * toCA h = toCA h * om n F
    exact om_comm_even _ (spin_inv h hh).2.2.1⟩

theorem cen_neg_om {n : Nat} {F : BaseField} (hn : 2 ≤ n) (he : n % 2 = 0) : InCenter n F (clNeg n F (clVol n F)) :=
  ⟨SP_neg hn (SP_om hn he), fun h hh => by
    show -om n F * toCA h = toCA h * -om n F
    rw [neg_mul, mul_neg, om_comm_even _ (spin_inv h hh).2.2.1]⟩

theorem even_PS {n : Nat} {F : BaseField} (x : CA n F) : IsEven n F x ↔ PS false x := by
  constructor
  · intro h s hs; by_contra H
    have : maskParity n s = true := by revert H; cases maskParity n s <;> simp
    exact hs (h s this)
  · intro h s hs; by_contra H
    have := h s H; rw [hs] at this; exact Bool.noConfusion this

theorem Bv_PS {n : Nat} {F : BaseField} (x : CA n F) (h : Bv x) : PS false x := by
  intro s hs; by_contra H
  have : maskWeight n s = 2 := by by_contra H2; exact hs (h s H2)
  rw [par_weight, this] at H; exact H rfl

theorem om_rv {n : Nat} {F : BaseField} (hn : 2 ≤ n) (he : n % 2 = 0) : om n F * rv (om n F) = 1 :=
  (spin_inv (clVol n F) (SP_om hn he)).2.1

theorem conj_center_even {n : Nat} {F : BaseField} (hn : 3 ≤ n) (z : Cl n F) (hz : InCenter n F z)
    (x : CA n F) (hx : PS false x) : toCA z * x * rv (toCA z) = x := by
  have hc := center_cases hn z hz
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hom : om n F * x * rv (om n F) = x := by
      rw [om_comm_even x hx, mul_assoc, om_rv (by omega) he, mul_one]
    rcases hc.2 he with h | h | h | h <;> rw [h]
    · rw [rv_one, one_mul, mul_one]
    · rw [rv_neg, rv_one]; noncomm_ring
    · exact hom
    · rw [rv_neg, neg_mul, mul_neg, neg_mul, neg_neg, hom]
  · rcases hc.1 ho with h | h <;> rw [h]
    · rw [rv_one, one_mul, mul_one]
    · rw [rv_neg, rv_one]; noncomm_ring

theorem conj_calc {R : Type} [Ring R] (A B C : R) (hA : A * A = -1) (hB : B * B = -1)
    (hBA : B * A = -(A * B)) (hCA : C * A = -(A * C)) (hCB : C * B = -(B * C)) :
    A * B * (B * C) * (B * A) = -(B * C) := by
  calc A * B * (B * C) * (B * A) = A * (B * B) * C * (B * A) := by noncomm_ring
    _ = A * C * (A * B) := by rw [hB, hBA]; noncomm_ring
    _ = A * (C * A) * B := by noncomm_ring
    _ = -(A * A) * C * B := by rw [hCA]; noncomm_ring
    _ = C * B := by rw [hA]; noncomm_ring
    _ = -(B * C) := hCB

theorem Bv_bas {n : Nat} {F : BaseField} (t : Mask n) (ht : maskWeight n t = 2) : Bv (bas F t) := by
  intro s hs; rw [bas_apply, if_neg]; intro h; subst h; exact hs ht

theorem ee_ne {n : Nat} {F : BaseField} (i j : Fin n) (h : i ≠ j) :
    (e F i * e F j) (maskXor (maskSingle i) (maskSingle j)) ≠ 0 := by
  unfold e; rw [bas_mul_bas, smul_apply', bas_apply, if_pos rfl, mul_one]
  cases signBool n (maskSingle i) (maskSingle j) <;> simp [sg]

theorem neg_ne_self {n : Nat} {F : BaseField} (x : CA n F) (s : Mask n) (hs : x s ≠ 0) : -x ≠ x := by
  intro h; apply hs; apply eq_zero_of_eq_neg; have := congrFun h s; rw [neg_apply'] at this
  exact this.symm

theorem om_empty {n : Nat} {F : BaseField} (hn : 1 ≤ n) : om n F (maskEmpty n) = 0 := by
  unfold om; rw [bas_apply, if_neg (empty_ne_full hn)]
theorem om_full {n : Nat} {F : BaseField} : om n F (maskFull n) = 1 := by
  unfold om; rw [bas_apply, if_pos rfl]
theorem one_full {n : Nat} {F : BaseField} (hn : 1 ≤ n) : (1 : CA n F) (maskFull n) = 0 := by
  rw [one_apply', if_neg (empty_ne_full hn).symm]
theorem one_empty {n : Nat} {F : BaseField} : (1 : CA n F) (maskEmpty n) = 1 := by
  rw [one_apply', if_pos rfl]

theorem ne_at {n : Nat} {F : BaseField} (x y : CA n F) (s : Mask n) (h : x s ≠ y s) : x ≠ y :=
  fun h2 => h (by rw [h2])

theorem part1 (F : BaseField) (n : Nat) (hn : 3 ≤ n) :
      (n % 2 = 1 →
        (∀ z, InCenter n F z ↔ z = clOne n F ∨ z = clNeg n F (clOne n F)) ∧
        clOne n F ≠ clNeg n F (clOne n F)) ∧
      (n % 2 = 0 →
        (∀ z, InCenter n F z ↔
          z = clOne n F ∨ z = clNeg n F (clOne n F) ∨
          z = clVol n F ∨ z = clNeg n F (clVol n F)) ∧
        clOne n F ≠ clNeg n F (clOne n F) ∧
        clOne n F ≠ clVol n F ∧
        clOne n F ≠ clNeg n F (clVol n F) ∧
        clNeg n F (clOne n F) ≠ clVol n F ∧
        clNeg n F (clOne n F) ≠ clNeg n F (clVol n F) ∧
        clVol n F ≠ clNeg n F (clVol n F) ∧
        (n % 4 = 2 → clMul n F (clVol n F) (clVol n F) = clNeg n F (clOne n F)) ∧
        (n % 4 = 0 → clMul n F (clVol n F) (clVol n F) = clOne n F)) ∧
      (∃ z, InCenter n F z ∧ ∃ x, spinorAct n F z x ≠ x) ∧
      ((∀ z, InCenter n F z → ∀ v, conjAct n F z (clVec n F v) = clVec n F v) ↔ n % 2 = 1) ∧
      (∃ g, IsSpin n F g ∧ ∃ v, conjAct n F g (clVec n F v) ≠ clVec n F v) ∧
      (∀ z, InCenter n F z → ∀ x, IsEven n F x → conjAct n F z x = x) ∧
      (∀ g, IsSpin n F g → ∀ x, IsEven n F x → IsEven n F (conjAct n F g x)) ∧
      (∀ g, IsSpin n F g → ∀ x, IsBivec n F x → IsBivec n F (conjAct n F g x)) ∧
      (∃ g, IsSpin n F g ∧ ∃ x, IsBivec n F x ∧ conjAct n F g x ≠ x) := by
  have h1 : 1 ≤ n := by omega
  have hne := neg_one_ne_one F
  have hz1 : (1 : F.carrier) ≠ 0 := one_ne_zero
  have hz2 : (-1 : F.carrier) ≠ 0 := by simp
  have d1 : (1 : CA n F) ≠ -1 := ne_at _ _ (maskEmpty n) (by rw [neg_apply', one_empty]; exact hne.symm)
  have i0 : Fin n := ⟨0, by omega⟩
  let A : Fin n := ⟨0, by omega⟩
  let B : Fin n := ⟨1, by omega⟩
  let C : Fin n := ⟨2, by omega⟩
  have hAB : A ≠ B := by simp [A, B, Fin.ext_iff]
  have hAC : A ≠ C := by simp [A, C, Fin.ext_iff]
  have hBC : B ≠ C := by simp [B, C, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho
    refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, d1⟩
    · rcases (center_cases hn z hz).1 ho with h | h
      · left; exact h
      · right; exact h
    · rintro (rfl | rfl)
      · exact cen_one
      · exact cen_neg_one (by omega)
  · intro he
    refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, d1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases (center_cases hn z hz).2 he with h | h | h | h
      · left; exact h
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; exact h
    · rintro (rfl | rfl | rfl | rfl)
      · exact cen_one
      · exact cen_neg_one (by omega)
      · exact cen_om (by omega) he
      · exact cen_neg_om (by omega) he
    · exact ne_at (1 : CA n F) (om n F) (maskEmpty n) (by rw [one_empty, om_empty h1]; exact hz1)
    · exact ne_at (1 : CA n F) (-om n F) (maskEmpty n) (by rw [neg_apply', one_empty, om_empty h1, neg_zero]; exact hz1)
    · exact ne_at (-1 : CA n F) (om n F) (maskEmpty n) (by rw [neg_apply', one_empty, om_empty h1]; exact hz2)
    · exact ne_at (-1 : CA n F) (-om n F) (maskEmpty n) (by rw [neg_apply', neg_apply', one_empty, om_empty h1, neg_zero]; exact hz2)
    · exact ne_at (om n F) (-om n F) (maskFull n) (by rw [neg_apply', om_full]; exact hne.symm)
    · intro h4
      show om n F * om n F = -1
      rw [om_sq, rev_full, par_full]
      have e1 : decide (n % 2 = 1) = false := by simp; omega
      have e2 : decide (n % 4 = 2 ∨ n % 4 = 3) = true := by simp; omega
      rw [e1, e2]; simp [sg]
    · intro h4
      show om n F * om n F = 1
      rw [om_sq, rev_full, par_full]
      have e1 : decide (n % 2 = 1) = false := by simp; omega
      have e2 : decide (n % 4 = 2 ∨ n % 4 = 3) = false := by simp; omega
      rw [e1, e2]; simp [sg]
  · refine ⟨clNeg n F (clOne n F), cen_neg_one (by omega), clOne n F, ?_⟩
    show (-1 : CA n F) * 1 ≠ 1
    rw [mul_one]; exact d1.symm
  · constructor
    · intro H
      by_contra ho
      have he : n % 2 = 0 := by omega
      have := H (clVol n F) (cen_om (by omega) he) (fun k => if k = A then 1 else 0)
      change om n F * vec F _ * rv (om n F) = vec F _ at this
      rw [← e_eq_vec, om_anti_e he, neg_mul, mul_assoc, om_rv (by omega) he, mul_one] at this
      exact neg_ne_self (e F A) (maskSingle A) (by unfold e; rw [bas_apply, if_pos rfl]; exact hz1) this
    · intro ho z hz v
      show toCA z * vec F v * rv (toCA z) = vec F v
      rcases (center_cases hn z hz).1 ho with h | h <;> rw [h]
      · rw [rv_one, one_mul, mul_one]
      · rw [rv_neg, rv_one]; noncomm_ring
  · refine ⟨clMul n F (e F A) (e F B), SP_ee A B, fun k => if k = A then 1 else 0, ?_⟩
    show e F A * e F B * vec F _ * rv (e F A * e F B) ≠ vec F _
    rw [← e_eq_vec, rv_mul, rv_e, rv_e]
    have : e F A * e F B * e F A * (e F B * e F A) = (e F A * e F B) * (e F A * e F B) * e F A := by
      noncomm_ring
    rw [this, ee_sq A B hAB, neg_one_mul]
    exact neg_ne_self (e F A) (maskSingle A) (by unfold e; rw [bas_apply, if_pos rfl]; exact hz1)
  · intro z hz x hx; exact conj_center_even hn z hz x ((even_PS x).mp hx)
  · intro g hg x hx
    apply (even_PS _).mpr
    show PS false (toCA g * toCA x * rv (toCA g))
    have i3 := (spin_inv g hg).2.2.1
    have := PS_mul (PS_mul i3 ((even_PS (toCA x)).mp hx)) (PS_rv i3)
    simpa using this
  · intro g hg x hx; exact spin_conj_biv g hg x hx
  · refine ⟨clMul n F (e F A) (e F B), SP_ee A B, clMul n F (e F B) (e F C), ?_, ?_⟩
    · show Bv (e F B * e F C)
      unfold e; rw [bas_mul_bas]; exact Bv_smul _ (Bv_bas _ (weight_pair B C hBC))
    · show e F A * e F B * (e F B * e F C) * rv (e F A * e F B) ≠ e F B * e F C
      rw [rv_mul, rv_e, rv_e, conj_calc _ _ _ (e_sq A) (e_sq B) (e_anti B A hAB.symm)
        (e_anti C A hAC.symm) (e_anti C B hBC.symm)]
      exact neg_ne_self _ _ (ee_ne B C hBC)

theorem om_sq4 {F : BaseField} : om 4 F * om 4 F = 1 := by
  rw [om_sq, rev_full, par_full]; simp [sg]

theorem part5 (F : BaseField) :
      (∀ g, IsSpin 4 F g → ∀ x, IsBivec 4 F x → clMul 4 F (clVol 4 F) x = x →
        IsBivec 4 F (conjAct 4 F g x) ∧ clMul 4 F (clVol 4 F) (conjAct 4 F g x) = conjAct 4 F g x) ∧
      (∀ z, InCenter 4 F z → ∀ x, IsBivec 4 F x → clMul 4 F (clVol 4 F) x = x →
        conjAct 4 F z x = x) ∧
      (∃ g, IsSpin 4 F g ∧ ∃ x, IsBivec 4 F x ∧ clMul 4 F (clVol 4 F) x = x ∧
        conjAct 4 F g x ≠ x) := by
  refine ⟨fun g hg x hx hom => ⟨spin_conj_biv g hg x hx, ?_⟩,
    fun z hz x hx _ => conj_center_even (by norm_num) z hz x (Bv_PS x hx), ?_⟩
  · show om 4 F * (toCA g * toCA x * rv (toCA g)) = toCA g * toCA x * rv (toCA g)
    have hc := om_comm_even (toCA g) (spin_inv g hg).2.2.1
    have hom' : om 4 F * toCA x = toCA x := hom
    rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (toCA g), hom']
  · let A : Fin 4 := 0
    let B : Fin 4 := 1
    let C : Fin 4 := 2
    have hAB : A ≠ B := by decide
    have hAC : A ≠ C := by decide
    have hBC : B ≠ C := by decide
    let t : Mask 4 := maskXor (maskSingle A) (maskSingle B)
    have hy : e F A * e F B = sg F (signBool 4 (maskSingle A) (maskSingle B)) • bas F t := by
      unfold e; rw [bas_mul_bas]
    refine ⟨clMul 4 F (e F B) (e F C), SP_ee B C, e F A * e F B + om 4 F * (e F A * e F B), ?_, ?_, ?_⟩
    · show Bv (e F A * e F B + om 4 F * (e F A * e F B))
      rw [hy, mul_smul']; unfold om; rw [bas_mul_bas]
      exact Bv_add (Bv_smul _ (Bv_bas _ (by decide))) (Bv_smul _ (Bv_smul _ (Bv_bas _ (by decide))))
    · show om 4 F * (e F A * e F B + om 4 F * (e F A * e F B)) = e F A * e F B + om 4 F * (e F A * e F B)
      rw [mul_add, ← mul_assoc (om 4 F) (om 4 F), om_sq4, one_mul, add_comm]
    · show e F B * e F C * (e F A * e F B + om 4 F * (e F A * e F B)) * rv (e F B * e F C) ≠
        e F A * e F B + om 4 F * (e F A * e F B)
      have hps : PS false (e F B * e F C) := by
        rw [e_eq_vec B, e_eq_vec C]; simpa using PS_mul (PS_vec (F := F) (fun k => if k = B then 1 else 0))
          (PS_vec (fun k => if k = C then 1 else 0))
      have hg := om_comm_even (e F B * e F C) hps
      have key : e F B * e F C * (e F A * e F B) * (e F C * e F B) = -(e F A * e F B) := by
        have h1 : e F B * e F C * e F A = e F A * (e F B * e F C) := by
          rw [mul_assoc, e_anti C A hAC.symm, mul_neg, ← mul_assoc, e_anti B A hAB.symm, neg_mul, neg_neg,
            mul_assoc]
        calc e F B * e F C * (e F A * e F B) * (e F C * e F B)
            = e F B * e F C * e F A * e F B * (e F C * e F B) := by noncomm_ring
          _ = e F A * e F B * ((e F C * e F B) * (e F C * e F B)) := by rw [h1]; noncomm_ring
          _ = -(e F A * e F B) := by rw [ee_sq C B hBC.symm]; noncomm_ring
      rw [rv_mul, rv_e, rv_e, mul_add, add_mul, key]
      have : e F B * e F C * (om 4 F * (e F A * e F B)) * (e F C * e F B) =
          om 4 F * (e F B * e F C * (e F A * e F B) * (e F C * e F B)) := by
        rw [← mul_assoc (e F B * e F C), ← hg]; noncomm_ring
      rw [this, key, mul_neg, ← neg_add]
      apply neg_ne_self _ t
      rw [add_apply', hy, smul_apply', bas_apply, if_pos rfl, mul_one]
      unfold om; rw [mul_smul', smul_apply', bas_mul_apply, bas_apply, if_neg (by decide)]
      simp only [mul_zero, add_zero]
      cases signBool 4 (maskSingle A) (maskSingle B) <;> simp [sg]

def ratField : BaseField where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv := fun a h => mul_inv_cancel₀ h
  one_ne_zero := one_ne_zero
  two_ne_zero := by norm_num

end OMA.X119w4

theorem OMA.solution : type_of% @OMA.S_mo_348667.main :=
  ⟨fun F n hn => OMA.X119w4.part1 F n hn, OMA.X119w4.part5, ⟨OMA.X119w4.ratField, rfl⟩⟩
