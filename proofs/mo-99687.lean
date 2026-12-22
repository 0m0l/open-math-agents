import OMAStatements.S_mo_99687
import Mathlib

open OMA.S_mo_99687

namespace OMA.P_mo_99687

variable {A : GDGA}

instance (A : GDGA) : Ring A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : One A.Carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add
    (fun a => (A.add_comm _ _).trans (A.add_neg a))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

def additive (f : A.Carrier → A.Carrier) (h : ∀ a b, f (a+b) = f a + f b) :
    A.Carrier →+ A.Carrier :=
  ⟨⟨f, by have e := h 0 0; rw [zero_add, left_eq_add] at e; exact e⟩, h⟩

def D (A : GDGA) := additive A.d A.d_add
def C (A : GDGA) := additive A.iota A.iota_add
def L (A : GDGA) := (D A).comp (C A) + (C A).comp (D A)

lemma dd (x : A.Carrier) : D A (D A x) = 0 := A.d_d x
lemma cc (x : A.Carrier) : C A (C A x) = 0 := A.iota_iota x
lemma dl (x y : A.Carrier) : D A (x*y) = D A x*y + A.eps x*D A y := A.d_leibniz x y
lemma cl (x y : A.Carrier) : C A (x*y) = C A x*y + A.eps x*C A y := A.iota_leibniz x y
lemma ld (x : A.Carrier) : L A x = D A (C A x) + C A (D A x) := rfl

lemma d1 : D A 1 = 0 := by
  have h := dl (1 : A.Carrier) 1
  rw [show A.eps (1 : A.Carrier) = 1 from A.eps_one, one_mul, mul_one, one_mul,
    left_eq_add] at h
  exact h

lemma c1 : C A 1 = 0 := by
  have h := cl (1 : A.Carrier) 1
  rw [show A.eps (1 : A.Carrier) = 1 from A.eps_one, one_mul, mul_one, one_mul,
    left_eq_add] at h
  exact h

lemma lD (x : A.Carrier) : L A (D A x) = D A (L A x) := by
  simp only [ld, map_add, dd, map_zero, add_zero, zero_add]
lemma lC (x : A.Carrier) : L A (C A x) = C A (L A x) := by
  simp only [ld, map_add, cc, map_zero, zero_add, add_zero]

lemma cd0 (p : Poly A) : (cartanDiff A p).coeff 0 = D A (p.coeff 0) := rfl
lemma cdS (p : Poly A) (k : ℕ) :
    (cartanDiff A p).coeff (k+1) = D A (p.coeff (k+1)) - C A (p.coeff k) := by
  simp only [cartanDiff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rfl

lemma coeffZero (p : Poly A) {k : ℕ} (h : p.deg ≤ k) : p.coeff k = 0 := p.vanish k h

lemma invD {x : A.Carrier} (h : L A x = 0) : L A (D A x) = 0 := by
  rw [lD, h, map_zero]

lemma basicD {x : A.Carrier} (h : C A x = 0 ∧ L A x = 0) :
    C A (D A x) = 0 ∧ L A (D A x) = 0 := by
  refine ⟨?_, invD h.2⟩
  simpa only [ld, h.1, map_zero, zero_add] using h.2

lemma invDiff (p : Poly A) (hp : ∀ k, L A (p.coeff k) = 0) (k : ℕ) :
    L A ((cartanDiff A p).coeff k) = 0 := by
  cases k with
  | zero => rw [cd0, lD, hp, map_zero]
  | succ k => rw [cdS, map_sub, lD, lC, hp, hp, map_zero, map_zero, sub_zero]

lemma sqDiff (p : Poly A) (hp : ∀ k, L A (p.coeff k) = 0) (k : ℕ) :
    (cartanDiff A (cartanDiff A p)).coeff k = 0 := by
  rcases k with _ | (_ | k)
  · rw [cd0, cd0, dd]
  all_goals
    simp only [cd0, cdS, map_sub, dd, cc, sub_zero, zero_sub]
    rw [sub_eq_add_neg, ← neg_add]
    exact neg_eq_zero.mpr (hp _)

lemma pow_eq (x : A.Carrier) (n : ℕ) : powA A x n = x^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change powA A x n * x = x^(n+1)
    rw [ih, pow_succ]

lemma sum_eq (n : ℕ) (f : ℕ → A.Carrier) : sumNat A n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat A n f + f n = _
    rw [ih, Finset.sum_range_succ]

def ev (F : A.Carrier) (n : ℕ) (f : ℕ → A.Carrier) :=
  ∑ j ∈ Finset.range n, f j * F^j

lemma evS (F : A.Carrier) (n : ℕ) (f : ℕ → A.Carrier) :
    ev F (n+1) f = f 0 + ev F n (fun j => f (j+1)) * F := by
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_succ, pow_zero, mul_one, mul_assoc]
  exact add_comm _ _

lemma evPad (F : A.Carrier) (n : ℕ) (f : ℕ → A.Carrier) (hf : f n = 0) :
    ev F (n+1) f = ev F n f := by
  simp only [ev, Finset.sum_range_succ, hf, zero_mul, add_zero]

lemma evSub (F : A.Carrier) (n : ℕ) (f g : ℕ → A.Carrier) :
    ev F n (fun j => f j - g j) = ev F n f - ev F n g := by
  simp only [ev, sub_mul, Finset.sum_sub_distrib]

lemma evMap (B : A.Carrier →+ A.Carrier) (F : A.Carrier)
    (h : ∀ x, B (x*F) = B x*F) (n : ℕ) (f : ℕ → A.Carrier) :
    B (ev F n f) = ev F n (fun j => B (f j)) := by
  have hp (x : A.Carrier) (j : ℕ) : B (x * F^j) = B x * F^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, h, ih, mul_assoc]
  simp only [ev, map_sum, hp]

lemma evLeft (x F : A.Carrier) (n : ℕ) (f : ℕ → A.Carrier) :
    ev F n (fun j => x * f j) = x * ev F n f := by
  simp only [ev, Finset.mul_sum, mul_assoc]

lemma incl0 (x : A.Carrier) : (cartanIncl A x).coeff 0 = x := rfl
lemma inclS (x : A.Carrier) (k : ℕ) : (cartanIncl A x).coeff (k+1) = 0 := by
  simp only [cartanIncl, Nat.succ_ne_zero, if_false]
  rfl

def tail (F : A.Carrier) (p : Poly A) (m : ℕ) :=
  ev F p.deg (fun j => p.coeff (m+j))

lemma tailS (F : A.Carrier) (p : Poly A) (m : ℕ) :
    tail F p m = p.coeff m + tail F p (m+1)*F := by
  unfold tail
  rw [← evPad F p.deg (fun j => p.coeff (m+j)) (coeffZero p (by omega)), evS]
  simp only [Nat.add_zero, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma tailZero (F : A.Carrier) (p : Poly A) {m : ℕ} (hm : p.deg ≤ m) :
    tail F p m = 0 := by
  unfold tail ev
  apply Finset.sum_eq_zero
  intro j _
  change p.coeff (m+j) * F^j = 0
  rw [coeffZero p (by omega), zero_mul]

lemma tailDiffS (F : A.Carrier) (p : Poly A) (m : ℕ)
    (hd : ∀ x, D A (x*F) = D A x*F) (hc : ∀ x, C A (x*F) = C A x*F) :
    tail F (cartanDiff A p) (m+1) = D A (tail F p (m+1)) - C A (tail F p m) := by
  change ev F (p.deg+1) (fun j => (cartanDiff A p).coeff (m+1+j)) = _
  simp only [Nat.add_right_comm m 1, cdS, evSub, tail, evMap _ _ hd, evMap _ _ hc]
  rw [evPad _ _ _ (by rw [coeffZero p (by omega), map_zero]),
    evPad _ _ _ (by rw [coeffZero p (by omega), map_zero])]

lemma homCoeff (t : A.Carrier) (p : Poly A) (m : ℕ) :
    (cartanHomotopy A t p).coeff m = t * tail (D A t) p (m+1) := by
  change (if m < p.deg then
    sumNat A p.deg (fun j => (t * p.coeff (m+1+j)) * powA A (D A t) j)
    else 0) = _
  split
  · simp only [sum_eq, pow_eq, tail, ev, Finset.mul_sum, mul_assoc]
  · rw [tailZero _ _ (by omega), mul_zero]

def H (t x : A.Carrier) := x - t*C A x

lemma retractEq (t : A.Carrier) (p : Poly A)
    (hc : ∀ x, C A (x*D A t) = C A x*D A t) :
    cartanRetract A t p = H t (tail (D A t) p 0) := by
  change sumNat A p.deg (fun j => H t (p.coeff j)*powA A (D A t) j) = _
  simp only [sum_eq, pow_eq]
  change ev (D A t) p.deg (fun j => H t (p.coeff j)) = _
  simp only [H, tail, Nat.zero_add]
  rw [evMap _ _ hc, ← evLeft, ← evSub]

lemma connection (t : A.Carrier) (ht : IsConnection A t) :
    IsBasic A (A.d t) ∧ A.d (A.d t) = A.zero ∧
        (∀ w : A.Carrier, IsInv A w → IsBasic A (horiz A t w)) ∧
        (∀ p : Poly A, IsInvPoly A p → IsBasic A (cartanRetract A t p)) ∧
        (∀ p : Poly A, IsInvPoly A p → A.d (cartanRetract A t p) = cartanRetract A t (cartanDiff A p)) ∧
        (∀ w : A.Carrier, IsBasic A w → cartanRetract A t (cartanIncl A w) = w) ∧
        (∀ p : Poly A, IsInvPoly A p → IsInvPoly A (cartanHomotopy A t p)) ∧
        (∀ p : Poly A, IsInvPoly A p → ∀ m : Nat,
          A.add ((cartanDiff A (cartanHomotopy A t p)).coeff m)
                ((cartanHomotopy A t (cartanDiff A p)).coeff m) =
          gsub A ((cartanIncl A (cartanRetract A t p)).coeff m) (p.coeff m)) := by
  rcases ht with ⟨ht, hi, hl⟩
  change A.eps t = -t at ht
  change C A t = 1 at hi
  change L A t = 0 at hl
  let F := D A t
  have hf : C A F = 0 := by simpa only [ld, hi, d1, zero_add] using hl
  have hdF : D A F = 0 := dd t
  have he : A.eps F = F := by
    have h : A.eps F = -(D A (A.eps t)) := A.eps_d t
    rw [h, ht, map_neg, neg_neg]
  have fc (x : A.Carrier) : F*x = x*F := A.even_comm _ _ he
  have hd (x : A.Carrier) : D A (x*F) = D A x*F := by rw [dl, hdF, mul_zero, add_zero]
  have hc (x : A.Carrier) : C A (x*F) = C A x*F := by rw [cl, hf, mul_zero, add_zero]
  have hL (x : A.Carrier) : L A (x*F) = L A x*F := by simp only [ld, hd, hc, add_mul]
  have dt (x : A.Carrier) : D A (t*x) = F*x-t*D A x := by rw [dl, ht, neg_mul, sub_eq_add_neg]
  have ct (x : A.Carrier) : C A (t*x) = x-t*C A x := by rw [cl, hi, ht, one_mul, neg_mul, sub_eq_add_neg]
  have lt (x : A.Carrier) : L A (t*x) = t*L A x := by
    simp only [ld, ct, dt, map_sub, mul_sub, mul_add]
    rw [fc x, hc x, fc (C A x)]
    abel
  have ch (x : A.Carrier) : C A (H t x) = 0 := by simp only [H, map_sub, ct, cc, mul_zero, sub_zero, sub_self]
  have lh (x : A.Carrier) (hx : L A x = 0) : L A (H t x) = 0 := by
    simp only [H, map_sub, lt, lC, hx, map_zero, mul_zero, sub_zero]
  have tl (p : Poly A) (hp : IsInvPoly A p) (m : ℕ) : L A (tail F p m) = 0 := by
    change ∀ j, L A (p.coeff j) = 0 at hp
    unfold tail
    rw [evMap _ _ hL]
    simp only [hp, ev, zero_mul, Finset.sum_const_zero]
  have td0 (p : Poly A) : tail F (cartanDiff A p) 0 = D A (tail F p 0) - C A (tail F p 0)*F := by
    conv_lhs => rw [tailS F _ 0]
    rw [cd0, tailDiffS F p 0 hd hc, sub_mul]
    conv_rhs => rw [show D A (tail F p 0) = D A (p.coeff 0) + D A (tail F p 1)*F by
      rw [tailS F p 0, map_add, hd]]
    abel
  refine ⟨⟨hf, invD hl⟩, dd t, fun x hx => ⟨ch x, lh x hx⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [retractEq t p hc]
    exact ⟨ch _, lh _ (tl p hp 0)⟩
  · intro p hp
    change D A (cartanRetract A t p) = _
    rw [retractEq t p hc, retractEq t _ hc]
    change D A (H t (tail F p 0)) = H t (tail F (cartanDiff A p) 0)
    rw [td0]
    have h := tl p hp 0
    rw [ld, add_eq_zero_iff_eq_neg] at h
    simp only [H, map_sub, dt, hc, cc, zero_mul, sub_zero, h, mul_neg, fc]
    abel
  · intro x hx
    change C A x = 0 ∧ L A x = 0 at hx
    rw [retractEq t _ hc]
    change H t (ev F 1 (fun j => (cartanIncl A x).coeff (0+j))) = x
    simp only [ev, Finset.sum_range_one, Nat.zero_add, incl0, pow_zero, mul_one, H, hx.1, mul_zero, sub_zero]
  · intro p hp m
    change L A ((cartanHomotopy A t p).coeff m) = 0
    rw [homCoeff, lt, tl p hp, mul_zero]
  · intro p hp m
    change (cartanDiff A (cartanHomotopy A t p)).coeff m +
      (cartanHomotopy A t (cartanDiff A p)).coeff m =
        (cartanIncl A (cartanRetract A t p)).coeff m - p.coeff m
    cases m with
    | zero =>
      rw [cd0, homCoeff, homCoeff, incl0, retractEq t p hc, tailDiffS F p 0 hd hc, dt, mul_sub]
      simp only [H, fc]
      have h := tailS F p 0
      rw [show tail F p 1 * F = tail F p 0 - p.coeff 0 by rw [h]; abel]
      abel
    | succ m =>
      rw [cdS, homCoeff, homCoeff, homCoeff, inclS, tailDiffS F p (m+1) hd hc, dt, ct, mul_sub, fc]
      have h := tailS F p (m+1)
      rw [show tail F p (m+1+1)*F = tail F p (m+1) - p.coeff (m+1) by rw [h]; abel]
      abel

end OMA.P_mo_99687

open OMA.P_mo_99687

theorem OMA.solution : type_of% @OMA.S_mo_99687.main := by
  constructor
  · intro A
    exact ⟨fun _ => invD, fun _ => basicD, invDiff, sqDiff⟩
  constructor
  · intro A x hx
    change C A x = 0 ∧ L A x = 0 at hx
    constructor
    · intro k
      change L A ((cartanIncl A x).coeff k) = 0
      cases k with
      | zero => exact hx.2
      | succ k => rw [inclS, map_zero]
    · intro k
      rcases k with _ | (_ | k)
      · rfl
      · rw [cdS, inclS, incl0, inclS, map_zero, hx.1, sub_zero]
      · rw [cdS, inclS, inclS, inclS, map_zero, map_zero, sub_zero]
  constructor
  · intro A t
    exact connection t
  constructor
  · intro A hc hd
    change ∀ a, C A a = 0 at hc
    change ∀ a, D A a ≠ 1 at hd
    have hn : (0 : A.Carrier) ≠ 1 := by simpa only [map_zero] using hd 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨t, _, h, _⟩
      exact hn ((hc t).symm.trans h)
    · intro k
      change L A (if k = 1 then 1 else 0) = 0
      split <;> simp only [ld, d1, c1, map_zero, add_zero]
    · intro k
      change (cartanDiff A (uPoly A)).coeff k = 0
      cases k with
      | zero => rw [cd0]; exact map_zero _
      | succ k =>
        rw [cdS, hc, sub_zero]
        change D A (if k+1 = 1 then 1 else 0) = 0
        split <;> simp only [d1, map_zero]
    · intro x q _ _ h
      have h1 := h 1
      change (1 : A.Carrier) = (cartanIncl A x).coeff (0+1) +
        (cartanDiff A q).coeff (0+1) at h1
      rw [inclS, cdS, hc, sub_zero, zero_add] at h1
      exact hd _ h1.symm
  · let B : GDGA :=
      { Carrier := ℤ
        zero := 0
        one := 1
        add := (· + ·)
        neg := Neg.neg
        mul := (· * ·)
        eps := id
        d := fun _ => 0
        iota := fun _ => 0
        add_assoc := add_assoc
        zero_add := zero_add
        add_neg := add_neg_cancel
        add_comm := add_comm
        mul_assoc := mul_assoc
        one_mul := one_mul
        mul_one := mul_one
        left_distrib := mul_add
        right_distrib := add_mul
        eps_add := fun _ _ => rfl
        eps_one := rfl
        eps_mul := fun _ _ => rfl
        eps_eps := fun _ => rfl
        even_comm := fun a b _ => mul_comm a b
        d_add := by intros; simp
        d_d := fun _ => rfl
        d_leibniz := by intros; simp
        eps_d := by intros; simp
        iota_add := by intros; simp
        iota_iota := fun _ => rfl
        iota_leibniz := by intros; simp
        eps_iota := by intros; simp }
    exact ⟨B, fun _ => rfl, fun _ => zero_ne_one⟩
