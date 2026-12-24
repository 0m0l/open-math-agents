import OMAStatements.S_mo_86545
import Mathlib

open OMA.S_mo_86545
namespace GT
variable {K : Type*} [Field K] {q X Y Z : K}

set_option maxHeartbeats 4000000 in
lemma qi (hq : q ≠ 0) (w : K) (j k : ℤ) (hw : w ≠ 0) :
    qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
    qInt q (j+k) * qBr q (q ^ (j-k) * w) := by
  unfold qInt qBr
  rw [zpow_add₀ hq, zpow_sub₀ hq, zpow_neg]
  have hj := zpow_ne_zero j hq
  have hk := zpow_ne_zero k hq
  by_cases h : q - q⁻¹ = 0
  · simp [h]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma two (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    qInt q 2 = q + q⁻¹ := by
  unfold qInt qBr
  rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl, zpow_natCast]
  apply (div_eq_iff hd).2
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma recBr (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (u : K) (hu : u ≠ 0) :
    qBr q u - qInt q 2 * qBr q (q*u) + qBr q (q*(q*u)) = 0 := by
  rw [two hq hd]
  unfold qBr
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma cross (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    qBr q u * qBr q v - qInt q 2 * qBr q (q*u) * qBr q v +
    qBr q (q*u) * qBr q (q*v) = qBr q (q*(u/v)) := by
  rw [two hq hd]
  unfold qBr
  generalize he : q - q⁻¹ = d at *
  field_simp
  rw [← he]
  field_simp
  ring

lemma flipBr (q u : K) : qBr q u⁻¹ = -qBr q u := by
  simp [qBr, ← neg_div, neg_sub]

def D (q X Y : K) (t : ℤ) := qBr q (q^t * (X/Y))

lemma rev (_hq : q ≠ 0) (X Y : K) (x y : ℤ) :
    qBr q (q^(y-x) * (Y/X)) = -D q X Y (x-y) := by
  unfold D
  rw [← flipBr, mul_inv, inv_div, ← zpow_neg, neg_sub]

def U (q X Z : K) (x z : ℤ) := q ^ (x-z) * (X/Z)

lemma us (hq : q ≠ 0) (X Z : K) (x z : ℤ) :
    U q X Z (x+1) z = q * U q X Z x z := by
  unfold U
  rw [show x+1-z = 1+(x-z) by omega, zpow_add₀ hq, zpow_one, mul_assoc]

lemma ratio (hq : q ≠ 0) (hz : Z ≠ 0) (X Y : K) (x y z : ℤ) :
    qBr q (q * (U q X Z x z / U q Y Z y z)) = D q X Y (x-y+1) := by
  unfold U D
  rw [mul_div_mul_comm, ← zpow_sub₀ hq, div_div_div_cancel_right₀ hz,
    show x-z-(y-z) = x-y by omega, add_comm (x-y), zpow_add₀ hq, zpow_one, mul_assoc]

variable (F G : ℤ → K)

lemma ax (hq : q ≠ 0) (X Y Z : K) (x y z : ℤ) :
    gtA1 q X Y Z F x y z = qBr q (q * U q X Z x z) * F x / D q X Y (x-y) := by
  unfold gtA1 U D
  rw [add_comm (x-z), zpow_add₀ hq, zpow_one, mul_assoc q]

lemma ay (hq : q ≠ 0) (X Y Z : K) (x y z : ℤ) :
    gtA2 q X Y Z G x y z = qBr q (q * U q Y Z y z) * G y / (-D q X Y (x-y)) := by
  unfold gtA2 U
  rw [rev hq, add_comm (y-z), zpow_add₀ hq, zpow_one, mul_assoc q]

lemma uz (hq : q ≠ 0) (X Z : K) (x z : ℤ) :
    q * U q X Z x (z+1) = U q X Z x z := by
  unfold U
  conv => rhs; rw [show x-z = 1+(x-(z+1)) by omega, zpow_add₀ hq, zpow_one, mul_assoc]

variable (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
  (hn : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
  (hD : ∀ t : ℤ, qBr q (q ^ t * (X/Y)) ≠ 0)

include hq hd hx hy hz hD in
set_option maxHeartbeats 8000000 in
lemma serre (v : GTVec K) (p : GTPat) :
    E1Op (E1Op (E2Op q X Y Z F G v)) p -
      qInt q 2 * E1Op (E2Op q X Y Z F G (E1Op v)) p +
      E2Op q X Y Z F G (E1Op (E1Op v)) p = 0 ∧
    E2Op q X Y Z F G (E2Op q X Y Z F G (E1Op v)) p -
      qInt q 2 * E2Op q X Y Z F G (E1Op (E2Op q X Y Z F G v)) p +
      E1Op (E2Op q X Y Z F G (E2Op q X Y Z F G v)) p = 0 := by
  have ux (i j : ℤ) : U q X Z i j ≠ 0 := by unfold U; exact mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hx hz)
  have uy (i j : ℤ) : U q Y Z i j ≠ 0 := by unfold U; exact mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hy hz)
  change ∀ t, D q X Y t ≠ 0 at hD
  rcases p with ⟨i,j,l⟩
  constructor
  · obtain ⟨z, rfl⟩ : ∃ z, l = z+1+1 := ⟨l-2, by omega⟩
    simp only [E1Op,E2Op,add_sub_cancel_right,ax F hq,ay G hq,uz hq]
    have a := recBr hq hd _ (ux (i-1) (z+1))
    have b := recBr hq hd _ (uy (j-1) (z+1))
    simp only [uz hq] at a b
    linear_combination
      F (i-1) / D q X Y (i-1-j) * v (i-1,j,z) * a +
      G (j-1) / (-D q X Y (i-(j-1))) * v (i,j-1,z) * b
  · obtain ⟨z, rfl⟩ : ∃ z, l = z+1 := ⟨l-1, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x, i = x+1+1 := ⟨i-2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, j = y+1+1 := ⟨j-2, by omega⟩
    have c := cross hq hd _ _ (ux (x+1) z) (uy (y+1) z)
    have e := cross hq hd _ _ (uy (y+1) z) (ux (x+1) z)
    rw [ratio hq hz, show x+1-(y+1)+1 = x+1+1-(y+1) by omega] at c
    rw [ratio hq hz, show y+1-(x+1)+1 = y+1+1-(x+1) by omega, D, rev hq] at e
    simp only [E1Op,E2Op,add_sub_cancel_right,ax F hq,ay G hq,uz hq]
    simp only [us hq] at c e ⊢
    have a := recBr hq hd _ (ux x z)
    have b := recBr hq hd _ (uy y z)
    linear_combination (norm := (ring_nf; field_simp [hD]; ring))
      qBr q (q * U q X Z x z) * F x * F (x+1) * v (x,y+1+1,z) /
        (D q X Y (x-(y+1+1)) * D q X Y (x+1-(y+1+1))) * a +
      qBr q (q * U q Y Z y z) * G y * G (y+1) * v (x+1+1,y,z) /
        (D q X Y (x+1+1-y) * D q X Y (x+1+1-(y+1))) * b -
      F (x+1) * G (y+1) * v (x+1,y+1,z) / D q X Y (x+1-(y+1)) /
        D q X Y (x+1+1-(y+1)) * c -
      F (x+1) * G (y+1) * v (x+1,y+1,z) / D q X Y (x+1-(y+1)) /
        D q X Y (x+1-(y+1+1)) * e

def P (q X Y : K) (d : ℤ) (j k : ℕ) :=
  prodNat (fun t => D q X Y (d - ↑k + ↑t)) (j+k+1)

def T (q X Z : K) (F : ℤ → K) (x z : ℤ) (j : ℕ) :=
  prodNat (fun r => qBr q (q ^ (x-z+↑r+1) * (X/Z)) * F (x+↑r)) j

def R (q X Y Z : K) (F G : ℤ → K) (x y z : ℤ) (j k : ℕ) :=
  (-1 : K)^k / (qFact q j * qFact q k) / P q X Y (x-y) j k *
    T q X Z F x z j * T q Y Z G y z k

lemma coeff (q X Y Z : K) (x y z : ℤ) (j k : ℕ) :
    gtE2DivCoeff q X Y Z F G x y z j k =
    D q X Y (x-y+↑j-↑k) * R q X Y Z F G x y z j k := by
  unfold gtE2DivCoeff R P T D
  simp only [Int.ofNat_eq_natCast]
  ring

lemma front (f : ℕ → K) (n : ℕ) :
    prodNat f (n+1) = f 0 * prodNat (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih => rw [prodNat, ih, prodNat, mul_assoc]

lemma px (q X Y : K) (d : ℤ) (j k : ℕ) :
    P q X Y d (j+1) k = P q X Y d j k * D q X Y (d+↑(j+1 : ℕ)) := by
  unfold P
  rw [show j+1+k = j+k+1 by omega, prodNat, show d-↑k+↑(j+k+1 : ℕ) = d+↑(j+1 : ℕ) by omega]

lemma py (q X Y : K) (d : ℤ) (j k : ℕ) :
    P q X Y d j (k+1) = D q X Y (d-↑(k+1 : ℕ)) * P q X Y d j k := by
  unfold P
  rw [show j+(k+1) = j+k+1 by omega, front]
  simp only [Nat.cast_zero, add_zero]
  congr 2
  funext i
  congr 1
  omega

lemma ts (q X Z : K) (x z : ℤ) (j : ℕ) :
    T q X Z F x z (j+1) = T q X Z F x z j *
      (qBr q (q^(x-z+↑j+1)*(X/Z)) * F (x+↑j)) := rfl

include hn hD in
set_option maxHeartbeats 1500000 in
lemma rx (Z : K) (x y z : ℤ) (j k : ℕ) :
    gtA1 q X Y Z F (x+j) (y+k) z * gtE2DivCoeff q X Y Z F G x y z j k =
    qInt q ↑(j+1 : ℕ) * D q X Y (x-y+↑(j+1 : ℕ)) * R q X Y Z F G x y z (j+1) k := by
  rw [coeff, gtA1, show x+↑j-z+1 = x-z+↑j+1 by omega,
    show x+↑j-(y+↑k) = x-y+↑j-↑k by omega]
  unfold R
  rw [px, qFact, ts]
  change ∀ t, D q X Y t ≠ 0 at hD
  rw [show qBr q (q^(x-y+↑j-↑k)*(X/Y)) = D q X Y (x-y+↑j-↑k) by rfl]
  have hi := hn (j+1) (by omega)
  simp only [Int.ofNat_eq_natCast] at hi ⊢
  field_simp [hD]

include hq hn hD in
set_option maxHeartbeats 1500000 in
lemma ry (Z : K) (x y z : ℤ) (j k : ℕ) :
    gtA2 q X Y Z G (x+j) (y+k) z * gtE2DivCoeff q X Y Z F G x y z j k =
    qInt q ↑(k+1 : ℕ) * D q X Y (x-y-↑(k+1 : ℕ)) * R q X Y Z F G x y z j (k+1) := by
  rw [coeff, gtA2, rev hq, show y+↑k-z+1 = y-z+↑k+1 by omega,
    show x+↑j-(y+↑k) = x-y+↑j-↑k by omega]
  unfold R
  rw [py, qFact, ts, pow_succ]
  change ∀ t, D q X Y t ≠ 0 at hD
  have hi := hn (k+1) (by omega)
  simp only [Int.ofNat_eq_natCast] at hi ⊢
  field_simp [hD]

lemma support (q X Y Z : K) (x y z : ℤ) (n : ℕ) (i l m : ℤ)
    (h : E2Div q X Y Z F G n (gtBasis (x,y,z)) (i,l,m) ≠ 0) :
    x ≤ i ∧ y ≤ l ∧ i+l = x+y+n ∧ m = z := by
  unfold E2Div at h
  replace h := right_ne_zero_of_mul h
  induction n generalizing i l with
  | zero =>
    simp [opPow,gtBasis] at h
    omega
  | succ n ih =>
    rw [opPow, E2Op] at h
    by_cases a : opPow (E2Op q X Y Z F G) n (gtBasis (x,y,z)) (i-1,l,m) = 0
    · simp only [a,mul_zero,zero_add] at h
      have := ih i (l-1) (right_ne_zero_of_mul h)
      omega
    · have := ih (i-1) l a
      omega

include hn in
lemma step (X Y Z : K) (n : ℕ) (v : GTVec K) (p : GTPat) :
    qInt q ↑(n+1 : ℕ) * E2Div q X Y Z F G (n+1) v p =
    E2Op q X Y Z F G (E2Div q X Y Z F G n v) p := by
  have hi := hn (n+1) (by omega)
  simp only [E2Div,opPow,qFact,E2Op,Int.ofNat_eq_natCast] at hi ⊢
  field_simp

include hq hx hy hn hD in
set_option maxHeartbeats 3000000 in
lemma entry (Z : K) (x y z : ℤ) (b j k : ℕ) (hb : j+k=b) :
    E2Div q X Y Z F G b (gtBasis (x,y,z)) (x+↑j,y+↑k,z) =
    gtE2DivCoeff q X Y Z F G x y z j k := by
  induction b generalizing j k with
  | zero =>
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp [E2Div,opPow,qFact,gtBasis,gtE2DivCoeff,prodNat,hD]
  | succ n ih =>
    apply mul_left_cancel₀ (hn (n+1) (by omega))
    rw [Int.ofNat_eq_natCast, step F G hn, E2Op, coeff]
    have a :
        gtA1 q X Y Z F (x+↑j-1) (y+↑k) z *
          E2Div q X Y Z F G n (gtBasis (x,y,z)) (x+↑j-1,y+↑k,z) =
        qInt q ↑j * D q X Y (x-y+↑j) * R q X Y Z F G x y z j k := by
      cases j with
      | zero =>
        have e : E2Div q X Y Z F G n (gtBasis (x,y,z)) (x+↑(0:ℕ)-1,y+↑k,z) = 0 := by
          by_contra h
          have := support F G q X Y Z x y z n _ _ _ h
          omega
        rw [e]
        simp [qInt,qBr]
      | succ j =>
        rw [show x+↑(j+1 : ℕ)-1 = x+↑j by omega, ih j k (by omega)]
        exact rx F G hn hD Z x y z j k
    have b :
        gtA2 q X Y Z G (x+↑j) (y+↑k-1) z *
          E2Div q X Y Z F G n (gtBasis (x,y,z)) (x+↑j,y+↑k-1,z) =
        qInt q ↑k * D q X Y (x-y-↑k) * R q X Y Z F G x y z j k := by
      cases k with
      | zero =>
        have e : E2Div q X Y Z F G n (gtBasis (x,y,z)) (x+↑j,y+↑(0:ℕ)-1,z) = 0 := by
          by_contra h
          have := support F G q X Y Z x y z n _ _ _ h
          omega
        rw [e]
        simp [qInt,qBr]
      | succ k =>
        rw [show y+↑(k+1 : ℕ)-1 = y+↑k by omega, ih j k (by omega)]
        exact ry F G hq hn hD Z x y z j k
    rw [a,b,← add_mul,← mul_assoc]
    congr 1
    have h := qi hq (q^(x-y)*(X/Y)) j k (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hx hy))
    simp only [← mul_assoc, ← zpow_add₀ hq] at h
    rw [show (j:ℤ)+(x-y) = x-y+j by omega, show -(k:ℤ)+(x-y) = x-y-k by omega,
      show (j:ℤ)-k+(x-y) = x-y+j-k by omega, show (j:ℤ)+k = ↑(n+1 : ℕ) by omega] at h
    exact h

lemma shift (q : K) (n : ℕ) (v : GTVec K) (i j l : ℤ) :
    E1Div q n v (i,j,l) = (qFact q n)⁻¹ * v (i,j,l-n) := by
  unfold E1Div
  congr 1
  induction n generalizing l with
  | zero => simp [opPow]
  | succ n ih =>
    rw [opPow,E1Op,ih,show l-1-↑n = l-↑(n+1 : ℕ) by omega]

lemma scale (q X Y Z : K) (n : ℕ) (v : GTVec K) (r : K) (p : GTPat) :
    E2Div q X Y Z F G n (fun t => r * v t) p = r * E2Div q X Y Z F G n v p := by
  unfold E2Div
  rw [mul_left_comm r]
  congr 1
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [opPow,E2Op,ih]; ring

lemma distribute (q X Y Z : K) (n : ℕ) (v : ℕ → GTVec K) (s : Finset ℕ) (p : GTPat) :
    E2Div q X Y Z F G n (fun t => ∑ i ∈ s, v i t) p =
    ∑ i ∈ s, E2Div q X Y Z F G n (v i) p := by
  simp only [E2Div, ← Finset.mul_sum]
  congr 1
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [opPow,E2Op,ih,Finset.mul_sum,Finset.sum_add_distrib]

lemma delta (q : K) (x y z : ℤ) (n : ℕ) :
    E1Div q n (gtBasis (x,y,z)) =
    fun p => (qFact q n)⁻¹ * gtBasis (x,y,z+n) p := by
  funext ⟨i,j,l⟩
  rw [shift]
  simp [gtBasis,sub_eq_iff_eq_add]

lemma sums (f : ℕ → K) (n : ℕ) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

include hq hx hy hn hD in
set_option maxHeartbeats 1500000 in
lemma expandVec (Z : K) (x y z : ℤ) (b c : ℕ) :
    E1Div q b (E2Div q X Y Z F G c (gtBasis (x,y,z))) =
    fun p => (qFact q b)⁻¹ * ∑ i ∈ Finset.range (c+1),
      gtE2DivCoeff q X Y Z F G x y z i (c-i) *
      gtBasis (x+↑i,y+↑(c-i : ℕ),z+↑b) p := by
  funext ⟨i,l,m⟩
  rw [shift]
  congr 1
  by_cases h : x ≤ i ∧ y ≤ l ∧ i+l = x+y+c ∧ m-↑b = z
  · let r := (i-x).toNat
    have hr : r ∈ Finset.range (c+1) := by simp only [Finset.mem_range,r]; omega
    rw [Finset.sum_eq_single_of_mem r hr]
    · have a : x+↑r = i := by unfold r; omega
      have d : y+↑(c-r : ℕ) = l := by unfold r; omega
      have e := entry F G hq hx hy hn hD Z x y z c r (c-r) (by unfold r; omega)
      rw [a,d] at e
      rw [h.2.2.2, e, a, d, show z+↑b = m by omega]
      simp [gtBasis]
    · intro j _ hj
      have : i ≠ x+↑j := by unfold r at hj; omega
      simp [gtBasis,this]
  · rw [show E2Div q X Y Z F G c (gtBasis (x,y,z)) (i,l,m-↑b) = 0 from
          Classical.byContradiction fun hh => h (support F G q X Y Z x y z c _ _ _ hh)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have : (i,l,m) ≠ (x+↑j,y+↑(c-j : ℕ),z+↑b) := by
      simp only [ne_eq,Prod.mk.injEq]
      omega
    simp [gtBasis,this]

end GT
open GT

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_86545.main := by
  intro K _ q X Y Z F G hq hd hx hy hz hn hD
  have bar (w : K) : qBr q⁻¹ w⁻¹ = qBr q w := by
    unfold qBr
    rw [inv_inv,inv_inv,← neg_sub w,← neg_sub q,neg_div_neg_eq]
  have bi (i : ℤ) : qInt q⁻¹ i = qInt q i := by
    unfold qInt
    rw [inv_zpow,bar]
  have bf (i : ℕ) : qFact q⁻¹ i = qFact q i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [qFact,ih,bi,qFact]
  have s := serre F G hq hd hx hy hz hD
  have t := entry F G hq hx hy hn hD
  refine ⟨⟨bar,bi,bf,?_,qi hq⟩,s,t Z,⟨?_,?_⟩,?_⟩
  · intro n k
    simp only [qBinom,bf]
  · intro x y z a b c j k h
    simp only [Int.ofNat_eq_natCast,lusztigB1]
    rw [shift,delta,scale,show z+↑(a+c : ℕ)-↑a = z+↑c by omega,t _ _ _ _ _ _ _ h]
    ring
  · intro x y z a b c J L h
    simp only [Int.ofNat_eq_natCast,lusztigB2]
    rw [expandVec F G hq hx hy hn hD,scale,sums]
    let v : ℕ → GTVec K := fun i p =>
      gtE2DivCoeff q X Y Z F G x y z i (c-i) * gtBasis (x+↑i,y+↑(c-i : ℕ),z+↑b) p
    rw [distribute F G q X Y Z a v]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only [v]
    rw [scale]
    split
    · next e =>
        have u := t Z (x+↑i) (y+↑(c-i : ℕ)) (z+↑b) a (J-i) (L-(c-i)) (by omega)
        rw [show x+↑i+↑(J-i : ℕ) = x+↑J by omega,
            show y+↑(c-i : ℕ)+↑(L-(c-i) : ℕ) = y+↑L by omega] at u
        rw [u]
    · next e =>
        apply mul_eq_zero_of_right
        by_contra hh
        have := support F G q X Y Z _ _ _ _ _ _ _ hh
        omega
  · intro v p
    have one : qFact q 1 = 1 := by
      simp [qFact,qInt,qBr,hd]
    have a := (s (E2Op q X Y Z F G v) p).1
    have b := (s v (p.1,p.2.1,p.2.2-1)).2
    have u : E1Op (E2Op q X Y Z F G (E2Op q X Y Z F G (E1Op v))) p =
        E2Op q X Y Z F G (E1Op (E1Op (E2Op q X Y Z F G v))) p := by
      unfold E1Op at a b ⊢
      linear_combination b - a
    unfold lusztigB1 lusztigB2 E1Div E2Div
    simp only [opPow,one,inv_one,one_mul]
    rw [show E1Op (fun p => (qFact q 2)⁻¹ * E2Op q X Y Z F G
      (E2Op q X Y Z F G (E1Op v)) p) p =
      (qFact q 2)⁻¹ * E1Op (E2Op q X Y Z F G (E2Op q X Y Z F G (E1Op v))) p by rfl,u]
    unfold E2Op
    ring
