import OMAReductions.R_mo_491762_R2_H3_R1
import Mathlib
namespace SunBand

-- Entries are moments with exponents 00, 10, 20, 11, 21 and 22.
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

-- Recover the new moments in descending order of total degree.
def next (n m : ℕ) (r : Row) : Row :=
  let u := n*n
  let v := 2*n
  let f := 2 * (u*r.c + r.f - v*r.e)
  let e := (m*(u*r.b + r.e - v*r.d) + f) / m
  let c := (m*(u*r.a + r.c - v*r.b) + e) / m
  let d := 2*e / m
  let b := (c+d) / m
  let a := 2*b / m
  ⟨a,b,c,d,e,f⟩

def rows (n : ℕ) : ℕ → Row × List ℕ
  | 0 => (⟨1,0,0,0,0,0⟩,[1])
  | k+1 => let s := rows n k
           let r := next n (k+1) s.1
           (r, r.a :: s.2)

def dot : List ℕ → List ℕ → ℕ
  | a::as', b::bs => a*b + dot as' bs
  | _, _ => 0

-- Store rows in descending order. Dropping i entries then pairing
-- with an ascending row computes the convolution at hi - i.
def band (t lo hi : ℕ) : Bool :=
  let x := (rows (t-1) hi).2
  let y := (rows t hi).2
  let yr := y.reverse
  let zr := (rows (t+1) hi).2.reverse
  (List.range (hi-lo+1)).all fun i =>
    decide (dot (y.drop i) yr ≤ dot (x.drop i) zr)
open Finset

def w (n m i j : ℕ) := n.choose i ^ 2 * n.choose j ^ 2 * m.choose i

def D (n m a b : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal m, w n m p.1 p.2 * p.1 ^ a * p.2 ^ b

theorem swap (n m a b : ℕ) : D n m a b = D n m b a := by
  unfold D
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = m := by simpa using hp
  unfold w
  simp only [Prod.fst_swap, Prod.snd_swap, Nat.choose_symm_of_eq_add h.symm]
  ring

theorem shift (n m a b : ℕ) :
    m * D n m a b = D n m (a+1) b + D n m a (b+1) := by
  unfold D
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = m := by simpa using hp
  rw [← h, pow_succ, pow_succ _ b]
  ring

theorem jump (n m i j : ℕ) :
    w n (m+1) (i+1) j * (i+1)^3 = (m+1) * (w n m i j * (n-i)^2) := by
  unfold w
  calc
    _ = (n.choose (i+1) * (i+1))^2 * n.choose j ^ 2 *
        ((m+1).choose (i+1) * (i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring

-- Shifting the first index absorbs three powers, two from the squared
-- binomial and one from the antidiagonal binomial.
theorem third (n m b : ℕ) :
    D n (m+1) 3 b = (m+1) * (n*n*D n m 0 b + D n m 2 b - 2*n*D n m 1 b) := by
  have h : (∑ p ∈ antidiagonal m, w n m p.1 p.2 * (n-p.1)^2 * p.2^b) +
      2*n*D n m 1 b = n*n*D n m 0 b + D n m 2 b := by
    unfold D
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases hi : p.1 ≤ n
    · generalize w n m p.1 p.2 = z
      rw [← Nat.sub_add_cancel hi, Nat.add_sub_cancel]
      ring
    · simp [w, Nat.choose_eq_zero_of_lt (by omega : n < p.1)]
  rw [← h, Nat.add_sub_cancel]
  unfold D
  rw [Finset.Nat.sum_antidiagonal_succ, mul_sum]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, zero_add]
  apply sum_congr rfl
  intro p hp
  rw [jump, mul_assoc]

def state (n m : ℕ) : Row :=
  ⟨D n m 0 0, D n m 1 0, D n m 2 0, D n m 1 1, D n m 2 1, D n m 2 2⟩

theorem step (n k : ℕ) : next n (k+1) (state n k) = state n (k+1) := by
  have hp : 0 < k+1 := Nat.succ_pos _
  have hf : 2 * (n*n*D n k 2 0 + D n k 2 2 - 2*n*D n k 2 1) = D n (k+1) 2 2 := by
    apply Nat.mul_left_cancel hp
    rw [shift n (k+1) 2 2, swap n (k+1) 2 3, third, swap n k 0 2, swap n k 1 2]
    ring
  have he : ((k+1)*(n*n*D n k 1 0 + D n k 2 1 - 2*n*D n k 1 1) +
      D n (k+1) 2 2) / (k+1) = D n (k+1) 2 1 := by
    apply Nat.div_eq_of_eq_mul_left hp
    rw [mul_comm _ (k+1), shift, third, swap n k 0 1]
  have hc : ((k+1)*(n*n*D n k 0 0 + D n k 2 0 - 2*n*D n k 1 0) +
      D n (k+1) 2 1) / (k+1) = D n (k+1) 2 0 := by
    apply Nat.div_eq_of_eq_mul_left hp
    rw [mul_comm _ (k+1), shift, third]
  have hd : 2*D n (k+1) 2 1 / (k+1) = D n (k+1) 1 1 := by
    apply Nat.div_eq_of_eq_mul_left hp
    rw [mul_comm _ (k+1), shift, swap n (k+1) 1 2, two_mul]
  have hb : (D n (k+1) 2 0 + D n (k+1) 1 1) / (k+1) = D n (k+1) 1 0 := by
    apply Nat.div_eq_of_eq_mul_left hp
    rw [mul_comm _ (k+1), shift]
  have ha : 2*D n (k+1) 1 0 / (k+1) = D n (k+1) 0 0 := by
    apply Nat.div_eq_of_eq_mul_left hp
    rw [mul_comm _ (k+1), shift, swap n (k+1) 0 1, two_mul]
  simp only [next, state, hf, he, hc, hd, hb, ha]

theorem rows_state (n k : ℕ) : (rows n k).1 = state n k := by
  induction k with
  | zero => simp [rows, state, D, w]
  | succ k ih => simp only [rows, ih, step]

theorem rows_cons (n k : ℕ) :
    (rows n (k+1)).2 = D n (k+1) 0 0 :: (rows n k).2 := by
  simp only [rows, rows_state, step]
  rfl

theorem rows_len (n k : ℕ) : (rows n k).2.length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rows_cons, List.length_cons, ih]

theorem rows_get (n k i : ℕ) (h : i < (rows n k).2.length) :
    (rows n k).2[i] = D n (k-i) 0 0 := by
  induction k generalizing i with
  | zero =>
    rw [rows_len] at h
    obtain rfl : i = 0 := by omega
    simp [rows, D, w]
  | succ k ih =>
    simp only [rows_cons] at h ⊢
    cases i with
    | zero => simp
    | succ i => rw [List.getElem_cons_succ, ih, Nat.succ_sub_succ_eq_sub]

theorem rows_drop (n k i : ℕ) (h : i ≤ k) :
    (rows n k).2.drop i = (rows n (k-i)).2 := by
  induction k generalizing i with
  | zero => simp [show i = 0 by omega]
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i => rw [rows_cons, List.drop_succ_cons, ih i (by omega), Nat.succ_sub_succ_eq_sub]

theorem dot_eq (n m : ℕ) (ys : List ℕ) (g : ℕ → ℕ)
    (hl : m < ys.length) (hg : ∀ i (hi : i < ys.length), ys[i] = g i) :
    dot (rows n m).2 ys =
      ∑ p ∈ antidiagonal m, D n p.1 0 0 * g p.2 := by
  induction m generalizing ys g with
  | zero =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hy : y = g 0 := hg 0 (by simp)
      simp [rows, dot, D, w, hy]
  | succ m ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hy : y = g 0 := hg 0 (by simp)
      have ht : ∀ i (hi : i < ys.length), ys[i] = g (i+1) :=
        fun i hi => hg (i+1) (by simpa using hi)
      rw [rows_cons, dot, Finset.Nat.sum_antidiagonal_succ', hy,
        ih ys (fun i => g (i+1)) (by simpa using hl) ht]

open Polynomial OMA.S_mo_491762

theorem coeff_row (n m : ℕ) : (a n).coeff m = (D n m 0 0 : ℤ) := by
  let box := range (n+1) ×ˢ range (n+1)
  let f := fun p : ℕ × ℕ => (w n m p.1 p.2 : ℤ)
  have h : (a n).coeff m = ∑ p ∈ box.filter (fun p => p.1+p.2=m), f p := by
    rw [sum_filter]
    simp only [a, finsetSum_coeff, coeff_C_mul_X_pow, box, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : i+j=m
    · simp [f,w,e]
    · simp [e, Ne.symm e]
  rw [h]
  simp only [D, pow_zero, mul_one, Nat.cast_sum]
  apply sum_subset
  · intro p hp
    simpa using (mem_filter.mp hp).2
  · intro p hp hn
    have e : p.1+p.2=m := by simpa using hp
    simp only [mem_filter, box, mem_product, mem_range, e, and_true] at hn
    by_cases h1 : n < p.1
    · simp [f,w,Nat.choose_eq_zero_of_lt h1]
    · simp [f,w,Nat.choose_eq_zero_of_lt (show n < p.2 by omega)]

theorem prod_row (n r k i : ℕ) (hi : i ≤ k) :
    ((dot ((rows n k).2.drop i) (rows r k).2.reverse : ℕ) : ℤ) =
      (a n * a r).coeff (k-i) := by
  rw [rows_drop n k i hi, dot_eq n (k-i) _ (fun j => D r j 0 0)]
  · simp only [coeff_mul, coeff_row, Nat.cast_sum, Nat.cast_mul]
  · rw [List.length_reverse, rows_len]; omega
  · intro j hj
    rw [List.getElem_reverse, rows_get]
    rw [List.length_reverse, rows_len] at hj
    simp only [rows_len]
    rw [show k - (k+1-1-j) = j by omega]

def top (t : ℕ) := Nat.findGreatest (fun m => m ≤ 2*t ∧ m*(4*t-m) < 480*t) 239

def ok (t : ℕ) := band t 138 (top t)

theorem sound (t m : ℕ) (h : ok t = true) (hl : 138 ≤ m) (hu : m ≤ 239)
    (hh : m ≤ 2*t) (hc : m*(4*t-m) < 480*t) :
    0 ≤ (a (t-1) * a (t+1) - a t ^ 2).coeff m := by
  have hm : m ≤ top t := Nat.le_findGreatest hu ⟨hh,hc⟩
  unfold ok band at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hi : top t - m ≤ top t := Nat.sub_le _ _
  have he := (Nat.cast_le (α := ℤ)).mpr (h (top t - m) (by omega))
  rw [prod_row _ _ _ _ hi, prod_row _ _ _ _ hi, Nat.sub_sub_self hm] at he
  rw [coeff_sub, pow_two, sub_nonneg]
  exact he

theorem bound (t m : ℕ) (hl : 138 ≤ m) (hu : m ≤ 239)
    (hh : m ≤ 2*t) (hc : m*(4*t-m) < 480*t) : 69 ≤ t ∧ t ≤ 264 := by
  constructor
  · omega
  by_contra! h
  rw [Nat.mul_sub] at hc
  have cap : m*(4*t) < 480*t + m*m := by omega
  zify at cap hl hu h
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hl) (show (0 : ℤ) ≤ (t : ℤ)-265 by omega)]

def slice (start len : ℕ) : Bool :=
  (List.range len).all fun i => ok (start+i)

theorem fromSlice {start len t : ℕ} (h : slice start len = true)
    (hl : start ≤ t) (hu : t < start+len) : ok t = true := by
  simp only [slice, List.all_eq_true, List.mem_range] at h
  simpa [Nat.add_sub_of_le hl] using h (t-start) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block69 : slice 69 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block77 : slice 77 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block85 : slice 85 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block93 : slice 93 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block101 : slice 101 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block109 : slice 109 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block117 : slice 117 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block125 : slice 125 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block133 : slice 133 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block141 : slice 141 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block149 : slice 149 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block157 : slice 157 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block165 : slice 165 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block173 : slice 173 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block181 : slice 181 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block189 : slice 189 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block197 : slice 197 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block205 : slice 205 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block213 : slice 213 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block221 : slice 221 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block229 : slice 229 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block237 : slice 237 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block245 : slice 245 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block253 : slice 253 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem block261 : slice 261 4 = true := by decide +kernel

theorem all_ok (t : ℕ) (hl : 69 ≤ t) (hu : t ≤ 264) : ok t = true := by
  by_cases h69 : t < 77
  · exact fromSlice block69 (by omega) h69
  by_cases h77 : t < 85
  · exact fromSlice block77 (by omega) h77
  by_cases h85 : t < 93
  · exact fromSlice block85 (by omega) h85
  by_cases h93 : t < 101
  · exact fromSlice block93 (by omega) h93
  by_cases h101 : t < 109
  · exact fromSlice block101 (by omega) h101
  by_cases h109 : t < 117
  · exact fromSlice block109 (by omega) h109
  by_cases h117 : t < 125
  · exact fromSlice block117 (by omega) h117
  by_cases h125 : t < 133
  · exact fromSlice block125 (by omega) h125
  by_cases h133 : t < 141
  · exact fromSlice block133 (by omega) h133
  by_cases h141 : t < 149
  · exact fromSlice block141 (by omega) h141
  by_cases h149 : t < 157
  · exact fromSlice block149 (by omega) h149
  by_cases h157 : t < 165
  · exact fromSlice block157 (by omega) h157
  by_cases h165 : t < 173
  · exact fromSlice block165 (by omega) h165
  by_cases h173 : t < 181
  · exact fromSlice block173 (by omega) h173
  by_cases h181 : t < 189
  · exact fromSlice block181 (by omega) h181
  by_cases h189 : t < 197
  · exact fromSlice block189 (by omega) h189
  by_cases h197 : t < 205
  · exact fromSlice block197 (by omega) h197
  by_cases h205 : t < 213
  · exact fromSlice block205 (by omega) h205
  by_cases h213 : t < 221
  · exact fromSlice block213 (by omega) h213
  by_cases h221 : t < 229
  · exact fromSlice block221 (by omega) h221
  by_cases h229 : t < 237
  · exact fromSlice block229 (by omega) h229
  by_cases h237 : t < 245
  · exact fromSlice block237 (by omega) h237
  by_cases h245 : t < 253
  · exact fromSlice block245 (by omega) h245
  by_cases h253 : t < 261
  · exact fromSlice block253 (by omega) h253
  exact fromSlice block261 (by omega) (by omega)

end SunBand

theorem OMA.solution : OMA.R_mo_491762_R2_H3_R1.H3 := by
  intro t m _ hl hu hh hc
  obtain ⟨lo, hi⟩ := SunBand.bound t m hl hu hh hc
  exact SunBand.sound t m (SunBand.all_ok t lo hi) hl hu hh hc
