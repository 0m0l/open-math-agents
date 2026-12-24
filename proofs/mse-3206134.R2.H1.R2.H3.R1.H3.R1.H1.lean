import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band `10 ≤ k ≤ 16` of the odd `5`-multiple branch. The leading digit `5` pins the centre
`c = 2 * a + (n - 1) * d` to a short window `[cLo, cHi]` for each pair `(n, k)`; the narrowness
bound then caps the step `d`. A kernel sweep checks every `(a, d)` in that window.
-/

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H1

open Finset OMA.S_mse_3206134

/-- Product of the progression, by `Nat.rec` with literal operations (fast in the kernel). -/
def pr (a d n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i ih => Nat.mul ih (Nat.add a (Nat.mul i d))) n

theorem pr_eq (a d n : ℕ) : pr a d n = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    rfl

/-- The outer `f` digit pairs of `P`, read as an `L`-digit numeral, agree. -/
def out (P L : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => out P L f && Nat.beq (P / 10 ^ f % 10) (P / 10 ^ (L - 1 - f) % 10)

theorem digit_symm {P L i : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L)
    (hi : i < L) : P / 10 ^ i % 10 = P / 10 ^ (L - 1 - i) % 10 := by
  rw [← Nat.getD_digits P i (by decide), ← Nat.getD_digits P (L - 1 - i) (by decide)]
  unfold IsPalindrome at hpal
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have h := List.getElem_reverse (l := Nat.digits 10 P) (i := i) (by simpa using by omega)
  simp only [hpal, hL] at h
  exact h

theorem out_true {P L : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L) :
    ∀ f, f ≤ L → out P L f = true
  | 0, _ => rfl
  | f + 1, hf => by
    rw [out, out_true hpal hL f (by omega), Bool.true_and, Nat.beq_eq]
    exact digit_symm hpal hL (by omega)

/-- One-term test: the second digit pair first, then the outer eight pairs. -/
def tst (P L2 L : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod (Nat.div P 10) 10) (Nat.mod (Nat.div P L2) 10)) (!(out P L 8)) true

theorem tst_false {P L : ℕ} (hL8 : 8 ≤ L) (hpal : IsPalindrome P)
    (hL : (Nat.digits 10 P).length = L) : tst P (10 ^ (L - 2)) L = false := by
  have h := digit_symm hpal hL (show 1 < L by omega)
  rw [pow_one, show L - 1 - 1 = L - 2 by omega] at h
  have hb : Nat.beq (Nat.mod (Nat.div P 10) 10) (Nat.mod (Nat.div P (10 ^ (L - 2))) 10) = true :=
    Nat.beq_eq.mpr h
  rw [tst, hb, cond_true, out_true hpal hL 8 hL8]
  rfl

theorem digits_len {P L : ℕ} (h1 : 1 ≤ L) (hlo : 10 ^ (L - 1) ≤ P) (hhi : P < 10 ^ L) :
    (Nat.digits 10 P).length = L := by
  have hle : (Nat.digits 10 P).length ≤ L :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
  have hgt : L - 1 < (Nat.digits 10 P).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
  omega

/-- Final test on one product `P` with `L` digits expected. -/
def fin (L P : ℕ) : Bool :=
  Nat.ble (10 ^ L) P || Nat.blt P (10 ^ (L - 1)) || !(Nat.beq (P % 11) 0) || tst P (10 ^ (L - 2)) L

theorem fin_sound {L P : ℕ} (h : fin L P = true) (hL8 : 8 ≤ L) (hlo : 10 ^ (L - 1) ≤ P)
    (hhi : P < 10 ^ L) (h11 : P % 11 = 0) : ¬ IsPalindrome P := by
  intro hpal
  have ht := tst_false hL8 hpal (digits_len (by omega) hlo hhi)
  have e1 : Nat.ble (10 ^ L) P = false := by
    cases hb : Nat.ble (10 ^ L) P
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  have e2 : Nat.blt P (10 ^ (L - 1)) = false := by
    cases hb : Nat.blt P (10 ^ (L - 1))
    · rfl
    · exact absurd (Nat.blt_eq.mp hb) (by omega)
  have e3 : Nat.beq (P % 11) 0 = true := Nat.beq_eq.mpr h11
  rw [fin, e1, e2, e3, ht] at h
  exact absurd h (by decide)

def checkOne (n L a d : ℕ) : Bool :=
  cond (Nat.beq (a % 2) 1 && Nat.blt 300 a && Nat.blt (((n - 1) * d - 1) ^ 2) (4 * a))
    (fin L (pr a d n)) true

theorem checkOne_sound {n L a d : ℕ} (hchk : checkOne n L a d = true) (ha2 : a % 2 = 1)
    (ha : 300 < a) (hnar : ((n - 1) * d - 1) ^ 2 < 4 * a) (hL8 : 8 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ pr a d n)
    (hlt : pr a d n < 10 ^ L) (h11 : pr a d n % 11 = 0) : ¬ IsPalindrome (pr a d n) := by
  have e1 : Nat.beq (a % 2) 1 = true := Nat.beq_eq.mpr ha2
  have e2 : Nat.blt 300 a = true := Nat.blt_eq.mpr ha
  have e3 : Nat.blt (((n - 1) * d - 1) ^ 2) (4 * a) = true := Nat.blt_eq.mpr hnar
  rw [checkOne, e1, e2, e3] at hchk
  exact fin_sound hchk hL8 hlo hlt h11

/-- `t` holds on `[s, s + len)`. -/
def allb (t : ℕ → Bool) (s len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => cond (t (Nat.add s k)) ih false) len

theorem allb_sound {t : ℕ → Bool} {s i : ℕ} :
    ∀ len, allb t s len = true → s ≤ i → i < s + len → t i = true
  | 0, _, h1, h2 => by omega
  | k + 1, h, h1, h2 => by
    change cond (t (s + k)) (allb t s k) false = true at h
    cases ht : t (s + k) with
    | false => rw [ht] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [ht] at h
      by_cases hc : i = s + k
      · rw [hc]; exact ht
      · exact allb_sound k h h1 (by omega)

def row (n L cLo cHi d : ℕ) : Bool :=
  cond (Nat.beq (d % 2) 0)
    (allb (fun j => checkOne n L (Nat.add (Nat.mul 2 j) 1) d) ((cLo - (n - 1) * d) / 4)
      ((cHi - cLo) / 4 + 2)) true

def rows (n L cLo cHi s len : ℕ) : Bool :=
  allb (fun d => row n L cLo cHi d) s len

theorem rows_sound {n L cLo cHi s len d : ℕ} (h : rows n L cLo cHi s len = true)
    (h1 : s ≤ d) (h2 : d < s + len) : row n L cLo cHi d = true :=
  allb_sound len h h1 h2

theorem row_sound {n L cLo cHi d a : ℕ} (h : row n L cLo cHi d = true) (hd2 : d % 2 = 0)
    (ha2 : a % 2 = 1)
    (h1 : cLo ≤ 2 * a + (n - 1) * d) (h2 : 2 * a + (n - 1) * d ≤ cHi) :
    checkOne n L a d = true := by
  unfold row at h
  have hb : Nat.beq (d % 2) 0 = true := Nat.beq_eq.mpr hd2
  rw [hb, cond_true] at h
  generalize hx : (n - 1) * d = x at h1 h2 h
  have h' := allb_sound (i := a / 2) _ h (by omega) (by omega)
  have ha : Nat.add (Nat.mul 2 (a / 2)) 1 = a := by
    show 2 * (a / 2) + 1 = a
    omega
  simp only [ha] at h'
  exact h'

theorem pair_sound (n k cLo cHi D : ℕ) (hn : 2 ≤ n) (hk : 4 ≤ k) (hc1 : 1 ≤ cLo)
    (hX : (cLo - 1) ^ n ≤ 2 ^ n * 5 * 10 ^ (2 * k - 1))
    (hY : 2 ^ n * 6 * 10 ^ (2 * k - 1) ≤ cHi ^ n)
    (hD : 2 * cHi ≤ ((n - 1) * D - 1) ^ 2)
    (hrows : ∀ d, 1 ≤ d → d < D → row n (2 * k) cLo cHi d = true) :
    ∀ a d, 300 < a → 0 < d → ((n - 1) * d - 1) ^ 2 < 4 * a → a % 2 = 1 → d % 2 = 0 →
      2 ^ n * 5 * 10 ^ (2 * k - 1) < (2 * a + (n - 1) * d) ^ n →
      (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1) →
      10 ^ (2 * k - 1) ≤ (∏ i ∈ range n, (a + i * d)) →
      (∏ i ∈ range n, (a + i * d)) < 10 ^ (2 * k) →
      (∏ i ∈ range n, (a + i * d)) % 11 = 0 →
      ¬ IsPalindrome (∏ i ∈ range n, (a + i * d)) := by
  intro a d ha hd hnar ha2 hd2 hlo hhi hp0 hp h11
  have hcl : cLo ≤ 2 * a + (n - 1) * d := by
    by_contra hc
    have h' : (2 * a + (n - 1) * d) ^ n ≤ (cLo - 1) ^ n := Nat.pow_le_pow_left (by omega) n
    exact absurd (hlo.trans_le (h'.trans hX)) (lt_irrefl _)
  have hch : 2 * a + (n - 1) * d ≤ cHi := by
    by_contra hc
    have h' : cHi ^ n ≤ (2 * a + (n - 1) * d - 1) ^ n := Nat.pow_le_pow_left (by omega) n
    exact absurd (hhi.trans_le (hY.trans h')) (lt_irrefl _)
  have hdD : d < D := by
    by_contra hc
    have hm : (n - 1) * D ≤ (n - 1) * d := Nat.mul_le_mul_left _ (by omega)
    have h1 : (n - 1) * D - 1 ≤ (n - 1) * d - 1 := Nat.sub_le_sub_right hm 1
    have h2 : ((n - 1) * D - 1) ^ 2 ≤ ((n - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 4 * a ≤ 2 * cHi := by omega
    exact absurd (hnar.trans_le (h3.trans (hD.trans h2))) (lt_irrefl _)
  have hchk := row_sound (hrows d hd hdD) hd2 ha2 hcl hch
  rw [← pr_eq] at hp0 hp h11 ⊢
  exact checkOne_sound hchk ha2 ha hnar (by omega) hp0 hp h11

private theorem c_10_6_1 : rows 6 20 3839 3958 1 17 = true := by decide +kernel
private theorem r_10_6 : ∀ d, 1 ≤ d → d < 18 → row 6 20 3839 3958 d = true := by
  intro d h1 h2
  exact rows_sound c_10_6_1 (by omega) (by omega)

private theorem c_10_7_1 : rows 7 20 1304 1339 1 8 = true := by decide +kernel
private theorem r_10_7 : ∀ d, 1 ≤ d → d < 9 → row 7 20 1304 1339 d = true := by
  intro d h1 h2
  exact rows_sound c_10_7_1 (by omega) (by omega)

private theorem c_10_8_1 : rows 8 20 580 594 1 5 = true := by decide +kernel
private theorem r_10_8 : ∀ d, 1 ≤ d → d < 6 → row 8 20 580 594 d = true := by
  intro d h1 h2
  exact rows_sound c_10_8_1 (by omega) (by omega)

private theorem c_10_9_1 : rows 9 20 309 316 1 3 = true := by decide +kernel
private theorem r_10_9 : ∀ d, 1 ≤ d → d < 4 → row 9 20 309 316 d = true := by
  intro d h1 h2
  exact rows_sound c_10_9_1 (by omega) (by omega)

private theorem c_11_6_1 : rows 6 22 8271 8526 1 26 = true := by decide +kernel
private theorem r_11_6 : ∀ d, 1 ≤ d → d < 27 → row 6 22 8271 8526 d = true := by
  intro d h1 h2
  exact rows_sound c_11_6_1 (by omega) (by omega)

private theorem c_11_7_1 : rows 7 22 2517 2584 1 12 = true := by decide +kernel
private theorem r_11_7 : ∀ d, 1 ≤ d → d < 13 → row 7 22 2517 2584 d = true := by
  intro d h1 h2
  exact rows_sound c_11_7_1 (by omega) (by omega)

private theorem c_11_8_1 : rows 8 22 1032 1056 1 6 = true := by decide +kernel
private theorem r_11_8 : ∀ d, 1 ≤ d → d < 7 → row 8 22 1032 1056 d = true := by
  intro d h1 h2
  exact rows_sound c_11_8_1 (by omega) (by omega)

private theorem c_11_9_1 : rows 9 22 516 526 1 4 = true := by decide +kernel
private theorem r_11_9 : ∀ d, 1 ≤ d → d < 5 → row 9 22 516 526 d = true := by
  intro d h1 h2
  exact rows_sound c_11_9_1 (by omega) (by omega)

private theorem c_11_10_1 : rows 10 22 296 302 1 2 = true := by decide +kernel
private theorem r_11_10 : ∀ d, 1 ≤ d → d < 3 → row 10 22 296 302 d = true := by
  intro d h1 h2
  exact rows_sound c_11_10_1 (by omega) (by omega)

private theorem c_12_6_1 : rows 6 24 17818 18368 1 38 = true := by decide +kernel
private theorem r_12_6 : ∀ d, 1 ≤ d → d < 39 → row 6 24 17818 18368 d = true := by
  intro d h1 h2
  exact rows_sound c_12_6_1 (by omega) (by omega)

private theorem c_12_7_1 : rows 7 24 4860 4988 1 16 = true := by decide +kernel
private theorem r_12_7 : ∀ d, 1 ≤ d → d < 17 → row 7 24 4860 4988 d = true := by
  intro d h1 h2
  exact rows_sound c_12_7_1 (by omega) (by omega)

private theorem c_12_8_1 : rows 8 24 1835 1877 1 8 = true := by decide +kernel
private theorem r_12_8 : ∀ d, 1 ≤ d → d < 9 → row 8 24 1835 1877 d = true := by
  intro d h1 h2
  exact rows_sound c_12_8_1 (by omega) (by omega)

private theorem c_12_9_1 : rows 9 24 860 878 1 5 = true := by decide +kernel
private theorem r_12_9 : ∀ d, 1 ≤ d → d < 6 → row 9 24 860 878 d = true := by
  intro d h1 h2
  exact rows_sound c_12_9_1 (by omega) (by omega)

private theorem c_12_10_1 : rows 10 24 469 478 1 3 = true := by decide +kernel
private theorem r_12_10 : ∀ d, 1 ≤ d → d < 4 → row 10 24 469 478 d = true := by
  intro d h1 h2
  exact rows_sound c_12_10_1 (by omega) (by omega)

private theorem c_12_11_1 : rows 11 24 286 291 1 2 = true := by decide +kernel
private theorem r_12_11 : ∀ d, 1 ≤ d → d < 3 → row 11 24 286 291 d = true := by
  intro d h1 h2
  exact rows_sound c_12_11_1 (by omega) (by omega)

private theorem c_13_6_1 : rows 6 26 38388 39573 1 40 = true := by decide +kernel
private theorem c_13_6_41 : rows 6 26 38388 39573 41 16 = true := by decide +kernel
private theorem r_13_6 : ∀ d, 1 ≤ d → d < 57 → row 6 26 38388 39573 d = true := by
  intro d h1 h2
  by_cases g0 : d < 41
  · exact rows_sound c_13_6_1 (by omega) (by omega)
  exact rows_sound c_13_6_41 (by omega) (by omega)

private theorem c_13_7_1 : rows 7 26 9383 9630 1 23 = true := by decide +kernel
private theorem r_13_7 : ∀ d, 1 ≤ d → d < 24 → row 7 26 9383 9630 d = true := by
  intro d h1 h2
  exact rows_sound c_13_7_1 (by omega) (by omega)

private theorem c_13_8_1 : rows 8 26 3262 3337 1 11 = true := by decide +kernel
private theorem r_13_8 : ∀ d, 1 ≤ d → d < 12 → row 8 26 3262 3337 d = true := by
  intro d h1 h2
  exact rows_sound c_13_8_1 (by omega) (by omega)

private theorem c_13_9_1 : rows 9 26 1434 1464 1 6 = true := by decide +kernel
private theorem r_13_9 : ∀ d, 1 ≤ d → d < 7 → row 9 26 1434 1464 d = true := by
  intro d h1 h2
  exact rows_sound c_13_9_1 (by omega) (by omega)

private theorem c_13_10_1 : rows 10 26 743 757 1 4 = true := by decide +kernel
private theorem r_13_10 : ∀ d, 1 ≤ d → d < 5 → row 10 26 743 757 d = true := by
  intro d h1 h2
  exact rows_sound c_13_10_1 (by omega) (by omega)

private theorem c_13_11_1 : rows 11 26 434 442 1 3 = true := by decide +kernel
private theorem r_13_11 : ∀ d, 1 ≤ d → d < 4 → row 11 26 434 442 d = true := by
  intro d h1 h2
  exact rows_sound c_13_11_1 (by omega) (by omega)

private theorem c_13_12_1 : rows 12 26 278 282 1 2 = true := by decide +kernel
private theorem r_13_12 : ∀ d, 1 ≤ d → d < 3 → row 12 26 278 282 d = true := by
  intro d h1 h2
  exact rows_sound c_13_12_1 (by omega) (by omega)

private theorem c_14_6_1 : rows 6 28 82704 85256 1 18 = true := by decide +kernel
private theorem c_14_6_19 : rows 6 28 82704 85256 19 18 = true := by decide +kernel
private theorem c_14_6_37 : rows 6 28 82704 85256 37 18 = true := by decide +kernel
private theorem c_14_6_55 : rows 6 28 82704 85256 55 18 = true := by decide +kernel
private theorem c_14_6_73 : rows 6 28 82704 85256 73 10 = true := by decide +kernel
private theorem r_14_6 : ∀ d, 1 ≤ d → d < 83 → row 6 28 82704 85256 d = true := by
  intro d h1 h2
  by_cases g0 : d < 19
  · exact rows_sound c_14_6_1 (by omega) (by omega)
  by_cases g1 : d < 37
  · exact rows_sound c_14_6_19 (by omega) (by omega)
  by_cases g2 : d < 55
  · exact rows_sound c_14_6_37 (by omega) (by omega)
  by_cases g3 : d < 73
  · exact rows_sound c_14_6_55 (by omega) (by omega)
  exact rows_sound c_14_6_73 (by omega) (by omega)

private theorem c_14_7_1 : rows 7 28 18115 18593 1 32 = true := by decide +kernel
private theorem r_14_7 : ∀ d, 1 ≤ d → d < 33 → row 7 28 18115 18593 d = true := by
  intro d h1 h2
  exact rows_sound c_14_7_1 (by omega) (by omega)

private theorem c_14_8_1 : rows 8 28 5800 5934 1 15 = true := by decide +kernel
private theorem r_14_8 : ∀ d, 1 ≤ d → d < 16 → row 8 28 5800 5934 d = true := by
  intro d h1 h2
  exact rows_sound c_14_8_1 (by omega) (by omega)

private theorem c_14_9_1 : rows 9 28 2392 2441 1 8 = true := by decide +kernel
private theorem r_14_9 : ∀ d, 1 ≤ d → d < 9 → row 9 28 2392 2441 d = true := by
  intro d h1 h2
  exact rows_sound c_14_9_1 (by omega) (by omega)

private theorem c_14_10_1 : rows 10 28 1178 1200 1 5 = true := by decide +kernel
private theorem r_14_10 : ∀ d, 1 ≤ d → d < 6 → row 10 28 1178 1200 d = true := by
  intro d h1 h2
  exact rows_sound c_14_10_1 (by omega) (by omega)

private theorem c_14_11_1 : rows 11 28 660 671 1 3 = true := by decide +kernel
private theorem r_14_11 : ∀ d, 1 ≤ d → d < 4 → row 11 28 660 671 d = true := by
  intro d h1 h2
  exact rows_sound c_14_11_1 (by omega) (by omega)

private theorem c_14_12_1 : rows 12 28 407 413 1 2 = true := by decide +kernel
private theorem r_14_12 : ∀ d, 1 ≤ d → d < 3 → row 12 28 407 413 d = true := by
  intro d h1 h2
  exact rows_sound c_14_12_1 (by omega) (by omega)

private theorem c_14_13_1 : rows 13 28 271 275 1 2 = true := by decide +kernel
private theorem r_14_13 : ∀ d, 1 ≤ d → d < 3 → row 13 28 271 275 d = true := by
  intro d h1 h2
  exact rows_sound c_14_13_1 (by omega) (by omega)

private theorem c_15_6_1 : rows 6 30 178180 183678 1 8 = true := by decide +kernel
private theorem c_15_6_9 : rows 6 30 178180 183678 9 8 = true := by decide +kernel
private theorem c_15_6_17 : rows 6 30 178180 183678 17 8 = true := by decide +kernel
private theorem c_15_6_25 : rows 6 30 178180 183678 25 8 = true := by decide +kernel
private theorem c_15_6_33 : rows 6 30 178180 183678 33 8 = true := by decide +kernel
private theorem c_15_6_41 : rows 6 30 178180 183678 41 8 = true := by decide +kernel
private theorem c_15_6_49 : rows 6 30 178180 183678 49 8 = true := by decide +kernel
private theorem c_15_6_57 : rows 6 30 178180 183678 57 8 = true := by decide +kernel
private theorem c_15_6_65 : rows 6 30 178180 183678 65 8 = true := by decide +kernel
private theorem c_15_6_73 : rows 6 30 178180 183678 73 8 = true := by decide +kernel
private theorem c_15_6_81 : rows 6 30 178180 183678 81 8 = true := by decide +kernel
private theorem c_15_6_89 : rows 6 30 178180 183678 89 8 = true := by decide +kernel
private theorem c_15_6_97 : rows 6 30 178180 183678 97 8 = true := by decide +kernel
private theorem c_15_6_105 : rows 6 30 178180 183678 105 8 = true := by decide +kernel
private theorem c_15_6_113 : rows 6 30 178180 183678 113 8 = true := by decide +kernel
private theorem c_15_6_121 : rows 6 30 178180 183678 121 1 = true := by decide +kernel
private theorem r_15_6 : ∀ d, 1 ≤ d → d < 122 → row 6 30 178180 183678 d = true := by
  intro d h1 h2
  by_cases g0 : d < 9
  · exact rows_sound c_15_6_1 (by omega) (by omega)
  by_cases g1 : d < 17
  · exact rows_sound c_15_6_9 (by omega) (by omega)
  by_cases g2 : d < 25
  · exact rows_sound c_15_6_17 (by omega) (by omega)
  by_cases g3 : d < 33
  · exact rows_sound c_15_6_25 (by omega) (by omega)
  by_cases g4 : d < 41
  · exact rows_sound c_15_6_33 (by omega) (by omega)
  by_cases g5 : d < 49
  · exact rows_sound c_15_6_41 (by omega) (by omega)
  by_cases g6 : d < 57
  · exact rows_sound c_15_6_49 (by omega) (by omega)
  by_cases g7 : d < 65
  · exact rows_sound c_15_6_57 (by omega) (by omega)
  by_cases g8 : d < 73
  · exact rows_sound c_15_6_65 (by omega) (by omega)
  by_cases g9 : d < 81
  · exact rows_sound c_15_6_73 (by omega) (by omega)
  by_cases g10 : d < 89
  · exact rows_sound c_15_6_81 (by omega) (by omega)
  by_cases g11 : d < 97
  · exact rows_sound c_15_6_89 (by omega) (by omega)
  by_cases g12 : d < 105
  · exact rows_sound c_15_6_97 (by omega) (by omega)
  by_cases g13 : d < 113
  · exact rows_sound c_15_6_105 (by omega) (by omega)
  by_cases g14 : d < 121
  · exact rows_sound c_15_6_113 (by omega) (by omega)
  exact rows_sound c_15_6_121 (by omega) (by omega)

private theorem c_15_7_1 : rows 7 30 34974 35897 1 44 = true := by decide +kernel
private theorem r_15_7 : ∀ d, 1 ≤ d → d < 45 → row 7 30 34974 35897 d = true := by
  intro d h1 h2
  exact rows_sound c_15_7_1 (by omega) (by omega)

private theorem c_15_8_1 : rows 8 30 10314 10552 1 20 = true := by decide +kernel
private theorem r_15_8 : ∀ d, 1 ≤ d → d < 21 → row 8 30 10314 10552 d = true := by
  intro d h1 h2
  exact rows_sound c_15_8_1 (by omega) (by omega)

private theorem c_15_9_1 : rows 9 30 3990 4072 1 11 = true := by decide +kernel
private theorem r_15_9 : ∀ d, 1 ≤ d → d < 12 → row 9 30 3990 4072 d = true := by
  intro d h1 h2
  exact rows_sound c_15_9_1 (by omega) (by omega)

private theorem c_15_10_1 : rows 10 30 1867 1901 1 6 = true := by decide +kernel
private theorem r_15_10 : ∀ d, 1 ≤ d → d < 7 → row 10 30 1867 1901 d = true := by
  intro d h1 h2
  exact rows_sound c_15_10_1 (by omega) (by omega)

private theorem c_15_11_1 : rows 11 30 1003 1019 1 4 = true := by decide +kernel
private theorem r_15_11 : ∀ d, 1 ≤ d → d < 5 → row 11 30 1003 1019 d = true := by
  intro d h1 h2
  exact rows_sound c_15_11_1 (by omega) (by omega)

private theorem c_15_12_1 : rows 12 30 597 607 1 3 = true := by decide +kernel
private theorem r_15_12 : ∀ d, 1 ≤ d → d < 4 → row 12 30 597 607 d = true := by
  intro d h1 h2
  exact rows_sound c_15_12_1 (by omega) (by omega)

private theorem c_15_13_1 : rows 13 30 386 391 1 2 = true := by decide +kernel
private theorem r_15_13 : ∀ d, 1 ≤ d → d < 3 → row 13 30 386 391 d = true := by
  intro d h1 h2
  exact rows_sound c_15_13_1 (by omega) (by omega)

private theorem c_15_14_1 : rows 14 30 265 268 1 1 = true := by decide +kernel
private theorem r_15_14 : ∀ d, 1 ≤ d → d < 2 → row 14 30 265 268 d = true := by
  intro d h1 h2
  exact rows_sound c_15_14_1 (by omega) (by omega)

private theorem c_16_6_1 : rows 6 32 383877 395721 1 4 = true := by decide +kernel
private theorem c_16_6_5 : rows 6 32 383877 395721 5 4 = true := by decide +kernel
private theorem c_16_6_9 : rows 6 32 383877 395721 9 4 = true := by decide +kernel
private theorem c_16_6_13 : rows 6 32 383877 395721 13 4 = true := by decide +kernel
private theorem c_16_6_17 : rows 6 32 383877 395721 17 4 = true := by decide +kernel
private theorem c_16_6_21 : rows 6 32 383877 395721 21 4 = true := by decide +kernel
private theorem c_16_6_25 : rows 6 32 383877 395721 25 4 = true := by decide +kernel
private theorem c_16_6_29 : rows 6 32 383877 395721 29 4 = true := by decide +kernel
private theorem c_16_6_33 : rows 6 32 383877 395721 33 4 = true := by decide +kernel
private theorem c_16_6_37 : rows 6 32 383877 395721 37 4 = true := by decide +kernel
private theorem c_16_6_41 : rows 6 32 383877 395721 41 4 = true := by decide +kernel
private theorem c_16_6_45 : rows 6 32 383877 395721 45 4 = true := by decide +kernel
private theorem c_16_6_49 : rows 6 32 383877 395721 49 4 = true := by decide +kernel
private theorem c_16_6_53 : rows 6 32 383877 395721 53 4 = true := by decide +kernel
private theorem c_16_6_57 : rows 6 32 383877 395721 57 4 = true := by decide +kernel
private theorem c_16_6_61 : rows 6 32 383877 395721 61 4 = true := by decide +kernel
private theorem c_16_6_65 : rows 6 32 383877 395721 65 4 = true := by decide +kernel
private theorem c_16_6_69 : rows 6 32 383877 395721 69 4 = true := by decide +kernel
private theorem c_16_6_73 : rows 6 32 383877 395721 73 4 = true := by decide +kernel
private theorem c_16_6_77 : rows 6 32 383877 395721 77 4 = true := by decide +kernel
private theorem c_16_6_81 : rows 6 32 383877 395721 81 4 = true := by decide +kernel
private theorem c_16_6_85 : rows 6 32 383877 395721 85 4 = true := by decide +kernel
private theorem c_16_6_89 : rows 6 32 383877 395721 89 4 = true := by decide +kernel
private theorem c_16_6_93 : rows 6 32 383877 395721 93 4 = true := by decide +kernel
private theorem c_16_6_97 : rows 6 32 383877 395721 97 4 = true := by decide +kernel
private theorem c_16_6_101 : rows 6 32 383877 395721 101 4 = true := by decide +kernel
private theorem c_16_6_105 : rows 6 32 383877 395721 105 4 = true := by decide +kernel
private theorem c_16_6_109 : rows 6 32 383877 395721 109 4 = true := by decide +kernel
private theorem c_16_6_113 : rows 6 32 383877 395721 113 4 = true := by decide +kernel
private theorem c_16_6_117 : rows 6 32 383877 395721 117 4 = true := by decide +kernel
private theorem c_16_6_121 : rows 6 32 383877 395721 121 4 = true := by decide +kernel
private theorem c_16_6_125 : rows 6 32 383877 395721 125 4 = true := by decide +kernel
private theorem c_16_6_129 : rows 6 32 383877 395721 129 4 = true := by decide +kernel
private theorem c_16_6_133 : rows 6 32 383877 395721 133 4 = true := by decide +kernel
private theorem c_16_6_137 : rows 6 32 383877 395721 137 4 = true := by decide +kernel
private theorem c_16_6_141 : rows 6 32 383877 395721 141 4 = true := by decide +kernel
private theorem c_16_6_145 : rows 6 32 383877 395721 145 4 = true := by decide +kernel
private theorem c_16_6_149 : rows 6 32 383877 395721 149 4 = true := by decide +kernel
private theorem c_16_6_153 : rows 6 32 383877 395721 153 4 = true := by decide +kernel
private theorem c_16_6_157 : rows 6 32 383877 395721 157 4 = true := by decide +kernel
private theorem c_16_6_161 : rows 6 32 383877 395721 161 4 = true := by decide +kernel
private theorem c_16_6_165 : rows 6 32 383877 395721 165 4 = true := by decide +kernel
private theorem c_16_6_169 : rows 6 32 383877 395721 169 4 = true := by decide +kernel
private theorem c_16_6_173 : rows 6 32 383877 395721 173 4 = true := by decide +kernel
private theorem c_16_6_177 : rows 6 32 383877 395721 177 2 = true := by decide +kernel
private theorem r_16_6 : ∀ d, 1 ≤ d → d < 179 → row 6 32 383877 395721 d = true := by
  intro d h1 h2
  by_cases g0 : d < 5
  · exact rows_sound c_16_6_1 (by omega) (by omega)
  by_cases g1 : d < 9
  · exact rows_sound c_16_6_5 (by omega) (by omega)
  by_cases g2 : d < 13
  · exact rows_sound c_16_6_9 (by omega) (by omega)
  by_cases g3 : d < 17
  · exact rows_sound c_16_6_13 (by omega) (by omega)
  by_cases g4 : d < 21
  · exact rows_sound c_16_6_17 (by omega) (by omega)
  by_cases g5 : d < 25
  · exact rows_sound c_16_6_21 (by omega) (by omega)
  by_cases g6 : d < 29
  · exact rows_sound c_16_6_25 (by omega) (by omega)
  by_cases g7 : d < 33
  · exact rows_sound c_16_6_29 (by omega) (by omega)
  by_cases g8 : d < 37
  · exact rows_sound c_16_6_33 (by omega) (by omega)
  by_cases g9 : d < 41
  · exact rows_sound c_16_6_37 (by omega) (by omega)
  by_cases g10 : d < 45
  · exact rows_sound c_16_6_41 (by omega) (by omega)
  by_cases g11 : d < 49
  · exact rows_sound c_16_6_45 (by omega) (by omega)
  by_cases g12 : d < 53
  · exact rows_sound c_16_6_49 (by omega) (by omega)
  by_cases g13 : d < 57
  · exact rows_sound c_16_6_53 (by omega) (by omega)
  by_cases g14 : d < 61
  · exact rows_sound c_16_6_57 (by omega) (by omega)
  by_cases g15 : d < 65
  · exact rows_sound c_16_6_61 (by omega) (by omega)
  by_cases g16 : d < 69
  · exact rows_sound c_16_6_65 (by omega) (by omega)
  by_cases g17 : d < 73
  · exact rows_sound c_16_6_69 (by omega) (by omega)
  by_cases g18 : d < 77
  · exact rows_sound c_16_6_73 (by omega) (by omega)
  by_cases g19 : d < 81
  · exact rows_sound c_16_6_77 (by omega) (by omega)
  by_cases g20 : d < 85
  · exact rows_sound c_16_6_81 (by omega) (by omega)
  by_cases g21 : d < 89
  · exact rows_sound c_16_6_85 (by omega) (by omega)
  by_cases g22 : d < 93
  · exact rows_sound c_16_6_89 (by omega) (by omega)
  by_cases g23 : d < 97
  · exact rows_sound c_16_6_93 (by omega) (by omega)
  by_cases g24 : d < 101
  · exact rows_sound c_16_6_97 (by omega) (by omega)
  by_cases g25 : d < 105
  · exact rows_sound c_16_6_101 (by omega) (by omega)
  by_cases g26 : d < 109
  · exact rows_sound c_16_6_105 (by omega) (by omega)
  by_cases g27 : d < 113
  · exact rows_sound c_16_6_109 (by omega) (by omega)
  by_cases g28 : d < 117
  · exact rows_sound c_16_6_113 (by omega) (by omega)
  by_cases g29 : d < 121
  · exact rows_sound c_16_6_117 (by omega) (by omega)
  by_cases g30 : d < 125
  · exact rows_sound c_16_6_121 (by omega) (by omega)
  by_cases g31 : d < 129
  · exact rows_sound c_16_6_125 (by omega) (by omega)
  by_cases g32 : d < 133
  · exact rows_sound c_16_6_129 (by omega) (by omega)
  by_cases g33 : d < 137
  · exact rows_sound c_16_6_133 (by omega) (by omega)
  by_cases g34 : d < 141
  · exact rows_sound c_16_6_137 (by omega) (by omega)
  by_cases g35 : d < 145
  · exact rows_sound c_16_6_141 (by omega) (by omega)
  by_cases g36 : d < 149
  · exact rows_sound c_16_6_145 (by omega) (by omega)
  by_cases g37 : d < 153
  · exact rows_sound c_16_6_149 (by omega) (by omega)
  by_cases g38 : d < 157
  · exact rows_sound c_16_6_153 (by omega) (by omega)
  by_cases g39 : d < 161
  · exact rows_sound c_16_6_157 (by omega) (by omega)
  by_cases g40 : d < 165
  · exact rows_sound c_16_6_161 (by omega) (by omega)
  by_cases g41 : d < 169
  · exact rows_sound c_16_6_165 (by omega) (by omega)
  by_cases g42 : d < 173
  · exact rows_sound c_16_6_169 (by omega) (by omega)
  by_cases g43 : d < 177
  · exact rows_sound c_16_6_173 (by omega) (by omega)
  exact rows_sound c_16_6_177 (by omega) (by omega)

private theorem c_16_7_1 : rows 7 32 67524 69306 1 26 = true := by decide +kernel
private theorem c_16_7_27 : rows 7 32 67524 69306 27 26 = true := by decide +kernel
private theorem c_16_7_53 : rows 7 32 67524 69306 53 10 = true := by decide +kernel
private theorem r_16_7 : ∀ d, 1 ≤ d → d < 63 → row 7 32 67524 69306 d = true := by
  intro d h1 h2
  by_cases g0 : d < 27
  · exact rows_sound c_16_7_1 (by omega) (by omega)
  by_cases g1 : d < 53
  · exact rows_sound c_16_7_27 (by omega) (by omega)
  exact rows_sound c_16_7_53 (by omega) (by omega)

private theorem c_16_8_1 : rows 8 32 18341 18763 1 27 = true := by decide +kernel
private theorem r_16_8 : ∀ d, 1 ≤ d → d < 28 → row 8 32 18341 18763 d = true := by
  intro d h1 h2
  exact rows_sound c_16_8_1 (by omega) (by omega)

private theorem c_16_9_1 : rows 9 32 6655 6792 1 14 = true := by decide +kernel
private theorem r_16_9 : ∀ d, 1 ≤ d → d < 15 → row 9 32 6655 6792 d = true := by
  intro d h1 h2
  exact rows_sound c_16_9_1 (by omega) (by omega)

private theorem c_16_10_1 : rows 10 32 2958 3012 1 8 = true := by decide +kernel
private theorem r_16_10 : ∀ d, 1 ≤ d → d < 9 → row 10 32 2958 3012 d = true := by
  intro d h1 h2
  exact rows_sound c_16_10_1 (by omega) (by omega)

private theorem c_16_11_1 : rows 11 32 1524 1549 1 5 = true := by decide +kernel
private theorem r_16_11 : ∀ d, 1 ≤ d → d < 6 → row 11 32 1524 1549 d = true := by
  intro d h1 h2
  exact rows_sound c_16_11_1 (by omega) (by omega)

private theorem c_16_12_1 : rows 12 32 877 890 1 3 = true := by decide +kernel
private theorem r_16_12 : ∀ d, 1 ≤ d → d < 4 → row 12 32 877 890 d = true := by
  intro d h1 h2
  exact rows_sound c_16_12_1 (by omega) (by omega)

private theorem c_16_13_1 : rows 13 32 549 557 1 2 = true := by decide +kernel
private theorem r_16_13 : ∀ d, 1 ≤ d → d < 3 → row 13 32 549 557 d = true := by
  intro d h1 h2
  exact rows_sound c_16_13_1 (by omega) (by omega)

private theorem c_16_14_1 : rows 14 32 368 373 1 2 = true := by decide +kernel
private theorem r_16_14 : ∀ d, 1 ≤ d → d < 3 → row 14 32 368 373 d = true := by
  intro d h1 h2
  exact rows_sound c_16_14_1 (by omega) (by omega)

private theorem c_16_15_1 : rows 15 32 260 263 1 1 = true := by decide +kernel
private theorem r_16_15 : ∀ d, 1 ≤ d → d < 2 → row 15 32 260 263 d = true := by
  intro d h1 h2
  exact rows_sound c_16_15_1 (by omega) (by omega)

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H1

open OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1.H1 := by
  intro n a d k hn ha hd narrow hk hk16 _ ha2 hd2 _
  dsimp only
  intro hp0 hhi _ h11 hnk _ hpin _
  obtain ⟨hlo, hup⟩ := hpin
  have hkc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hnc with rfl | rfl | rfl | rfl
    · exact pair_sound 6 10 3839 3958 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_10_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 10 1304 1339 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_10_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 10 580 594 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_10_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 10 309 316 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_10_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 11 8271 8526 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_11_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 11 2517 2584 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_11_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 11 1032 1056 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_11_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 11 516 526 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_11_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 11 296 302 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_11_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 12 17818 18368 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 12 4860 4988 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 12 1835 1877 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 12 860 878 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 12 469 478 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 12 286 291 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_12_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 13 38388 39573 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 13 9383 9630 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 13 3262 3337 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 13 1434 1464 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 13 743 757 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 13 434 442 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 12 13 278 282 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_13_12 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 14 82704 85256 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 14 18115 18593 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 14 5800 5934 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 14 2392 2441 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 14 1178 1200 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 14 660 671 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 12 14 407 413 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_12 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 13 14 271 275 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_14_13 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 15 178180 183678 122 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 15 34974 35897 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 15 10314 10552 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 15 3990 4072 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 15 1867 1901 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 15 1003 1019 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 12 15 597 607 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_12 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 13 15 386 391 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_13 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 14 15 265 268 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_15_14 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 16 383877 395721 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 16 67524 69306 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 16 18341 18763 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 16 6655 6792 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 16 2958 3012 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 16 1524 1549 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 12 16 877 890 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_12 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 13 16 549 557 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_13 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 14 16 368 373 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_14 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 15 16 260 263 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_16_15 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11

