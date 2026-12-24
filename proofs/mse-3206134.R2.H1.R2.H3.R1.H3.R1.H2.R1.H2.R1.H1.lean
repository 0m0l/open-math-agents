import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band `k = 18` (part H1) of the odd `5`-multiple branch. The leading digit `5` pins the centre
`c = 2 * a + (n - 1) * d` to a short window `[cLo, cHi]` for each pair `(n, k)`; the narrowness
bound then caps the step `d`. A kernel sweep checks every `(a, d)` in that window.
-/

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1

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

theorem pair_sound (n k cLo cHi D dLo dHi : ℕ) (hn : 2 ≤ n) (hk : 4 ≤ k) (hc1 : 1 ≤ cLo)
    (hX : (cLo - 1) ^ n ≤ 2 ^ n * 5 * 10 ^ (2 * k - 1))
    (hY : 2 ^ n * 6 * 10 ^ (2 * k - 1) ≤ cHi ^ n)
    (hD : 2 * cHi ≤ ((n - 1) * D - 1) ^ 2)
    (hrows : ∀ d, dLo ≤ d → d < dHi → row n (2 * k) cLo cHi d = true) :
    ∀ a d, dLo ≤ d → (D ≤ dHi ∨ d < dHi) →
      300 < a → 0 < d → ((n - 1) * d - 1) ^ 2 < 4 * a → a % 2 = 1 → d % 2 = 0 →
      2 ^ n * 5 * 10 ^ (2 * k - 1) < (2 * a + (n - 1) * d) ^ n →
      (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1) →
      10 ^ (2 * k - 1) ≤ (∏ i ∈ range n, (a + i * d)) →
      (∏ i ∈ range n, (a + i * d)) < 10 ^ (2 * k) →
      (∏ i ∈ range n, (a + i * d)) % 11 = 0 →
      ¬ IsPalindrome (∏ i ∈ range n, (a + i * d)) := by
  intro a d hdl hdh ha hd hnar ha2 hd2 hlo hhi hp0 hp h11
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
  have hdH : d < dHi := by omega
  have hchk := row_sound (hrows d hdl hdH) hd2 ha2 hcl hch
  rw [← pr_eq] at hp0 hp h11 ⊢
  exact checkOne_sound hchk ha2 ha hnar (by omega) hp0 hp h11

private theorem c_18_6_1 : rows 6 36 1781798 1836772 1 2 = true := by decide +kernel
private theorem c_18_6_3 : rows 6 36 1781798 1836772 3 2 = true := by decide +kernel
private theorem c_18_6_5 : rows 6 36 1781798 1836772 5 2 = true := by decide +kernel
private theorem c_18_6_7 : rows 6 36 1781798 1836772 7 2 = true := by decide +kernel
private theorem c_18_6_9 : rows 6 36 1781798 1836772 9 2 = true := by decide +kernel
private theorem c_18_6_11 : rows 6 36 1781798 1836772 11 2 = true := by decide +kernel
private theorem c_18_6_13 : rows 6 36 1781798 1836772 13 2 = true := by decide +kernel
private theorem c_18_6_15 : rows 6 36 1781798 1836772 15 2 = true := by decide +kernel
private theorem c_18_6_17 : rows 6 36 1781798 1836772 17 2 = true := by decide +kernel
private theorem c_18_6_19 : rows 6 36 1781798 1836772 19 2 = true := by decide +kernel
private theorem c_18_6_21 : rows 6 36 1781798 1836772 21 2 = true := by decide +kernel
private theorem c_18_6_23 : rows 6 36 1781798 1836772 23 2 = true := by decide +kernel
private theorem c_18_6_25 : rows 6 36 1781798 1836772 25 2 = true := by decide +kernel
private theorem c_18_6_27 : rows 6 36 1781798 1836772 27 2 = true := by decide +kernel
private theorem c_18_6_29 : rows 6 36 1781798 1836772 29 2 = true := by decide +kernel
private theorem c_18_6_31 : rows 6 36 1781798 1836772 31 2 = true := by decide +kernel
private theorem c_18_6_33 : rows 6 36 1781798 1836772 33 2 = true := by decide +kernel
private theorem c_18_6_35 : rows 6 36 1781798 1836772 35 2 = true := by decide +kernel
private theorem c_18_6_37 : rows 6 36 1781798 1836772 37 2 = true := by decide +kernel
private theorem c_18_6_39 : rows 6 36 1781798 1836772 39 2 = true := by decide +kernel
private theorem c_18_6_41 : rows 6 36 1781798 1836772 41 2 = true := by decide +kernel
private theorem c_18_6_43 : rows 6 36 1781798 1836772 43 2 = true := by decide +kernel
private theorem c_18_6_45 : rows 6 36 1781798 1836772 45 2 = true := by decide +kernel
private theorem c_18_6_47 : rows 6 36 1781798 1836772 47 2 = true := by decide +kernel
private theorem c_18_6_49 : rows 6 36 1781798 1836772 49 2 = true := by decide +kernel
private theorem c_18_6_51 : rows 6 36 1781798 1836772 51 2 = true := by decide +kernel
private theorem c_18_6_53 : rows 6 36 1781798 1836772 53 2 = true := by decide +kernel
private theorem c_18_6_55 : rows 6 36 1781798 1836772 55 2 = true := by decide +kernel
private theorem c_18_6_57 : rows 6 36 1781798 1836772 57 2 = true := by decide +kernel
private theorem c_18_6_59 : rows 6 36 1781798 1836772 59 2 = true := by decide +kernel
private theorem c_18_6_61 : rows 6 36 1781798 1836772 61 2 = true := by decide +kernel
private theorem c_18_6_63 : rows 6 36 1781798 1836772 63 2 = true := by decide +kernel
private theorem c_18_6_65 : rows 6 36 1781798 1836772 65 2 = true := by decide +kernel
private theorem c_18_6_67 : rows 6 36 1781798 1836772 67 2 = true := by decide +kernel
private theorem c_18_6_69 : rows 6 36 1781798 1836772 69 2 = true := by decide +kernel
private theorem c_18_6_71 : rows 6 36 1781798 1836772 71 2 = true := by decide +kernel
private theorem c_18_6_73 : rows 6 36 1781798 1836772 73 2 = true := by decide +kernel
private theorem c_18_6_75 : rows 6 36 1781798 1836772 75 2 = true := by decide +kernel
private theorem c_18_6_77 : rows 6 36 1781798 1836772 77 2 = true := by decide +kernel
private theorem c_18_6_79 : rows 6 36 1781798 1836772 79 2 = true := by decide +kernel
private theorem c_18_6_81 : rows 6 36 1781798 1836772 81 2 = true := by decide +kernel
private theorem c_18_6_83 : rows 6 36 1781798 1836772 83 2 = true := by decide +kernel
private theorem c_18_6_85 : rows 6 36 1781798 1836772 85 2 = true := by decide +kernel
private theorem c_18_6_87 : rows 6 36 1781798 1836772 87 2 = true := by decide +kernel
private theorem c_18_6_89 : rows 6 36 1781798 1836772 89 2 = true := by decide +kernel
private theorem c_18_6_91 : rows 6 36 1781798 1836772 91 2 = true := by decide +kernel
private theorem c_18_6_93 : rows 6 36 1781798 1836772 93 2 = true := by decide +kernel
private theorem c_18_6_95 : rows 6 36 1781798 1836772 95 2 = true := by decide +kernel
private theorem c_18_6_97 : rows 6 36 1781798 1836772 97 2 = true := by decide +kernel
private theorem c_18_6_99 : rows 6 36 1781798 1836772 99 2 = true := by decide +kernel
private theorem c_18_6_101 : rows 6 36 1781798 1836772 101 2 = true := by decide +kernel
private theorem c_18_6_103 : rows 6 36 1781798 1836772 103 2 = true := by decide +kernel
private theorem c_18_6_105 : rows 6 36 1781798 1836772 105 2 = true := by decide +kernel
private theorem c_18_6_107 : rows 6 36 1781798 1836772 107 2 = true := by decide +kernel
private theorem c_18_6_109 : rows 6 36 1781798 1836772 109 2 = true := by decide +kernel
private theorem c_18_6_111 : rows 6 36 1781798 1836772 111 2 = true := by decide +kernel
private theorem c_18_6_113 : rows 6 36 1781798 1836772 113 2 = true := by decide +kernel
private theorem c_18_6_115 : rows 6 36 1781798 1836772 115 2 = true := by decide +kernel
private theorem c_18_6_117 : rows 6 36 1781798 1836772 117 2 = true := by decide +kernel
private theorem c_18_6_119 : rows 6 36 1781798 1836772 119 2 = true := by decide +kernel
private theorem c_18_6_121 : rows 6 36 1781798 1836772 121 2 = true := by decide +kernel
private theorem c_18_6_123 : rows 6 36 1781798 1836772 123 2 = true := by decide +kernel
private theorem c_18_6_125 : rows 6 36 1781798 1836772 125 2 = true := by decide +kernel
private theorem c_18_6_127 : rows 6 36 1781798 1836772 127 1 = true := by decide +kernel
private theorem r_18_6 : ∀ d, 1 ≤ d → d < 128 → row 6 36 1781798 1836772 d = true := by
  intro d h1 h2
  by_cases g0 : d < 3
  · exact rows_sound c_18_6_1 (by omega) (by omega)
  by_cases g1 : d < 5
  · exact rows_sound c_18_6_3 (by omega) (by omega)
  by_cases g2 : d < 7
  · exact rows_sound c_18_6_5 (by omega) (by omega)
  by_cases g3 : d < 9
  · exact rows_sound c_18_6_7 (by omega) (by omega)
  by_cases g4 : d < 11
  · exact rows_sound c_18_6_9 (by omega) (by omega)
  by_cases g5 : d < 13
  · exact rows_sound c_18_6_11 (by omega) (by omega)
  by_cases g6 : d < 15
  · exact rows_sound c_18_6_13 (by omega) (by omega)
  by_cases g7 : d < 17
  · exact rows_sound c_18_6_15 (by omega) (by omega)
  by_cases g8 : d < 19
  · exact rows_sound c_18_6_17 (by omega) (by omega)
  by_cases g9 : d < 21
  · exact rows_sound c_18_6_19 (by omega) (by omega)
  by_cases g10 : d < 23
  · exact rows_sound c_18_6_21 (by omega) (by omega)
  by_cases g11 : d < 25
  · exact rows_sound c_18_6_23 (by omega) (by omega)
  by_cases g12 : d < 27
  · exact rows_sound c_18_6_25 (by omega) (by omega)
  by_cases g13 : d < 29
  · exact rows_sound c_18_6_27 (by omega) (by omega)
  by_cases g14 : d < 31
  · exact rows_sound c_18_6_29 (by omega) (by omega)
  by_cases g15 : d < 33
  · exact rows_sound c_18_6_31 (by omega) (by omega)
  by_cases g16 : d < 35
  · exact rows_sound c_18_6_33 (by omega) (by omega)
  by_cases g17 : d < 37
  · exact rows_sound c_18_6_35 (by omega) (by omega)
  by_cases g18 : d < 39
  · exact rows_sound c_18_6_37 (by omega) (by omega)
  by_cases g19 : d < 41
  · exact rows_sound c_18_6_39 (by omega) (by omega)
  by_cases g20 : d < 43
  · exact rows_sound c_18_6_41 (by omega) (by omega)
  by_cases g21 : d < 45
  · exact rows_sound c_18_6_43 (by omega) (by omega)
  by_cases g22 : d < 47
  · exact rows_sound c_18_6_45 (by omega) (by omega)
  by_cases g23 : d < 49
  · exact rows_sound c_18_6_47 (by omega) (by omega)
  by_cases g24 : d < 51
  · exact rows_sound c_18_6_49 (by omega) (by omega)
  by_cases g25 : d < 53
  · exact rows_sound c_18_6_51 (by omega) (by omega)
  by_cases g26 : d < 55
  · exact rows_sound c_18_6_53 (by omega) (by omega)
  by_cases g27 : d < 57
  · exact rows_sound c_18_6_55 (by omega) (by omega)
  by_cases g28 : d < 59
  · exact rows_sound c_18_6_57 (by omega) (by omega)
  by_cases g29 : d < 61
  · exact rows_sound c_18_6_59 (by omega) (by omega)
  by_cases g30 : d < 63
  · exact rows_sound c_18_6_61 (by omega) (by omega)
  by_cases g31 : d < 65
  · exact rows_sound c_18_6_63 (by omega) (by omega)
  by_cases g32 : d < 67
  · exact rows_sound c_18_6_65 (by omega) (by omega)
  by_cases g33 : d < 69
  · exact rows_sound c_18_6_67 (by omega) (by omega)
  by_cases g34 : d < 71
  · exact rows_sound c_18_6_69 (by omega) (by omega)
  by_cases g35 : d < 73
  · exact rows_sound c_18_6_71 (by omega) (by omega)
  by_cases g36 : d < 75
  · exact rows_sound c_18_6_73 (by omega) (by omega)
  by_cases g37 : d < 77
  · exact rows_sound c_18_6_75 (by omega) (by omega)
  by_cases g38 : d < 79
  · exact rows_sound c_18_6_77 (by omega) (by omega)
  by_cases g39 : d < 81
  · exact rows_sound c_18_6_79 (by omega) (by omega)
  by_cases g40 : d < 83
  · exact rows_sound c_18_6_81 (by omega) (by omega)
  by_cases g41 : d < 85
  · exact rows_sound c_18_6_83 (by omega) (by omega)
  by_cases g42 : d < 87
  · exact rows_sound c_18_6_85 (by omega) (by omega)
  by_cases g43 : d < 89
  · exact rows_sound c_18_6_87 (by omega) (by omega)
  by_cases g44 : d < 91
  · exact rows_sound c_18_6_89 (by omega) (by omega)
  by_cases g45 : d < 93
  · exact rows_sound c_18_6_91 (by omega) (by omega)
  by_cases g46 : d < 95
  · exact rows_sound c_18_6_93 (by omega) (by omega)
  by_cases g47 : d < 97
  · exact rows_sound c_18_6_95 (by omega) (by omega)
  by_cases g48 : d < 99
  · exact rows_sound c_18_6_97 (by omega) (by omega)
  by_cases g49 : d < 101
  · exact rows_sound c_18_6_99 (by omega) (by omega)
  by_cases g50 : d < 103
  · exact rows_sound c_18_6_101 (by omega) (by omega)
  by_cases g51 : d < 105
  · exact rows_sound c_18_6_103 (by omega) (by omega)
  by_cases g52 : d < 107
  · exact rows_sound c_18_6_105 (by omega) (by omega)
  by_cases g53 : d < 109
  · exact rows_sound c_18_6_107 (by omega) (by omega)
  by_cases g54 : d < 111
  · exact rows_sound c_18_6_109 (by omega) (by omega)
  by_cases g55 : d < 113
  · exact rows_sound c_18_6_111 (by omega) (by omega)
  by_cases g56 : d < 115
  · exact rows_sound c_18_6_113 (by omega) (by omega)
  by_cases g57 : d < 117
  · exact rows_sound c_18_6_115 (by omega) (by omega)
  by_cases g58 : d < 119
  · exact rows_sound c_18_6_117 (by omega) (by omega)
  by_cases g59 : d < 121
  · exact rows_sound c_18_6_119 (by omega) (by omega)
  by_cases g60 : d < 123
  · exact rows_sound c_18_6_121 (by omega) (by omega)
  by_cases g61 : d < 125
  · exact rows_sound c_18_6_123 (by omega) (by omega)
  by_cases g62 : d < 127
  · exact rows_sound c_18_6_125 (by omega) (by omega)
  exact rows_sound c_18_6_127 (by omega) (by omega)

private theorem c_18_7_1 : rows 7 36 251700 258342 1 14 = true := by decide +kernel
private theorem c_18_7_15 : rows 7 36 251700 258342 15 14 = true := by decide +kernel
private theorem c_18_7_29 : rows 7 36 251700 258342 29 14 = true := by decide +kernel
private theorem c_18_7_43 : rows 7 36 251700 258342 43 14 = true := by decide +kernel
private theorem c_18_7_57 : rows 7 36 251700 258342 57 14 = true := by decide +kernel
private theorem c_18_7_71 : rows 7 36 251700 258342 71 14 = true := by decide +kernel
private theorem c_18_7_85 : rows 7 36 251700 258342 85 14 = true := by decide +kernel
private theorem c_18_7_99 : rows 7 36 251700 258342 99 14 = true := by decide +kernel
private theorem c_18_7_113 : rows 7 36 251700 258342 113 7 = true := by decide +kernel
private theorem r_18_7 : ∀ d, 1 ≤ d → d < 120 → row 7 36 251700 258342 d = true := by
  intro d h1 h2
  by_cases g0 : d < 15
  · exact rows_sound c_18_7_1 (by omega) (by omega)
  by_cases g1 : d < 29
  · exact rows_sound c_18_7_15 (by omega) (by omega)
  by_cases g2 : d < 43
  · exact rows_sound c_18_7_29 (by omega) (by omega)
  by_cases g3 : d < 57
  · exact rows_sound c_18_7_43 (by omega) (by omega)
  by_cases g4 : d < 71
  · exact rows_sound c_18_7_57 (by omega) (by omega)
  by_cases g5 : d < 85
  · exact rows_sound c_18_7_71 (by omega) (by omega)
  by_cases g6 : d < 99
  · exact rows_sound c_18_7_85 (by omega) (by omega)
  by_cases g7 : d < 113
  · exact rows_sound c_18_7_99 (by omega) (by omega)
  exact rows_sound c_18_7_113 (by omega) (by omega)

private theorem c_18_8_1 : rows 8 36 57997 59334 1 49 = true := by decide +kernel
private theorem r_18_8 : ∀ d, 1 ≤ d → d < 50 → row 8 36 57997 59334 d = true := by
  intro d h1 h2
  exact rows_sound c_18_8_1 (by omega) (by omega)

private theorem c_18_9_1 : rows 9 36 18518 18897 1 24 = true := by decide +kernel
private theorem r_18_9 : ∀ d, 1 ≤ d → d < 25 → row 9 36 18518 18897 d = true := by
  intro d h1 h2
  exact rows_sound c_18_9_1 (by omega) (by omega)

private theorem c_18_10_1 : rows 10 36 7429 7566 1 13 = true := by decide +kernel
private theorem r_18_10 : ∀ d, 1 ≤ d → d < 14 → row 10 36 7429 7566 d = true := by
  intro d h1 h2
  exact rows_sound c_18_10_1 (by omega) (by omega)

private theorem c_18_11_1 : rows 11 36 3519 3578 1 8 = true := by decide +kernel
private theorem r_18_11 : ∀ d, 1 ≤ d → d < 9 → row 11 36 3519 3578 d = true := by
  intro d h1 h2
  exact rows_sound c_18_11_1 (by omega) (by omega)

private theorem c_18_12_1 : rows 12 36 1888 1917 1 5 = true := by decide +kernel
private theorem r_18_12 : ∀ d, 1 ≤ d → d < 6 → row 12 36 1888 1917 d = true := by
  intro d h1 h2
  exact rows_sound c_18_12_1 (by omega) (by omega)

private theorem c_18_13_1 : rows 13 36 1115 1131 1 4 = true := by decide +kernel
private theorem r_18_13 : ∀ d, 1 ≤ d → d < 5 → row 13 36 1115 1131 d = true := by
  intro d h1 h2
  exact rows_sound c_18_13_1 (by omega) (by omega)

private theorem c_18_14_1 : rows 14 36 710 719 1 2 = true := by decide +kernel
private theorem r_18_14 : ∀ d, 1 ≤ d → d < 3 → row 14 36 710 719 d = true := by
  intro d h1 h2
  exact rows_sound c_18_14_1 (by omega) (by omega)

private theorem c_18_15_1 : rows 15 36 480 486 1 2 = true := by decide +kernel
private theorem r_18_15 : ∀ d, 1 ≤ d → d < 3 → row 15 36 480 486 d = true := by
  intro d h1 h2
  exact rows_sound c_18_15_1 (by omega) (by omega)

private theorem c_18_16_1 : rows 16 36 341 345 1 1 = true := by decide +kernel
private theorem r_18_16 : ∀ d, 1 ≤ d → d < 2 → row 16 36 341 345 d = true := by
  intro d h1 h2
  exact rows_sound c_18_16_1 (by omega) (by omega)

private theorem c_18_17_1 : rows 17 36 252 255 1 1 = true := by decide +kernel
private theorem r_18_17 : ∀ d, 1 ≤ d → d < 2 → row 17 36 252 255 d = true := by
  intro d h1 h2
  exact rows_sound c_18_17_1 (by omega) (by omega)

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1

open OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n a d k hn ha hd narrow hk hk18 hsm _ ha2 hd2 _
  dsimp only
  intro hp0 hhi _ h11 hnk _ hpin _
  obtain ⟨hlo, hup⟩ := hpin
  obtain rfl : k = 18 := by omega
  have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_sound 6 18 1781798 1836772 384 1 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_6 a d (by omega) (Or.inr (by omega)) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 7 18 251700 258342 120 1 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_7 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 8 18 57997 59334 50 1 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_8 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 9 18 18518 18897 25 1 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_9 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 10 18 7429 7566 14 1 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_10 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 11 18 3519 3578 9 1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_11 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 12 18 1888 1917 6 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_12 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 13 18 1115 1131 5 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_13 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 14 18 710 719 3 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_14 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 15 18 480 486 3 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_15 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 16 18 341 345 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_16 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
  · exact pair_sound 17 18 252 255 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_17 a d (by omega) (Or.inl le_rfl) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11

