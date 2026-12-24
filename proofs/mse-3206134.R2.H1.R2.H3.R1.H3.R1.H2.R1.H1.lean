import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band `k = 17` of the odd `5`-multiple branch. The leading digit `5` pins the centre
`c = 2 * a + (n - 1) * d` to a short window `[cLo, cHi]` for each pair `(n, k)`; the narrowness
bound then caps the step `d`. A kernel sweep checks every `(a, d)` in that window.
-/

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1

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

private theorem c_17_6_1 : rows 6 34 827038 852554 1 2 = true := by decide +kernel
private theorem c_17_6_3 : rows 6 34 827038 852554 3 2 = true := by decide +kernel
private theorem c_17_6_5 : rows 6 34 827038 852554 5 2 = true := by decide +kernel
private theorem c_17_6_7 : rows 6 34 827038 852554 7 2 = true := by decide +kernel
private theorem c_17_6_9 : rows 6 34 827038 852554 9 2 = true := by decide +kernel
private theorem c_17_6_11 : rows 6 34 827038 852554 11 2 = true := by decide +kernel
private theorem c_17_6_13 : rows 6 34 827038 852554 13 2 = true := by decide +kernel
private theorem c_17_6_15 : rows 6 34 827038 852554 15 2 = true := by decide +kernel
private theorem c_17_6_17 : rows 6 34 827038 852554 17 2 = true := by decide +kernel
private theorem c_17_6_19 : rows 6 34 827038 852554 19 2 = true := by decide +kernel
private theorem c_17_6_21 : rows 6 34 827038 852554 21 2 = true := by decide +kernel
private theorem c_17_6_23 : rows 6 34 827038 852554 23 2 = true := by decide +kernel
private theorem c_17_6_25 : rows 6 34 827038 852554 25 2 = true := by decide +kernel
private theorem c_17_6_27 : rows 6 34 827038 852554 27 2 = true := by decide +kernel
private theorem c_17_6_29 : rows 6 34 827038 852554 29 2 = true := by decide +kernel
private theorem c_17_6_31 : rows 6 34 827038 852554 31 2 = true := by decide +kernel
private theorem c_17_6_33 : rows 6 34 827038 852554 33 2 = true := by decide +kernel
private theorem c_17_6_35 : rows 6 34 827038 852554 35 2 = true := by decide +kernel
private theorem c_17_6_37 : rows 6 34 827038 852554 37 2 = true := by decide +kernel
private theorem c_17_6_39 : rows 6 34 827038 852554 39 2 = true := by decide +kernel
private theorem c_17_6_41 : rows 6 34 827038 852554 41 2 = true := by decide +kernel
private theorem c_17_6_43 : rows 6 34 827038 852554 43 2 = true := by decide +kernel
private theorem c_17_6_45 : rows 6 34 827038 852554 45 2 = true := by decide +kernel
private theorem c_17_6_47 : rows 6 34 827038 852554 47 2 = true := by decide +kernel
private theorem c_17_6_49 : rows 6 34 827038 852554 49 2 = true := by decide +kernel
private theorem c_17_6_51 : rows 6 34 827038 852554 51 2 = true := by decide +kernel
private theorem c_17_6_53 : rows 6 34 827038 852554 53 2 = true := by decide +kernel
private theorem c_17_6_55 : rows 6 34 827038 852554 55 2 = true := by decide +kernel
private theorem c_17_6_57 : rows 6 34 827038 852554 57 2 = true := by decide +kernel
private theorem c_17_6_59 : rows 6 34 827038 852554 59 2 = true := by decide +kernel
private theorem c_17_6_61 : rows 6 34 827038 852554 61 2 = true := by decide +kernel
private theorem c_17_6_63 : rows 6 34 827038 852554 63 2 = true := by decide +kernel
private theorem c_17_6_65 : rows 6 34 827038 852554 65 2 = true := by decide +kernel
private theorem c_17_6_67 : rows 6 34 827038 852554 67 2 = true := by decide +kernel
private theorem c_17_6_69 : rows 6 34 827038 852554 69 2 = true := by decide +kernel
private theorem c_17_6_71 : rows 6 34 827038 852554 71 2 = true := by decide +kernel
private theorem c_17_6_73 : rows 6 34 827038 852554 73 2 = true := by decide +kernel
private theorem c_17_6_75 : rows 6 34 827038 852554 75 2 = true := by decide +kernel
private theorem c_17_6_77 : rows 6 34 827038 852554 77 2 = true := by decide +kernel
private theorem c_17_6_79 : rows 6 34 827038 852554 79 2 = true := by decide +kernel
private theorem c_17_6_81 : rows 6 34 827038 852554 81 2 = true := by decide +kernel
private theorem c_17_6_83 : rows 6 34 827038 852554 83 2 = true := by decide +kernel
private theorem c_17_6_85 : rows 6 34 827038 852554 85 2 = true := by decide +kernel
private theorem c_17_6_87 : rows 6 34 827038 852554 87 2 = true := by decide +kernel
private theorem c_17_6_89 : rows 6 34 827038 852554 89 2 = true := by decide +kernel
private theorem c_17_6_91 : rows 6 34 827038 852554 91 2 = true := by decide +kernel
private theorem c_17_6_93 : rows 6 34 827038 852554 93 2 = true := by decide +kernel
private theorem c_17_6_95 : rows 6 34 827038 852554 95 2 = true := by decide +kernel
private theorem c_17_6_97 : rows 6 34 827038 852554 97 2 = true := by decide +kernel
private theorem c_17_6_99 : rows 6 34 827038 852554 99 2 = true := by decide +kernel
private theorem c_17_6_101 : rows 6 34 827038 852554 101 2 = true := by decide +kernel
private theorem c_17_6_103 : rows 6 34 827038 852554 103 2 = true := by decide +kernel
private theorem c_17_6_105 : rows 6 34 827038 852554 105 2 = true := by decide +kernel
private theorem c_17_6_107 : rows 6 34 827038 852554 107 2 = true := by decide +kernel
private theorem c_17_6_109 : rows 6 34 827038 852554 109 2 = true := by decide +kernel
private theorem c_17_6_111 : rows 6 34 827038 852554 111 2 = true := by decide +kernel
private theorem c_17_6_113 : rows 6 34 827038 852554 113 2 = true := by decide +kernel
private theorem c_17_6_115 : rows 6 34 827038 852554 115 2 = true := by decide +kernel
private theorem c_17_6_117 : rows 6 34 827038 852554 117 2 = true := by decide +kernel
private theorem c_17_6_119 : rows 6 34 827038 852554 119 2 = true := by decide +kernel
private theorem c_17_6_121 : rows 6 34 827038 852554 121 2 = true := by decide +kernel
private theorem c_17_6_123 : rows 6 34 827038 852554 123 2 = true := by decide +kernel
private theorem c_17_6_125 : rows 6 34 827038 852554 125 2 = true := by decide +kernel
private theorem c_17_6_127 : rows 6 34 827038 852554 127 2 = true := by decide +kernel
private theorem c_17_6_129 : rows 6 34 827038 852554 129 2 = true := by decide +kernel
private theorem c_17_6_131 : rows 6 34 827038 852554 131 2 = true := by decide +kernel
private theorem c_17_6_133 : rows 6 34 827038 852554 133 2 = true := by decide +kernel
private theorem c_17_6_135 : rows 6 34 827038 852554 135 2 = true := by decide +kernel
private theorem c_17_6_137 : rows 6 34 827038 852554 137 2 = true := by decide +kernel
private theorem c_17_6_139 : rows 6 34 827038 852554 139 2 = true := by decide +kernel
private theorem c_17_6_141 : rows 6 34 827038 852554 141 2 = true := by decide +kernel
private theorem c_17_6_143 : rows 6 34 827038 852554 143 2 = true := by decide +kernel
private theorem c_17_6_145 : rows 6 34 827038 852554 145 2 = true := by decide +kernel
private theorem c_17_6_147 : rows 6 34 827038 852554 147 2 = true := by decide +kernel
private theorem c_17_6_149 : rows 6 34 827038 852554 149 2 = true := by decide +kernel
private theorem c_17_6_151 : rows 6 34 827038 852554 151 2 = true := by decide +kernel
private theorem c_17_6_153 : rows 6 34 827038 852554 153 2 = true := by decide +kernel
private theorem c_17_6_155 : rows 6 34 827038 852554 155 2 = true := by decide +kernel
private theorem c_17_6_157 : rows 6 34 827038 852554 157 2 = true := by decide +kernel
private theorem c_17_6_159 : rows 6 34 827038 852554 159 2 = true := by decide +kernel
private theorem c_17_6_161 : rows 6 34 827038 852554 161 2 = true := by decide +kernel
private theorem c_17_6_163 : rows 6 34 827038 852554 163 2 = true := by decide +kernel
private theorem c_17_6_165 : rows 6 34 827038 852554 165 2 = true := by decide +kernel
private theorem c_17_6_167 : rows 6 34 827038 852554 167 2 = true := by decide +kernel
private theorem c_17_6_169 : rows 6 34 827038 852554 169 2 = true := by decide +kernel
private theorem c_17_6_171 : rows 6 34 827038 852554 171 2 = true := by decide +kernel
private theorem c_17_6_173 : rows 6 34 827038 852554 173 2 = true := by decide +kernel
private theorem c_17_6_175 : rows 6 34 827038 852554 175 2 = true := by decide +kernel
private theorem c_17_6_177 : rows 6 34 827038 852554 177 2 = true := by decide +kernel
private theorem c_17_6_179 : rows 6 34 827038 852554 179 2 = true := by decide +kernel
private theorem c_17_6_181 : rows 6 34 827038 852554 181 2 = true := by decide +kernel
private theorem c_17_6_183 : rows 6 34 827038 852554 183 2 = true := by decide +kernel
private theorem c_17_6_185 : rows 6 34 827038 852554 185 2 = true := by decide +kernel
private theorem c_17_6_187 : rows 6 34 827038 852554 187 2 = true := by decide +kernel
private theorem c_17_6_189 : rows 6 34 827038 852554 189 2 = true := by decide +kernel
private theorem c_17_6_191 : rows 6 34 827038 852554 191 2 = true := by decide +kernel
private theorem c_17_6_193 : rows 6 34 827038 852554 193 2 = true := by decide +kernel
private theorem c_17_6_195 : rows 6 34 827038 852554 195 2 = true := by decide +kernel
private theorem c_17_6_197 : rows 6 34 827038 852554 197 2 = true := by decide +kernel
private theorem c_17_6_199 : rows 6 34 827038 852554 199 2 = true := by decide +kernel
private theorem c_17_6_201 : rows 6 34 827038 852554 201 2 = true := by decide +kernel
private theorem c_17_6_203 : rows 6 34 827038 852554 203 2 = true := by decide +kernel
private theorem c_17_6_205 : rows 6 34 827038 852554 205 2 = true := by decide +kernel
private theorem c_17_6_207 : rows 6 34 827038 852554 207 2 = true := by decide +kernel
private theorem c_17_6_209 : rows 6 34 827038 852554 209 2 = true := by decide +kernel
private theorem c_17_6_211 : rows 6 34 827038 852554 211 2 = true := by decide +kernel
private theorem c_17_6_213 : rows 6 34 827038 852554 213 2 = true := by decide +kernel
private theorem c_17_6_215 : rows 6 34 827038 852554 215 2 = true := by decide +kernel
private theorem c_17_6_217 : rows 6 34 827038 852554 217 2 = true := by decide +kernel
private theorem c_17_6_219 : rows 6 34 827038 852554 219 2 = true := by decide +kernel
private theorem c_17_6_221 : rows 6 34 827038 852554 221 2 = true := by decide +kernel
private theorem c_17_6_223 : rows 6 34 827038 852554 223 2 = true := by decide +kernel
private theorem c_17_6_225 : rows 6 34 827038 852554 225 2 = true := by decide +kernel
private theorem c_17_6_227 : rows 6 34 827038 852554 227 2 = true := by decide +kernel
private theorem c_17_6_229 : rows 6 34 827038 852554 229 2 = true := by decide +kernel
private theorem c_17_6_231 : rows 6 34 827038 852554 231 2 = true := by decide +kernel
private theorem c_17_6_233 : rows 6 34 827038 852554 233 2 = true := by decide +kernel
private theorem c_17_6_235 : rows 6 34 827038 852554 235 2 = true := by decide +kernel
private theorem c_17_6_237 : rows 6 34 827038 852554 237 2 = true := by decide +kernel
private theorem c_17_6_239 : rows 6 34 827038 852554 239 2 = true := by decide +kernel
private theorem c_17_6_241 : rows 6 34 827038 852554 241 2 = true := by decide +kernel
private theorem c_17_6_243 : rows 6 34 827038 852554 243 2 = true := by decide +kernel
private theorem c_17_6_245 : rows 6 34 827038 852554 245 2 = true := by decide +kernel
private theorem c_17_6_247 : rows 6 34 827038 852554 247 2 = true := by decide +kernel
private theorem c_17_6_249 : rows 6 34 827038 852554 249 2 = true := by decide +kernel
private theorem c_17_6_251 : rows 6 34 827038 852554 251 2 = true := by decide +kernel
private theorem c_17_6_253 : rows 6 34 827038 852554 253 2 = true := by decide +kernel
private theorem c_17_6_255 : rows 6 34 827038 852554 255 2 = true := by decide +kernel
private theorem c_17_6_257 : rows 6 34 827038 852554 257 2 = true := by decide +kernel
private theorem c_17_6_259 : rows 6 34 827038 852554 259 2 = true := by decide +kernel
private theorem c_17_6_261 : rows 6 34 827038 852554 261 1 = true := by decide +kernel
private theorem r_17_6 : ∀ d, 1 ≤ d → d < 262 → row 6 34 827038 852554 d = true := by
  intro d h1 h2
  by_cases g0 : d < 3
  · exact rows_sound c_17_6_1 (by omega) (by omega)
  by_cases g1 : d < 5
  · exact rows_sound c_17_6_3 (by omega) (by omega)
  by_cases g2 : d < 7
  · exact rows_sound c_17_6_5 (by omega) (by omega)
  by_cases g3 : d < 9
  · exact rows_sound c_17_6_7 (by omega) (by omega)
  by_cases g4 : d < 11
  · exact rows_sound c_17_6_9 (by omega) (by omega)
  by_cases g5 : d < 13
  · exact rows_sound c_17_6_11 (by omega) (by omega)
  by_cases g6 : d < 15
  · exact rows_sound c_17_6_13 (by omega) (by omega)
  by_cases g7 : d < 17
  · exact rows_sound c_17_6_15 (by omega) (by omega)
  by_cases g8 : d < 19
  · exact rows_sound c_17_6_17 (by omega) (by omega)
  by_cases g9 : d < 21
  · exact rows_sound c_17_6_19 (by omega) (by omega)
  by_cases g10 : d < 23
  · exact rows_sound c_17_6_21 (by omega) (by omega)
  by_cases g11 : d < 25
  · exact rows_sound c_17_6_23 (by omega) (by omega)
  by_cases g12 : d < 27
  · exact rows_sound c_17_6_25 (by omega) (by omega)
  by_cases g13 : d < 29
  · exact rows_sound c_17_6_27 (by omega) (by omega)
  by_cases g14 : d < 31
  · exact rows_sound c_17_6_29 (by omega) (by omega)
  by_cases g15 : d < 33
  · exact rows_sound c_17_6_31 (by omega) (by omega)
  by_cases g16 : d < 35
  · exact rows_sound c_17_6_33 (by omega) (by omega)
  by_cases g17 : d < 37
  · exact rows_sound c_17_6_35 (by omega) (by omega)
  by_cases g18 : d < 39
  · exact rows_sound c_17_6_37 (by omega) (by omega)
  by_cases g19 : d < 41
  · exact rows_sound c_17_6_39 (by omega) (by omega)
  by_cases g20 : d < 43
  · exact rows_sound c_17_6_41 (by omega) (by omega)
  by_cases g21 : d < 45
  · exact rows_sound c_17_6_43 (by omega) (by omega)
  by_cases g22 : d < 47
  · exact rows_sound c_17_6_45 (by omega) (by omega)
  by_cases g23 : d < 49
  · exact rows_sound c_17_6_47 (by omega) (by omega)
  by_cases g24 : d < 51
  · exact rows_sound c_17_6_49 (by omega) (by omega)
  by_cases g25 : d < 53
  · exact rows_sound c_17_6_51 (by omega) (by omega)
  by_cases g26 : d < 55
  · exact rows_sound c_17_6_53 (by omega) (by omega)
  by_cases g27 : d < 57
  · exact rows_sound c_17_6_55 (by omega) (by omega)
  by_cases g28 : d < 59
  · exact rows_sound c_17_6_57 (by omega) (by omega)
  by_cases g29 : d < 61
  · exact rows_sound c_17_6_59 (by omega) (by omega)
  by_cases g30 : d < 63
  · exact rows_sound c_17_6_61 (by omega) (by omega)
  by_cases g31 : d < 65
  · exact rows_sound c_17_6_63 (by omega) (by omega)
  by_cases g32 : d < 67
  · exact rows_sound c_17_6_65 (by omega) (by omega)
  by_cases g33 : d < 69
  · exact rows_sound c_17_6_67 (by omega) (by omega)
  by_cases g34 : d < 71
  · exact rows_sound c_17_6_69 (by omega) (by omega)
  by_cases g35 : d < 73
  · exact rows_sound c_17_6_71 (by omega) (by omega)
  by_cases g36 : d < 75
  · exact rows_sound c_17_6_73 (by omega) (by omega)
  by_cases g37 : d < 77
  · exact rows_sound c_17_6_75 (by omega) (by omega)
  by_cases g38 : d < 79
  · exact rows_sound c_17_6_77 (by omega) (by omega)
  by_cases g39 : d < 81
  · exact rows_sound c_17_6_79 (by omega) (by omega)
  by_cases g40 : d < 83
  · exact rows_sound c_17_6_81 (by omega) (by omega)
  by_cases g41 : d < 85
  · exact rows_sound c_17_6_83 (by omega) (by omega)
  by_cases g42 : d < 87
  · exact rows_sound c_17_6_85 (by omega) (by omega)
  by_cases g43 : d < 89
  · exact rows_sound c_17_6_87 (by omega) (by omega)
  by_cases g44 : d < 91
  · exact rows_sound c_17_6_89 (by omega) (by omega)
  by_cases g45 : d < 93
  · exact rows_sound c_17_6_91 (by omega) (by omega)
  by_cases g46 : d < 95
  · exact rows_sound c_17_6_93 (by omega) (by omega)
  by_cases g47 : d < 97
  · exact rows_sound c_17_6_95 (by omega) (by omega)
  by_cases g48 : d < 99
  · exact rows_sound c_17_6_97 (by omega) (by omega)
  by_cases g49 : d < 101
  · exact rows_sound c_17_6_99 (by omega) (by omega)
  by_cases g50 : d < 103
  · exact rows_sound c_17_6_101 (by omega) (by omega)
  by_cases g51 : d < 105
  · exact rows_sound c_17_6_103 (by omega) (by omega)
  by_cases g52 : d < 107
  · exact rows_sound c_17_6_105 (by omega) (by omega)
  by_cases g53 : d < 109
  · exact rows_sound c_17_6_107 (by omega) (by omega)
  by_cases g54 : d < 111
  · exact rows_sound c_17_6_109 (by omega) (by omega)
  by_cases g55 : d < 113
  · exact rows_sound c_17_6_111 (by omega) (by omega)
  by_cases g56 : d < 115
  · exact rows_sound c_17_6_113 (by omega) (by omega)
  by_cases g57 : d < 117
  · exact rows_sound c_17_6_115 (by omega) (by omega)
  by_cases g58 : d < 119
  · exact rows_sound c_17_6_117 (by omega) (by omega)
  by_cases g59 : d < 121
  · exact rows_sound c_17_6_119 (by omega) (by omega)
  by_cases g60 : d < 123
  · exact rows_sound c_17_6_121 (by omega) (by omega)
  by_cases g61 : d < 125
  · exact rows_sound c_17_6_123 (by omega) (by omega)
  by_cases g62 : d < 127
  · exact rows_sound c_17_6_125 (by omega) (by omega)
  by_cases g63 : d < 129
  · exact rows_sound c_17_6_127 (by omega) (by omega)
  by_cases g64 : d < 131
  · exact rows_sound c_17_6_129 (by omega) (by omega)
  by_cases g65 : d < 133
  · exact rows_sound c_17_6_131 (by omega) (by omega)
  by_cases g66 : d < 135
  · exact rows_sound c_17_6_133 (by omega) (by omega)
  by_cases g67 : d < 137
  · exact rows_sound c_17_6_135 (by omega) (by omega)
  by_cases g68 : d < 139
  · exact rows_sound c_17_6_137 (by omega) (by omega)
  by_cases g69 : d < 141
  · exact rows_sound c_17_6_139 (by omega) (by omega)
  by_cases g70 : d < 143
  · exact rows_sound c_17_6_141 (by omega) (by omega)
  by_cases g71 : d < 145
  · exact rows_sound c_17_6_143 (by omega) (by omega)
  by_cases g72 : d < 147
  · exact rows_sound c_17_6_145 (by omega) (by omega)
  by_cases g73 : d < 149
  · exact rows_sound c_17_6_147 (by omega) (by omega)
  by_cases g74 : d < 151
  · exact rows_sound c_17_6_149 (by omega) (by omega)
  by_cases g75 : d < 153
  · exact rows_sound c_17_6_151 (by omega) (by omega)
  by_cases g76 : d < 155
  · exact rows_sound c_17_6_153 (by omega) (by omega)
  by_cases g77 : d < 157
  · exact rows_sound c_17_6_155 (by omega) (by omega)
  by_cases g78 : d < 159
  · exact rows_sound c_17_6_157 (by omega) (by omega)
  by_cases g79 : d < 161
  · exact rows_sound c_17_6_159 (by omega) (by omega)
  by_cases g80 : d < 163
  · exact rows_sound c_17_6_161 (by omega) (by omega)
  by_cases g81 : d < 165
  · exact rows_sound c_17_6_163 (by omega) (by omega)
  by_cases g82 : d < 167
  · exact rows_sound c_17_6_165 (by omega) (by omega)
  by_cases g83 : d < 169
  · exact rows_sound c_17_6_167 (by omega) (by omega)
  by_cases g84 : d < 171
  · exact rows_sound c_17_6_169 (by omega) (by omega)
  by_cases g85 : d < 173
  · exact rows_sound c_17_6_171 (by omega) (by omega)
  by_cases g86 : d < 175
  · exact rows_sound c_17_6_173 (by omega) (by omega)
  by_cases g87 : d < 177
  · exact rows_sound c_17_6_175 (by omega) (by omega)
  by_cases g88 : d < 179
  · exact rows_sound c_17_6_177 (by omega) (by omega)
  by_cases g89 : d < 181
  · exact rows_sound c_17_6_179 (by omega) (by omega)
  by_cases g90 : d < 183
  · exact rows_sound c_17_6_181 (by omega) (by omega)
  by_cases g91 : d < 185
  · exact rows_sound c_17_6_183 (by omega) (by omega)
  by_cases g92 : d < 187
  · exact rows_sound c_17_6_185 (by omega) (by omega)
  by_cases g93 : d < 189
  · exact rows_sound c_17_6_187 (by omega) (by omega)
  by_cases g94 : d < 191
  · exact rows_sound c_17_6_189 (by omega) (by omega)
  by_cases g95 : d < 193
  · exact rows_sound c_17_6_191 (by omega) (by omega)
  by_cases g96 : d < 195
  · exact rows_sound c_17_6_193 (by omega) (by omega)
  by_cases g97 : d < 197
  · exact rows_sound c_17_6_195 (by omega) (by omega)
  by_cases g98 : d < 199
  · exact rows_sound c_17_6_197 (by omega) (by omega)
  by_cases g99 : d < 201
  · exact rows_sound c_17_6_199 (by omega) (by omega)
  by_cases g100 : d < 203
  · exact rows_sound c_17_6_201 (by omega) (by omega)
  by_cases g101 : d < 205
  · exact rows_sound c_17_6_203 (by omega) (by omega)
  by_cases g102 : d < 207
  · exact rows_sound c_17_6_205 (by omega) (by omega)
  by_cases g103 : d < 209
  · exact rows_sound c_17_6_207 (by omega) (by omega)
  by_cases g104 : d < 211
  · exact rows_sound c_17_6_209 (by omega) (by omega)
  by_cases g105 : d < 213
  · exact rows_sound c_17_6_211 (by omega) (by omega)
  by_cases g106 : d < 215
  · exact rows_sound c_17_6_213 (by omega) (by omega)
  by_cases g107 : d < 217
  · exact rows_sound c_17_6_215 (by omega) (by omega)
  by_cases g108 : d < 219
  · exact rows_sound c_17_6_217 (by omega) (by omega)
  by_cases g109 : d < 221
  · exact rows_sound c_17_6_219 (by omega) (by omega)
  by_cases g110 : d < 223
  · exact rows_sound c_17_6_221 (by omega) (by omega)
  by_cases g111 : d < 225
  · exact rows_sound c_17_6_223 (by omega) (by omega)
  by_cases g112 : d < 227
  · exact rows_sound c_17_6_225 (by omega) (by omega)
  by_cases g113 : d < 229
  · exact rows_sound c_17_6_227 (by omega) (by omega)
  by_cases g114 : d < 231
  · exact rows_sound c_17_6_229 (by omega) (by omega)
  by_cases g115 : d < 233
  · exact rows_sound c_17_6_231 (by omega) (by omega)
  by_cases g116 : d < 235
  · exact rows_sound c_17_6_233 (by omega) (by omega)
  by_cases g117 : d < 237
  · exact rows_sound c_17_6_235 (by omega) (by omega)
  by_cases g118 : d < 239
  · exact rows_sound c_17_6_237 (by omega) (by omega)
  by_cases g119 : d < 241
  · exact rows_sound c_17_6_239 (by omega) (by omega)
  by_cases g120 : d < 243
  · exact rows_sound c_17_6_241 (by omega) (by omega)
  by_cases g121 : d < 245
  · exact rows_sound c_17_6_243 (by omega) (by omega)
  by_cases g122 : d < 247
  · exact rows_sound c_17_6_245 (by omega) (by omega)
  by_cases g123 : d < 249
  · exact rows_sound c_17_6_247 (by omega) (by omega)
  by_cases g124 : d < 251
  · exact rows_sound c_17_6_249 (by omega) (by omega)
  by_cases g125 : d < 253
  · exact rows_sound c_17_6_251 (by omega) (by omega)
  by_cases g126 : d < 255
  · exact rows_sound c_17_6_253 (by omega) (by omega)
  by_cases g127 : d < 257
  · exact rows_sound c_17_6_255 (by omega) (by omega)
  by_cases g128 : d < 259
  · exact rows_sound c_17_6_257 (by omega) (by omega)
  by_cases g129 : d < 261
  · exact rows_sound c_17_6_259 (by omega) (by omega)
  exact rows_sound c_17_6_261 (by omega) (by omega)

private theorem c_17_7_1 : rows 7 34 130368 133808 1 12 = true := by decide +kernel
private theorem c_17_7_13 : rows 7 34 130368 133808 13 12 = true := by decide +kernel
private theorem c_17_7_25 : rows 7 34 130368 133808 25 12 = true := by decide +kernel
private theorem c_17_7_37 : rows 7 34 130368 133808 37 12 = true := by decide +kernel
private theorem c_17_7_49 : rows 7 34 130368 133808 49 12 = true := by decide +kernel
private theorem c_17_7_61 : rows 7 34 130368 133808 61 12 = true := by decide +kernel
private theorem c_17_7_73 : rows 7 34 130368 133808 73 12 = true := by decide +kernel
private theorem c_17_7_85 : rows 7 34 130368 133808 85 2 = true := by decide +kernel
private theorem r_17_7 : ∀ d, 1 ≤ d → d < 87 → row 7 34 130368 133808 d = true := by
  intro d h1 h2
  by_cases g0 : d < 13
  · exact rows_sound c_17_7_1 (by omega) (by omega)
  by_cases g1 : d < 25
  · exact rows_sound c_17_7_13 (by omega) (by omega)
  by_cases g2 : d < 37
  · exact rows_sound c_17_7_25 (by omega) (by omega)
  by_cases g3 : d < 49
  · exact rows_sound c_17_7_37 (by omega) (by omega)
  by_cases g4 : d < 61
  · exact rows_sound c_17_7_49 (by omega) (by omega)
  by_cases g5 : d < 73
  · exact rows_sound c_17_7_61 (by omega) (by omega)
  by_cases g6 : d < 85
  · exact rows_sound c_17_7_73 (by omega) (by omega)
  exact rows_sound c_17_7_85 (by omega) (by omega)

private theorem c_17_8_1 : rows 8 34 32614 33366 1 37 = true := by decide +kernel
private theorem r_17_8 : ∀ d, 1 ≤ d → d < 38 → row 8 34 32614 33366 d = true := by
  intro d h1 h2
  exact rows_sound c_17_8_1 (by omega) (by omega)

private theorem c_17_9_1 : rows 9 34 11101 11329 1 18 = true := by decide +kernel
private theorem r_17_9 : ∀ d, 1 ≤ d → d < 19 → row 9 34 11101 11329 d = true := by
  intro d h1 h2
  exact rows_sound c_17_9_1 (by omega) (by omega)

private theorem c_17_10_1 : rows 10 34 4688 4774 1 10 = true := by decide +kernel
private theorem r_17_10 : ∀ d, 1 ≤ d → d < 11 → row 10 34 4688 4774 d = true := by
  intro d h1 h2
  exact rows_sound c_17_10_1 (by omega) (by omega)

private theorem c_17_11_1 : rows 11 34 2316 2354 1 6 = true := by decide +kernel
private theorem r_17_11 : ∀ d, 1 ≤ d → d < 7 → row 11 34 2316 2354 d = true := by
  intro d h1 h2
  exact rows_sound c_17_11_1 (by omega) (by omega)

private theorem c_17_12_1 : rows 12 34 1287 1306 1 4 = true := by decide +kernel
private theorem r_17_12 : ∀ d, 1 ≤ d → d < 5 → row 12 34 1287 1306 d = true := by
  intro d h1 h2
  exact rows_sound c_17_12_1 (by omega) (by omega)

private theorem c_17_13_1 : rows 13 34 783 794 1 3 = true := by decide +kernel
private theorem r_17_13 : ∀ d, 1 ≤ d → d < 4 → row 13 34 783 794 d = true := by
  intro d h1 h2
  exact rows_sound c_17_13_1 (by omega) (by omega)

private theorem c_17_14_1 : rows 14 34 511 518 1 2 = true := by decide +kernel
private theorem r_17_14 : ∀ d, 1 ≤ d → d < 3 → row 14 34 511 518 d = true := by
  intro d h1 h2
  exact rows_sound c_17_14_1 (by omega) (by omega)

private theorem c_17_15_1 : rows 15 34 353 358 1 1 = true := by decide +kernel
private theorem r_17_15 : ∀ d, 1 ≤ d → d < 2 → row 15 34 353 358 d = true := by
  intro d h1 h2
  exact rows_sound c_17_15_1 (by omega) (by omega)

private theorem c_17_16_1 : rows 16 34 256 259 1 1 = true := by decide +kernel
private theorem r_17_16 : ∀ d, 1 ≤ d → d < 2 → row 16 34 256 259 d = true := by
  intro d h1 h2
  exact rows_sound c_17_16_1 (by omega) (by omega)

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1

open OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro n a d k hn ha hd narrow hk hk16 _ ha2 hd2 _
  dsimp only
  intro hp0 hhi _ h11 hnk _ hpin _
  obtain ⟨hlo, hup⟩ := hpin
  have hkc : k = 17 := by omega
  rcases hkc with rfl
  · have hnc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pair_sound 6 17 827038 852554 262 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_6 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 7 17 130368 133808 87 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_7 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 8 17 32614 33366 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_8 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 9 17 11101 11329 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_9 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 10 17 4688 4774 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_10 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 11 17 2316 2354 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_11 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 12 17 1287 1306 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_12 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 13 17 783 794 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_13 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 14 17 511 518 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_14 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 15 17 353 358 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_15 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11
    · exact pair_sound 16 17 256 259 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_17_16 a d ha hd narrow ha2 hd2 hlo hup hp0 hhi h11

