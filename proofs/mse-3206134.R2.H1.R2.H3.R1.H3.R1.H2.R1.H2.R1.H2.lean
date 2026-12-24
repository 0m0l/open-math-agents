import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band `k = 18` (part H2) of the odd `5`-multiple branch. The leading digit `5` pins the centre
`c = 2 * a + (n - 1) * d` to a short window `[cLo, cHi]` for each pair `(n, k)`; the narrowness
bound then caps the step `d`. A kernel sweep checks every `(a, d)` in that window.
-/

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2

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

private theorem c_18_6_128 : rows 6 36 1781798 1836772 128 2 = true := by decide +kernel
private theorem c_18_6_130 : rows 6 36 1781798 1836772 130 2 = true := by decide +kernel
private theorem c_18_6_132 : rows 6 36 1781798 1836772 132 2 = true := by decide +kernel
private theorem c_18_6_134 : rows 6 36 1781798 1836772 134 2 = true := by decide +kernel
private theorem c_18_6_136 : rows 6 36 1781798 1836772 136 2 = true := by decide +kernel
private theorem c_18_6_138 : rows 6 36 1781798 1836772 138 2 = true := by decide +kernel
private theorem c_18_6_140 : rows 6 36 1781798 1836772 140 2 = true := by decide +kernel
private theorem c_18_6_142 : rows 6 36 1781798 1836772 142 2 = true := by decide +kernel
private theorem c_18_6_144 : rows 6 36 1781798 1836772 144 2 = true := by decide +kernel
private theorem c_18_6_146 : rows 6 36 1781798 1836772 146 2 = true := by decide +kernel
private theorem c_18_6_148 : rows 6 36 1781798 1836772 148 2 = true := by decide +kernel
private theorem c_18_6_150 : rows 6 36 1781798 1836772 150 2 = true := by decide +kernel
private theorem c_18_6_152 : rows 6 36 1781798 1836772 152 2 = true := by decide +kernel
private theorem c_18_6_154 : rows 6 36 1781798 1836772 154 2 = true := by decide +kernel
private theorem c_18_6_156 : rows 6 36 1781798 1836772 156 2 = true := by decide +kernel
private theorem c_18_6_158 : rows 6 36 1781798 1836772 158 2 = true := by decide +kernel
private theorem c_18_6_160 : rows 6 36 1781798 1836772 160 2 = true := by decide +kernel
private theorem c_18_6_162 : rows 6 36 1781798 1836772 162 2 = true := by decide +kernel
private theorem c_18_6_164 : rows 6 36 1781798 1836772 164 2 = true := by decide +kernel
private theorem c_18_6_166 : rows 6 36 1781798 1836772 166 2 = true := by decide +kernel
private theorem c_18_6_168 : rows 6 36 1781798 1836772 168 2 = true := by decide +kernel
private theorem c_18_6_170 : rows 6 36 1781798 1836772 170 2 = true := by decide +kernel
private theorem c_18_6_172 : rows 6 36 1781798 1836772 172 2 = true := by decide +kernel
private theorem c_18_6_174 : rows 6 36 1781798 1836772 174 2 = true := by decide +kernel
private theorem c_18_6_176 : rows 6 36 1781798 1836772 176 2 = true := by decide +kernel
private theorem c_18_6_178 : rows 6 36 1781798 1836772 178 2 = true := by decide +kernel
private theorem c_18_6_180 : rows 6 36 1781798 1836772 180 2 = true := by decide +kernel
private theorem c_18_6_182 : rows 6 36 1781798 1836772 182 2 = true := by decide +kernel
private theorem c_18_6_184 : rows 6 36 1781798 1836772 184 2 = true := by decide +kernel
private theorem c_18_6_186 : rows 6 36 1781798 1836772 186 2 = true := by decide +kernel
private theorem c_18_6_188 : rows 6 36 1781798 1836772 188 2 = true := by decide +kernel
private theorem c_18_6_190 : rows 6 36 1781798 1836772 190 2 = true := by decide +kernel
private theorem c_18_6_192 : rows 6 36 1781798 1836772 192 2 = true := by decide +kernel
private theorem c_18_6_194 : rows 6 36 1781798 1836772 194 2 = true := by decide +kernel
private theorem c_18_6_196 : rows 6 36 1781798 1836772 196 2 = true := by decide +kernel
private theorem c_18_6_198 : rows 6 36 1781798 1836772 198 2 = true := by decide +kernel
private theorem c_18_6_200 : rows 6 36 1781798 1836772 200 2 = true := by decide +kernel
private theorem c_18_6_202 : rows 6 36 1781798 1836772 202 2 = true := by decide +kernel
private theorem c_18_6_204 : rows 6 36 1781798 1836772 204 2 = true := by decide +kernel
private theorem c_18_6_206 : rows 6 36 1781798 1836772 206 2 = true := by decide +kernel
private theorem c_18_6_208 : rows 6 36 1781798 1836772 208 2 = true := by decide +kernel
private theorem c_18_6_210 : rows 6 36 1781798 1836772 210 2 = true := by decide +kernel
private theorem c_18_6_212 : rows 6 36 1781798 1836772 212 2 = true := by decide +kernel
private theorem c_18_6_214 : rows 6 36 1781798 1836772 214 2 = true := by decide +kernel
private theorem c_18_6_216 : rows 6 36 1781798 1836772 216 2 = true := by decide +kernel
private theorem c_18_6_218 : rows 6 36 1781798 1836772 218 2 = true := by decide +kernel
private theorem c_18_6_220 : rows 6 36 1781798 1836772 220 2 = true := by decide +kernel
private theorem c_18_6_222 : rows 6 36 1781798 1836772 222 2 = true := by decide +kernel
private theorem c_18_6_224 : rows 6 36 1781798 1836772 224 2 = true := by decide +kernel
private theorem c_18_6_226 : rows 6 36 1781798 1836772 226 2 = true := by decide +kernel
private theorem c_18_6_228 : rows 6 36 1781798 1836772 228 2 = true := by decide +kernel
private theorem c_18_6_230 : rows 6 36 1781798 1836772 230 2 = true := by decide +kernel
private theorem c_18_6_232 : rows 6 36 1781798 1836772 232 2 = true := by decide +kernel
private theorem c_18_6_234 : rows 6 36 1781798 1836772 234 2 = true := by decide +kernel
private theorem c_18_6_236 : rows 6 36 1781798 1836772 236 2 = true := by decide +kernel
private theorem c_18_6_238 : rows 6 36 1781798 1836772 238 2 = true := by decide +kernel
private theorem c_18_6_240 : rows 6 36 1781798 1836772 240 2 = true := by decide +kernel
private theorem c_18_6_242 : rows 6 36 1781798 1836772 242 2 = true := by decide +kernel
private theorem c_18_6_244 : rows 6 36 1781798 1836772 244 2 = true := by decide +kernel
private theorem c_18_6_246 : rows 6 36 1781798 1836772 246 2 = true := by decide +kernel
private theorem c_18_6_248 : rows 6 36 1781798 1836772 248 2 = true := by decide +kernel
private theorem c_18_6_250 : rows 6 36 1781798 1836772 250 2 = true := by decide +kernel
private theorem c_18_6_252 : rows 6 36 1781798 1836772 252 2 = true := by decide +kernel
private theorem c_18_6_254 : rows 6 36 1781798 1836772 254 2 = true := by decide +kernel
private theorem r_18_6 : ∀ d, 128 ≤ d → d < 256 → row 6 36 1781798 1836772 d = true := by
  intro d h1 h2
  by_cases g0 : d < 130
  · exact rows_sound c_18_6_128 (by omega) (by omega)
  by_cases g1 : d < 132
  · exact rows_sound c_18_6_130 (by omega) (by omega)
  by_cases g2 : d < 134
  · exact rows_sound c_18_6_132 (by omega) (by omega)
  by_cases g3 : d < 136
  · exact rows_sound c_18_6_134 (by omega) (by omega)
  by_cases g4 : d < 138
  · exact rows_sound c_18_6_136 (by omega) (by omega)
  by_cases g5 : d < 140
  · exact rows_sound c_18_6_138 (by omega) (by omega)
  by_cases g6 : d < 142
  · exact rows_sound c_18_6_140 (by omega) (by omega)
  by_cases g7 : d < 144
  · exact rows_sound c_18_6_142 (by omega) (by omega)
  by_cases g8 : d < 146
  · exact rows_sound c_18_6_144 (by omega) (by omega)
  by_cases g9 : d < 148
  · exact rows_sound c_18_6_146 (by omega) (by omega)
  by_cases g10 : d < 150
  · exact rows_sound c_18_6_148 (by omega) (by omega)
  by_cases g11 : d < 152
  · exact rows_sound c_18_6_150 (by omega) (by omega)
  by_cases g12 : d < 154
  · exact rows_sound c_18_6_152 (by omega) (by omega)
  by_cases g13 : d < 156
  · exact rows_sound c_18_6_154 (by omega) (by omega)
  by_cases g14 : d < 158
  · exact rows_sound c_18_6_156 (by omega) (by omega)
  by_cases g15 : d < 160
  · exact rows_sound c_18_6_158 (by omega) (by omega)
  by_cases g16 : d < 162
  · exact rows_sound c_18_6_160 (by omega) (by omega)
  by_cases g17 : d < 164
  · exact rows_sound c_18_6_162 (by omega) (by omega)
  by_cases g18 : d < 166
  · exact rows_sound c_18_6_164 (by omega) (by omega)
  by_cases g19 : d < 168
  · exact rows_sound c_18_6_166 (by omega) (by omega)
  by_cases g20 : d < 170
  · exact rows_sound c_18_6_168 (by omega) (by omega)
  by_cases g21 : d < 172
  · exact rows_sound c_18_6_170 (by omega) (by omega)
  by_cases g22 : d < 174
  · exact rows_sound c_18_6_172 (by omega) (by omega)
  by_cases g23 : d < 176
  · exact rows_sound c_18_6_174 (by omega) (by omega)
  by_cases g24 : d < 178
  · exact rows_sound c_18_6_176 (by omega) (by omega)
  by_cases g25 : d < 180
  · exact rows_sound c_18_6_178 (by omega) (by omega)
  by_cases g26 : d < 182
  · exact rows_sound c_18_6_180 (by omega) (by omega)
  by_cases g27 : d < 184
  · exact rows_sound c_18_6_182 (by omega) (by omega)
  by_cases g28 : d < 186
  · exact rows_sound c_18_6_184 (by omega) (by omega)
  by_cases g29 : d < 188
  · exact rows_sound c_18_6_186 (by omega) (by omega)
  by_cases g30 : d < 190
  · exact rows_sound c_18_6_188 (by omega) (by omega)
  by_cases g31 : d < 192
  · exact rows_sound c_18_6_190 (by omega) (by omega)
  by_cases g32 : d < 194
  · exact rows_sound c_18_6_192 (by omega) (by omega)
  by_cases g33 : d < 196
  · exact rows_sound c_18_6_194 (by omega) (by omega)
  by_cases g34 : d < 198
  · exact rows_sound c_18_6_196 (by omega) (by omega)
  by_cases g35 : d < 200
  · exact rows_sound c_18_6_198 (by omega) (by omega)
  by_cases g36 : d < 202
  · exact rows_sound c_18_6_200 (by omega) (by omega)
  by_cases g37 : d < 204
  · exact rows_sound c_18_6_202 (by omega) (by omega)
  by_cases g38 : d < 206
  · exact rows_sound c_18_6_204 (by omega) (by omega)
  by_cases g39 : d < 208
  · exact rows_sound c_18_6_206 (by omega) (by omega)
  by_cases g40 : d < 210
  · exact rows_sound c_18_6_208 (by omega) (by omega)
  by_cases g41 : d < 212
  · exact rows_sound c_18_6_210 (by omega) (by omega)
  by_cases g42 : d < 214
  · exact rows_sound c_18_6_212 (by omega) (by omega)
  by_cases g43 : d < 216
  · exact rows_sound c_18_6_214 (by omega) (by omega)
  by_cases g44 : d < 218
  · exact rows_sound c_18_6_216 (by omega) (by omega)
  by_cases g45 : d < 220
  · exact rows_sound c_18_6_218 (by omega) (by omega)
  by_cases g46 : d < 222
  · exact rows_sound c_18_6_220 (by omega) (by omega)
  by_cases g47 : d < 224
  · exact rows_sound c_18_6_222 (by omega) (by omega)
  by_cases g48 : d < 226
  · exact rows_sound c_18_6_224 (by omega) (by omega)
  by_cases g49 : d < 228
  · exact rows_sound c_18_6_226 (by omega) (by omega)
  by_cases g50 : d < 230
  · exact rows_sound c_18_6_228 (by omega) (by omega)
  by_cases g51 : d < 232
  · exact rows_sound c_18_6_230 (by omega) (by omega)
  by_cases g52 : d < 234
  · exact rows_sound c_18_6_232 (by omega) (by omega)
  by_cases g53 : d < 236
  · exact rows_sound c_18_6_234 (by omega) (by omega)
  by_cases g54 : d < 238
  · exact rows_sound c_18_6_236 (by omega) (by omega)
  by_cases g55 : d < 240
  · exact rows_sound c_18_6_238 (by omega) (by omega)
  by_cases g56 : d < 242
  · exact rows_sound c_18_6_240 (by omega) (by omega)
  by_cases g57 : d < 244
  · exact rows_sound c_18_6_242 (by omega) (by omega)
  by_cases g58 : d < 246
  · exact rows_sound c_18_6_244 (by omega) (by omega)
  by_cases g59 : d < 248
  · exact rows_sound c_18_6_246 (by omega) (by omega)
  by_cases g60 : d < 250
  · exact rows_sound c_18_6_248 (by omega) (by omega)
  by_cases g61 : d < 252
  · exact rows_sound c_18_6_250 (by omega) (by omega)
  by_cases g62 : d < 254
  · exact rows_sound c_18_6_252 (by omega) (by omega)
  exact rows_sound c_18_6_254 (by omega) (by omega)

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2

open OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n a d k hn ha hd narrow hk hk18 hn6 hdl hdh _ ha2 hd2 _
  dsimp only
  intro hp0 hhi _ h11 hnk _ hpin _
  obtain ⟨hlo, hup⟩ := hpin
  obtain rfl : k = 18 := by omega
  obtain rfl : n = 6 := by omega
  exact pair_sound 6 18 1781798 1836772 384 128 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_6 a d (by omega) (Or.inr hdh) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11

