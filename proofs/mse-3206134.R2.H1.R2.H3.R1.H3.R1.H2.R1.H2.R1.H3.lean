import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band `k = 18` (part H3) of the odd `5`-multiple branch. The leading digit `5` pins the centre
`c = 2 * a + (n - 1) * d` to a short window `[cLo, cHi]` for each pair `(n, k)`; the narrowness
bound then caps the step `d`. A kernel sweep checks every `(a, d)` in that window.
-/

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3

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

private theorem c_18_6_256 : rows 6 36 1781798 1836772 256 2 = true := by decide +kernel
private theorem c_18_6_258 : rows 6 36 1781798 1836772 258 2 = true := by decide +kernel
private theorem c_18_6_260 : rows 6 36 1781798 1836772 260 2 = true := by decide +kernel
private theorem c_18_6_262 : rows 6 36 1781798 1836772 262 2 = true := by decide +kernel
private theorem c_18_6_264 : rows 6 36 1781798 1836772 264 2 = true := by decide +kernel
private theorem c_18_6_266 : rows 6 36 1781798 1836772 266 2 = true := by decide +kernel
private theorem c_18_6_268 : rows 6 36 1781798 1836772 268 2 = true := by decide +kernel
private theorem c_18_6_270 : rows 6 36 1781798 1836772 270 2 = true := by decide +kernel
private theorem c_18_6_272 : rows 6 36 1781798 1836772 272 2 = true := by decide +kernel
private theorem c_18_6_274 : rows 6 36 1781798 1836772 274 2 = true := by decide +kernel
private theorem c_18_6_276 : rows 6 36 1781798 1836772 276 2 = true := by decide +kernel
private theorem c_18_6_278 : rows 6 36 1781798 1836772 278 2 = true := by decide +kernel
private theorem c_18_6_280 : rows 6 36 1781798 1836772 280 2 = true := by decide +kernel
private theorem c_18_6_282 : rows 6 36 1781798 1836772 282 2 = true := by decide +kernel
private theorem c_18_6_284 : rows 6 36 1781798 1836772 284 2 = true := by decide +kernel
private theorem c_18_6_286 : rows 6 36 1781798 1836772 286 2 = true := by decide +kernel
private theorem c_18_6_288 : rows 6 36 1781798 1836772 288 2 = true := by decide +kernel
private theorem c_18_6_290 : rows 6 36 1781798 1836772 290 2 = true := by decide +kernel
private theorem c_18_6_292 : rows 6 36 1781798 1836772 292 2 = true := by decide +kernel
private theorem c_18_6_294 : rows 6 36 1781798 1836772 294 2 = true := by decide +kernel
private theorem c_18_6_296 : rows 6 36 1781798 1836772 296 2 = true := by decide +kernel
private theorem c_18_6_298 : rows 6 36 1781798 1836772 298 2 = true := by decide +kernel
private theorem c_18_6_300 : rows 6 36 1781798 1836772 300 2 = true := by decide +kernel
private theorem c_18_6_302 : rows 6 36 1781798 1836772 302 2 = true := by decide +kernel
private theorem c_18_6_304 : rows 6 36 1781798 1836772 304 2 = true := by decide +kernel
private theorem c_18_6_306 : rows 6 36 1781798 1836772 306 2 = true := by decide +kernel
private theorem c_18_6_308 : rows 6 36 1781798 1836772 308 2 = true := by decide +kernel
private theorem c_18_6_310 : rows 6 36 1781798 1836772 310 2 = true := by decide +kernel
private theorem c_18_6_312 : rows 6 36 1781798 1836772 312 2 = true := by decide +kernel
private theorem c_18_6_314 : rows 6 36 1781798 1836772 314 2 = true := by decide +kernel
private theorem c_18_6_316 : rows 6 36 1781798 1836772 316 2 = true := by decide +kernel
private theorem c_18_6_318 : rows 6 36 1781798 1836772 318 2 = true := by decide +kernel
private theorem c_18_6_320 : rows 6 36 1781798 1836772 320 2 = true := by decide +kernel
private theorem c_18_6_322 : rows 6 36 1781798 1836772 322 2 = true := by decide +kernel
private theorem c_18_6_324 : rows 6 36 1781798 1836772 324 2 = true := by decide +kernel
private theorem c_18_6_326 : rows 6 36 1781798 1836772 326 2 = true := by decide +kernel
private theorem c_18_6_328 : rows 6 36 1781798 1836772 328 2 = true := by decide +kernel
private theorem c_18_6_330 : rows 6 36 1781798 1836772 330 2 = true := by decide +kernel
private theorem c_18_6_332 : rows 6 36 1781798 1836772 332 2 = true := by decide +kernel
private theorem c_18_6_334 : rows 6 36 1781798 1836772 334 2 = true := by decide +kernel
private theorem c_18_6_336 : rows 6 36 1781798 1836772 336 2 = true := by decide +kernel
private theorem c_18_6_338 : rows 6 36 1781798 1836772 338 2 = true := by decide +kernel
private theorem c_18_6_340 : rows 6 36 1781798 1836772 340 2 = true := by decide +kernel
private theorem c_18_6_342 : rows 6 36 1781798 1836772 342 2 = true := by decide +kernel
private theorem c_18_6_344 : rows 6 36 1781798 1836772 344 2 = true := by decide +kernel
private theorem c_18_6_346 : rows 6 36 1781798 1836772 346 2 = true := by decide +kernel
private theorem c_18_6_348 : rows 6 36 1781798 1836772 348 2 = true := by decide +kernel
private theorem c_18_6_350 : rows 6 36 1781798 1836772 350 2 = true := by decide +kernel
private theorem c_18_6_352 : rows 6 36 1781798 1836772 352 2 = true := by decide +kernel
private theorem c_18_6_354 : rows 6 36 1781798 1836772 354 2 = true := by decide +kernel
private theorem c_18_6_356 : rows 6 36 1781798 1836772 356 2 = true := by decide +kernel
private theorem c_18_6_358 : rows 6 36 1781798 1836772 358 2 = true := by decide +kernel
private theorem c_18_6_360 : rows 6 36 1781798 1836772 360 2 = true := by decide +kernel
private theorem c_18_6_362 : rows 6 36 1781798 1836772 362 2 = true := by decide +kernel
private theorem c_18_6_364 : rows 6 36 1781798 1836772 364 2 = true := by decide +kernel
private theorem c_18_6_366 : rows 6 36 1781798 1836772 366 2 = true := by decide +kernel
private theorem c_18_6_368 : rows 6 36 1781798 1836772 368 2 = true := by decide +kernel
private theorem c_18_6_370 : rows 6 36 1781798 1836772 370 2 = true := by decide +kernel
private theorem c_18_6_372 : rows 6 36 1781798 1836772 372 2 = true := by decide +kernel
private theorem c_18_6_374 : rows 6 36 1781798 1836772 374 2 = true := by decide +kernel
private theorem c_18_6_376 : rows 6 36 1781798 1836772 376 2 = true := by decide +kernel
private theorem c_18_6_378 : rows 6 36 1781798 1836772 378 2 = true := by decide +kernel
private theorem c_18_6_380 : rows 6 36 1781798 1836772 380 2 = true := by decide +kernel
private theorem c_18_6_382 : rows 6 36 1781798 1836772 382 2 = true := by decide +kernel
private theorem r_18_6 : ∀ d, 256 ≤ d → d < 384 → row 6 36 1781798 1836772 d = true := by
  intro d h1 h2
  by_cases g0 : d < 258
  · exact rows_sound c_18_6_256 (by omega) (by omega)
  by_cases g1 : d < 260
  · exact rows_sound c_18_6_258 (by omega) (by omega)
  by_cases g2 : d < 262
  · exact rows_sound c_18_6_260 (by omega) (by omega)
  by_cases g3 : d < 264
  · exact rows_sound c_18_6_262 (by omega) (by omega)
  by_cases g4 : d < 266
  · exact rows_sound c_18_6_264 (by omega) (by omega)
  by_cases g5 : d < 268
  · exact rows_sound c_18_6_266 (by omega) (by omega)
  by_cases g6 : d < 270
  · exact rows_sound c_18_6_268 (by omega) (by omega)
  by_cases g7 : d < 272
  · exact rows_sound c_18_6_270 (by omega) (by omega)
  by_cases g8 : d < 274
  · exact rows_sound c_18_6_272 (by omega) (by omega)
  by_cases g9 : d < 276
  · exact rows_sound c_18_6_274 (by omega) (by omega)
  by_cases g10 : d < 278
  · exact rows_sound c_18_6_276 (by omega) (by omega)
  by_cases g11 : d < 280
  · exact rows_sound c_18_6_278 (by omega) (by omega)
  by_cases g12 : d < 282
  · exact rows_sound c_18_6_280 (by omega) (by omega)
  by_cases g13 : d < 284
  · exact rows_sound c_18_6_282 (by omega) (by omega)
  by_cases g14 : d < 286
  · exact rows_sound c_18_6_284 (by omega) (by omega)
  by_cases g15 : d < 288
  · exact rows_sound c_18_6_286 (by omega) (by omega)
  by_cases g16 : d < 290
  · exact rows_sound c_18_6_288 (by omega) (by omega)
  by_cases g17 : d < 292
  · exact rows_sound c_18_6_290 (by omega) (by omega)
  by_cases g18 : d < 294
  · exact rows_sound c_18_6_292 (by omega) (by omega)
  by_cases g19 : d < 296
  · exact rows_sound c_18_6_294 (by omega) (by omega)
  by_cases g20 : d < 298
  · exact rows_sound c_18_6_296 (by omega) (by omega)
  by_cases g21 : d < 300
  · exact rows_sound c_18_6_298 (by omega) (by omega)
  by_cases g22 : d < 302
  · exact rows_sound c_18_6_300 (by omega) (by omega)
  by_cases g23 : d < 304
  · exact rows_sound c_18_6_302 (by omega) (by omega)
  by_cases g24 : d < 306
  · exact rows_sound c_18_6_304 (by omega) (by omega)
  by_cases g25 : d < 308
  · exact rows_sound c_18_6_306 (by omega) (by omega)
  by_cases g26 : d < 310
  · exact rows_sound c_18_6_308 (by omega) (by omega)
  by_cases g27 : d < 312
  · exact rows_sound c_18_6_310 (by omega) (by omega)
  by_cases g28 : d < 314
  · exact rows_sound c_18_6_312 (by omega) (by omega)
  by_cases g29 : d < 316
  · exact rows_sound c_18_6_314 (by omega) (by omega)
  by_cases g30 : d < 318
  · exact rows_sound c_18_6_316 (by omega) (by omega)
  by_cases g31 : d < 320
  · exact rows_sound c_18_6_318 (by omega) (by omega)
  by_cases g32 : d < 322
  · exact rows_sound c_18_6_320 (by omega) (by omega)
  by_cases g33 : d < 324
  · exact rows_sound c_18_6_322 (by omega) (by omega)
  by_cases g34 : d < 326
  · exact rows_sound c_18_6_324 (by omega) (by omega)
  by_cases g35 : d < 328
  · exact rows_sound c_18_6_326 (by omega) (by omega)
  by_cases g36 : d < 330
  · exact rows_sound c_18_6_328 (by omega) (by omega)
  by_cases g37 : d < 332
  · exact rows_sound c_18_6_330 (by omega) (by omega)
  by_cases g38 : d < 334
  · exact rows_sound c_18_6_332 (by omega) (by omega)
  by_cases g39 : d < 336
  · exact rows_sound c_18_6_334 (by omega) (by omega)
  by_cases g40 : d < 338
  · exact rows_sound c_18_6_336 (by omega) (by omega)
  by_cases g41 : d < 340
  · exact rows_sound c_18_6_338 (by omega) (by omega)
  by_cases g42 : d < 342
  · exact rows_sound c_18_6_340 (by omega) (by omega)
  by_cases g43 : d < 344
  · exact rows_sound c_18_6_342 (by omega) (by omega)
  by_cases g44 : d < 346
  · exact rows_sound c_18_6_344 (by omega) (by omega)
  by_cases g45 : d < 348
  · exact rows_sound c_18_6_346 (by omega) (by omega)
  by_cases g46 : d < 350
  · exact rows_sound c_18_6_348 (by omega) (by omega)
  by_cases g47 : d < 352
  · exact rows_sound c_18_6_350 (by omega) (by omega)
  by_cases g48 : d < 354
  · exact rows_sound c_18_6_352 (by omega) (by omega)
  by_cases g49 : d < 356
  · exact rows_sound c_18_6_354 (by omega) (by omega)
  by_cases g50 : d < 358
  · exact rows_sound c_18_6_356 (by omega) (by omega)
  by_cases g51 : d < 360
  · exact rows_sound c_18_6_358 (by omega) (by omega)
  by_cases g52 : d < 362
  · exact rows_sound c_18_6_360 (by omega) (by omega)
  by_cases g53 : d < 364
  · exact rows_sound c_18_6_362 (by omega) (by omega)
  by_cases g54 : d < 366
  · exact rows_sound c_18_6_364 (by omega) (by omega)
  by_cases g55 : d < 368
  · exact rows_sound c_18_6_366 (by omega) (by omega)
  by_cases g56 : d < 370
  · exact rows_sound c_18_6_368 (by omega) (by omega)
  by_cases g57 : d < 372
  · exact rows_sound c_18_6_370 (by omega) (by omega)
  by_cases g58 : d < 374
  · exact rows_sound c_18_6_372 (by omega) (by omega)
  by_cases g59 : d < 376
  · exact rows_sound c_18_6_374 (by omega) (by omega)
  by_cases g60 : d < 378
  · exact rows_sound c_18_6_376 (by omega) (by omega)
  by_cases g61 : d < 380
  · exact rows_sound c_18_6_378 (by omega) (by omega)
  by_cases g62 : d < 382
  · exact rows_sound c_18_6_380 (by omega) (by omega)
  exact rows_sound c_18_6_382 (by omega) (by omega)

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3

open OMA.P_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro n a d k hn ha hd narrow hk hk18 hn6 hdl _ ha2 hd2 _
  dsimp only
  intro hp0 hhi _ h11 hnk _ hpin _
  obtain ⟨hlo, hup⟩ := hpin
  obtain rfl : k = 18 := by omega
  obtain rfl : n = 6 := by omega
  exact pair_sound 6 18 1781798 1836772 384 256 384 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r_18_6 a d (by omega) (Or.inl (by norm_num)) ha hd narrow ha2 hd2 hlo hup hp0 hhi h11

