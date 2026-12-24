import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open Finset OMA.S_mse_3206134

def pr : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, d => pr k a d * (a + k * d)

theorem pr_eq (n a d : ℕ) : pr n a d = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih]; rfl

theorem pr_mono (n d : ℕ) {a b : ℕ} (h : a ≤ b) : pr n a d ≤ pr n b d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.mul_le_mul ih (Nat.add_le_add_right h _)

theorem pow_le_pr (n a d : ℕ) : a ^ n ≤ pr n a d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right _ _)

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

/-- First terms `r + 5 * i` in `[s, e)`, only when the last digit can be `c`. -/
def resb (g : ℕ → ℕ) (n L c s e r : ℕ) : Bool :=
  cond (Nat.beq (r ^ n % 5) (c % 5))
    (allb (fun i => tst (g (Nat.add r (Nat.mul 5 i))) (10 ^ (L - 2)) L) ((s + 4 - r) / 5)
      ((e + 4 - r) / 5 - (s + 4 - r) / 5)) true

/-- Certificate for the products with `L` digits and leading digit `c`. -/
def cell (g : ℕ → ℕ) (n d L c s e : ℕ) : Bool :=
  ((Nat.ble s 1 || Nat.ble (g (s - 1) + 1) (c * 10 ^ (L - 1))) &&
    (Nat.ble ((c + 1) * 10 ^ (L - 1)) (g e) || Nat.ble (((n - 1) * d - 1) ^ 2 + 1) (4 * e))) &&
  ((resb g n L c s e 1 && resb g n L c s e 2) && (resb g n L c s e 3 && resb g n L c s e 4))

theorem resb_sound {g : ℕ → ℕ} {n L c s e a : ℕ} (hL8 : 8 ≤ L) (hr : a ^ n % 5 = c % 5)
    (hs : s ≤ a) (he : a < e) (hlen : (Nat.digits 10 (g a)).length = L)
    (hpal : IsPalindrome (g a)) : resb g n L c s e (a % 5) = false := by
  rw [Nat.pow_mod] at hr
  have hb : Nat.beq ((a % 5) ^ n % 5) (c % 5) = true := Nat.beq_eq.mpr hr
  rw [resb, hb, cond_true]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have h := allb_sound (i := a / 5) _ hc (by omega) (by omega)
  have ha : Nat.add (a % 5) (Nat.mul 5 (a / 5)) = a := Nat.mod_add_div a 5
  beta_reduce at h
  rw [ha, tst_false hL8 hpal hlen] at h
  exact Bool.false_ne_true h

theorem cell_sound {g : ℕ → ℕ} {n d L c s e a : ℕ} (hg : ∀ a, g a = pr n a d)
    (h : cell g n d L c s e = true) (hL8 : 8 ≤ L) (ha : 1 ≤ a) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2) (hr : a ^ n % 5 = c % 5)
    (hlo : c * 10 ^ (L - 1) ≤ pr n a d) (hhi : pr n a d < (c + 1) * 10 ^ (L - 1))
    (hlen : (Nat.digits 10 (pr n a d)).length = L) : ¬ IsPalindrome (pr n a d) := by
  intro hpal
  rw [cell, hg, hg] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨r1, r2⟩, r3, r4⟩ := h
  have hs : s ≤ a := by
    by_contra hc
    rcases h1 with h1 | h1
    · have h1 := Nat.le_of_ble_eq_true h1
      omega
    · have h1 := Nat.le_of_ble_eq_true h1
      have := pr_mono n d (show a ≤ s - 1 by omega)
      omega
  have he : a < e := by
    by_contra hc
    rcases h2 with h2 | h2
    · have h2 := Nat.le_of_ble_eq_true h2
      have := pr_mono n d (show e ≤ a by omega)
      omega
    · have h2 := Nat.le_of_ble_eq_true h2
      omega
  rw [← hg] at hlen hpal
  have h0 := resb_sound hL8 hr hs he hlen hpal
  have h5 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 <;> rw [h5] at h0
  · exact Bool.false_ne_true (h0.symm.trans r1)
  · exact Bool.false_ne_true (h0.symm.trans r2)
  · exact Bool.false_ne_true (h0.symm.trans r3)
  · exact Bool.false_ne_true (h0.symm.trans r4)

/-- One step `d`: the cells `(L, c)` read their bounds from the base `S * T` digits of `w`. -/
def rowb (g : ℕ → ℕ) (n S T d : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (L, c) :: t, w =>
    cell g n d L c (w % S + 1) (w % S + 1 + w / S % T) &&
      rowb g n S T d t (w / S / T)

theorem rowb_sound {g : ℕ → ℕ} {n S T d : ℕ} : ∀ (cl : List (ℕ × ℕ)) (w : ℕ), rowb g n S T d cl w = true →
    ∀ L c, (L, c) ∈ cl → ∃ s e, cell g n d L c s e = true
  | [], _, _, _, _, hm => absurd hm List.not_mem_nil
  | (L', c') :: t, w, h, L, c, hm => by
    rw [rowb, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact ⟨_, _, h.1⟩
    · exact rowb_sound t _ h.2 L c hm

/-- The steps `d0, d0 + 10, ...`. -/
def run (g : ℕ → ℕ → ℕ) (n S T : ℕ) (cl : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | d0, (d, w) :: t => Nat.beq d d0 && (rowb (g d) n S T d cl w && run g n S T cl (d + 10) t)

theorem run_sound {g : ℕ → ℕ → ℕ} {n S T : ℕ} {cl : List (ℕ × ℕ)} :
    ∀ (C : List (ℕ × ℕ)) (d0 k : ℕ), run g n S T cl d0 C = true → k < C.length →
      ∃ S T w, rowb (g (d0 + 10 * k)) n S T (d0 + 10 * k) cl w = true
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (d, w) :: t, d0, k, h, hk => by
    rw [run, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨e1, h3, h4⟩ := h
    have e1 := Nat.eq_of_beq_eq_true e1
    subst e1
    cases k with
    | zero => exact ⟨S, T, w, h3⟩
    | succ k =>
      rw [List.length_cons] at hk
      rw [show d + 10 * (k + 1) = d + 10 + 10 * k by omega]
      exact run_sound t (d + 10) k h4 (by omega)

/-- `cl` has every pair (digit count, leading digit) that the residues modulo five permit. -/
def Cov (n E D : ℕ) (cl : List (ℕ × ℕ)) : Prop :=
  ∀ i < D, ∀ c ∈ [2, 4, 6, 8], ∀ r ∈ [1, 2, 3, 4], r ^ n % 5 = c % 5 → (E + 1 + i, c) ∈ cl

theorem fin_sound {g : ℕ → ℕ → ℕ} {n E D a d S T w : ℕ} {cl : List (ℕ × ℕ)}
    (hg : ∀ d a, g d a = pr n a d) (hcov : Cov n E D cl) (h : rowb (g d) n S T d cl w = true)
    (hE : 8 ≤ E) (hn : 2 ≤ n) (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2)
    (h1 : 10 ^ E ≤ pr n a d) (h2 : pr n a d < 10 ^ (E + D)) : ¬ IsPalindrome (pr n a d) := by
  intro hpal
  have hP : 0 < pr n a d := lt_of_lt_of_le (by positivity) h1
  have hp2 : pr n a d % 2 = 0 := by
    rw [pr_eq]; exact OMA.R_mse_3206134_R1_H2_R1.prod_even_of_odd_step hn (by omega)
  have hp5 : pr n a d % 5 = a ^ n % 5 := by
    rw [pr_eq]; exact OMA.R_mse_3206134_R1_H2_R1.prod_mod_five n a d (by omega)
  have hc := OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1.last_digit_cases ha5 hp2 hp5
  have hlead := OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1.leading_eq_last hP hpal
  have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (pr n a d) (k := E + D)).2 h2
  have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (pr n a d) (k := E)).2 h1
  generalize hL : (Nat.digits 10 (pr n a d)).length = L at hlead u1 u2
  generalize hcc : pr n a d % 10 = c at hc hlead
  have hr : a ^ n % 5 = c % 5 := by omega
  have hmem : (L, c) ∈ cl := by
    have h5 := hcov (L - E - 1) (by omega) c (by simpa using hc) (a % 5)
      (by have : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
          simpa using this) (by rw [← Nat.pow_mod]; exact hr)
    rwa [show E + 1 + (L - E - 1) = L by omega] at h5
  obtain ⟨s, e, hcell⟩ := rowb_sound cl w h L c hmem
  have hlo : c * 10 ^ (L - 1) ≤ pr n a d := by
    rw [← hlead]; exact Nat.div_mul_le_self _ _
  have hhi : pr n a d < (c + 1) * 10 ^ (L - 1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  exact cell_sound (hg d) hcell (by omega) ha ha5 hw hr hlo hhi hL hpal

theorem pr_mono_d (n a : ℕ) {d e : ℕ} (h : d ≤ e) : pr n a d ≤ pr n a e := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.mul_le_mul ih (Nat.add_le_add_left (Nat.mul_le_mul_left n h) a)

theorem pr_mono_n {m n : ℕ} (a d : ℕ) (ha : 1 ≤ a) (h : m ≤ n) : pr m a d ≤ pr n a d := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem step_lt {n a d e B : ℕ} (ha : 1 ≤ a) (hB : B ≤ pr n 1 e) (h : pr n a d < B) : d < e := by
  by_contra hc
  have h1 := (pr_mono_d n 1 (not_lt.mp hc)).trans (pr_mono n d ha)
  omega

def g7 (d a : ℕ) : ℕ := ((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))

theorem e7 (d a : ℕ) : g7 d a = pr 7 a d := by
  change _ = (((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl7 : List (ℕ × ℕ) := [(34, 2), (34, 4), (34, 6), (34, 8)]

theorem cov7 : Cov 7 33 1 cl7 := by
  unfold Cov cl7
  decide +kernel

private def c7_0 : run g7 7 4096 256 cl7 5 [
(5,0xd2000d2000d2000d2),(15,0x7bc007bc007bc007bc)] = true := by
  decide +kernel

private def c7_1 : run g7 7 65536 4096 cl7 25 [
(25,0x15ae00015ae00015ae00015ae),(35,0x2aa80002aa80002aa80002aa8),(45,0x46aa00046aa00046aa00046aa),(55,0x69b400069b400069b400069b4),
(65,0x93c600093c600093c600093c6),(75,0xc4e0000c4e0000c4e0000c4e0),(85,0xfd02000fd0275ff5a3d52de63)] = true := by
  decide +kernel

private def c7_2 : run g7 7 1048576 65536 cl7 95 [
(95,0x49f10f3105d21043a07fd0f5850d520de45),(105,0x49f10f1305d11041d07fd0f5670d520de27),(115,0x49f10ef505d1103ff07fe0f5490d520de09),(125,0x49e10ed805d1103e107fe0f52b0d520ddeb),
(135,0x49e10eba05d1103c307fd0f50e0d520ddcd),(145,0x49f10e9c05d1103a507fd0f4f00d520ddaf),(155,0x49f10e7e05d21038707fd0f4d20d530dd91)] = true := by
  decide +kernel

private def c7_3 : run g7 7 1048576 65536 cl7 165 [
(165,0x49f10e6005d21036907fd0f4b40d530dd73),(175,0x49f10e4205d21034b07fd0f4960d520dd56),(185,0x49f10e2405d21032d07fd0f4780d520dd38),(195,0x49f10e0605d21030f07fd0f45a0d520dd1a),
(205,0x49f10de805d2102f107fd0f43c0d520dcfc),(215,0x49f10dca05d1102d407fe0f41e0d520dcde),(225,0x49e10dad05d1102b607fd0f4010d520dcc0)] = true := by
  decide +kernel

private def c7_4 : run g7 7 1048576 65536 cl7 235 [
(235,0x49f10d8f05d11029807fd0f3e30d530dca2),(245,0x49f10d7105d21027a07fd0f3c50d520dc85),(255,0x49f10d5305d21025c07fd0f3a70d520dc67),(265,0x49f10d3505d21023e07fd0f3890d520dc49),
(275,0x49f10d1705d21022007fd0f36b0d520dc2b),(285,0x49f10cf905d11020307fd0f34e0d520dc0d),(295,0x49e10cdc05d1101e507fd0f3300d520dbf0)] = true := by
  decide +kernel

private def c7_5 : run g7 7 1048576 65536 cl7 305 [
(305,0x49f10cbe05d2101c707fd0f3120d520dbd2),(315,0x49f10ca005d2101a907fd0f2f40d520dbb4),(325,0x49f10c8205d21018b07fd0f2d60d520db96),(335,0x49f10c6405d11016e07fd0f2b90d520db78),
(345,0x49f10c4605d11015007fd0f29b0d520db5b),(355,0x49e10c2905d21013207fd0f27d0d520db3d),(365,0x49f10c0b05d21011407fd0f25f0d520db1f)] = true := by
  decide +kernel

private def c7_6 : run g7 7 1048576 65536 cl7 375 [
(375,0x49f10bed05d2100f607fd0f2410d520db01),(385,0x49f10bcf05d1100d907fd0f2240d520dae4),(395,0x49e10bb205d1100bb07fd0f2060d520dac6),(405,0x49f10b9405d21009d07fd0f1e80d520daa8),
(415,0x49f10b7605d21007f07fd0f1ca0d510da8b),(425,0x49f10b5805d11006207fd0f1ad0d520da6d),(435,0x49f10b3a05d11004407fd0f18f0d520da4f)] = true := by
  decide +kernel

private def c7_7 : run g7 7 1048576 65536 cl7 445 [
(445,0x49f10b1d05d21002607fd0f1710d520da31),(455,0x49f10aff05d21000807fc0f1540d520da14),(465,0x49f10ae105d10ffeb07fd0f1360d520d9f6),(475,0x49e10ac405d10ffcd07fd0f1180d520d9d8),
(485,0x49f10aa605d20ffaf07fd0f0fa0d520d9bb),(495,0x49f10a8805d10ff9207fd0f0dd0d520d99d),(505,0x49f10a6a05d10ff7407fd0f0bf0d520d97f)] = true := by
  decide +kernel

private def c7_8 : run g7 7 1048576 65536 cl7 515 [
(515,0x49e10a4d05d20ff5607fd0f0a10d520d962),(525,0x49f10a2f05d20ff3807fd0f0840d520d944),(535,0x49f10a1105d10ff1b07fd0f0660d510d927),(545,0x49e109f405d20fefd07fd0f0480d520d909),
(555,0x49f109d605d20fedf07fd0f02b0d520d8eb),(565,0x49f109b805d10fec207fd0f00d0d510d8ce),(575,0x49e1099b05d20fea407fd0efef0d520d8b0)] = true := by
  decide +kernel

private def c7_9 : run g7 7 1048576 65536 cl7 585 [
(585,0x49f1097d05d20fe8607fd0efd20d510d893),(595,0x49f1095f05d10fe6907fd0efb40d510d875),(605,0x49e1094205d20fe4b07fc0ef970d520d857),(615,0x49f1092405d10fe2e07fd0ef790d510d83a),
(625,0x49f1090605d10fe1007fd0ef5b0d520d81c),(635,0x49e108e905d20fdf207fd0ef3e0d510d7ff),(645,0x49f108cb05d10fdd507fd0ef200d520d7e1)] = true := by
  decide +kernel

private def c7_10 : run g7 7 1048576 65536 cl7 655 [
(655,0x49f108ad05d10fdb707fc0ef030d510d7c4),(665,0x49e1089005d20fd9907fd0eee50d510d7a6),(675,0x49f1087205d10fd7c07fd0eec70d520d788),(685,0x49e1085505d20fd5e07fd0eeaa0d510d76b),
(695,0x49f1083705d10fd4107fd0ee8c0d520d74d),(705,0x49f1081905d10fd2307fc0ee6f0d510d730),(715,0x49e107fc05d20fd0507fd0ee510d520d712)] = true := by
  decide +kernel

private def c7_11 : run g7 7 1048576 65536 cl7 725 [
(725,0x49f107de05d10fce807fc0ee340d510d6f5),(735,0x49e107c105d20fcca07fd0ee160d520d6d7),(745,0x49f107a305d10fcad07fc0edf90d510d6ba),(755,0x49f1078505d20fc8f07fd0eddb0d520d69c),
(765,0x49e1076805d10fc7207fc0edbe0d510d67f),(775,0x49f1074a05d10fc5407fd0eda00d510d662),(785,0x49e1072d05d10fc3707fc0ed830d510d644)] = true := by
  decide +kernel

private def c7_12 : run g7 7 1048576 65536 cl7 795 [
(795,0x49f1070f05d10fc1907fd0ed650d510d627),(805,0x49e106f205d10fbfc07fc0ed480d510d609),(815,0x49f106d405d10fbde07fd0ed2a0d510d5ec),(825,0x49e106b705d10fbc107fc0ed0d0d510d5ce),
(835,0x49f1069905d10fba307fd0ecef0d510d5b1),(845,0x49e1067c05d10fb8607fc0ecd20d500d594),(855,0x49f1065e05d10fb6807fd0ecb40d510d576)] = true := by
  decide +kernel

private def c7_13 : run g7 7 1048576 65536 cl7 865 [
(865,0x49e1064105d10fb4b07fc0ec970d500d559),(875,0x49f1062305d10fb2d07fd0ec790d510d53b),(885,0x49e1060605d10fb1007fc0ec5c0d510d51e),(895,0x49f105e805d10faf207fd0ec3e0d500d501),
(905,0x49e105cb05d10fad507fc0ec210d510d4e3),(915,0x49f105ad05d10fab707fc0ec040d500d4c6),(925,0x49e1059005d10fa9a07fc0ebe60d510d4a8)] = true := by
  decide +kernel

private def c7_14 : run g7 7 1048576 65536 cl7 935 [
(935,0x49f1057205d10fa7c07fc0ebc90d510d48b),(945,0x49e1055505d10fa5f07fd0ebab0d500d46e),(955,0x49f1053705d20fa4107fc0eb8e0d510d450),(965,0x49e1051a05d10fa2407fc0eb710d510d433),
(975,0x49f104fc05d10fa0707fc0eb530d500d416),(985,0x49e104df05d10f9e907fc0eb360d510d3f8),(995,0x49f104c105d10f9cc07fd0eb180d500d3db)] = true := by
  decide +kernel

private def c7_15 : run g7 7 1048576 65536 cl7 1005 [
(1005,0x49e104a405d10f9ae07fc0eafb0d500d3be),(1015,0x49e1048705d10f99107fc0eade0d500d3a1),(1025,0x49f1046905d10f97407fc0eac00d500d383),(1035,0x49e1044c05d10f95607fc0eaa30d500d366),
(1045,0x49f1042e05d10f93907fc0ea860d500d349),(1055,0x49e1041105d10f91b07fc0ea680d510d32b),(1065,0x49e103f405d10f8fe07fc0ea4b0d500d30e)] = true := by
  decide +kernel

private def c7_16 : run g7 7 1048576 65536 cl7 1075 [
(1075,0x49f103d605d10f8e107fc0ea2e0d500d2f1),(1085,0x49e103b905d10f8c307fc0ea100d500d2d4),(1095,0x49f1039b05d10f8a607fc0e9f30d500d2b6),(1105,0x49e1037e05d10f88907fc0e9d60d500d299),
(1115,0x49e1036105d10f86b07fc0e9b80d500d27c),(1125,0x49f1034305d10f84e07fc0e99b0d500d25f),(1135,0x49e1032605d10f83107fc0e97e0d4f0d242)] = true := by
  decide +kernel

private def c7_17 : run g7 7 1048576 65536 cl7 1145 [
(1145,0x49e1030905d10f81307fb0e9610d500d224),(1155,0x49f102eb05d10f7f607fc0e9430d500d207),(1165,0x49e102ce05d10f7d907fc0e9260d500d1ea),(1175,0x49e102b105d10f7bb07fc0e9090d4f0d1cd),
(1185,0x49f1029305d10f79e07fc0e8eb0d4f0d1b0),(1195,0x49e1027605d10f78107fc0e8ce0d500d192),(1205,0x49e1025905d00f76407fc0e8b10d500d175)] = true := by
  decide +kernel

private def c7_18 : run g7 7 1048576 65536 cl7 1215 [
(1215,0x49f1023b05d10f74607fb0e8940d500d158),(1225,0x49e1021e05d10f72907fb0e8770d4f0d13b),(1235,0x49e1020105d00f70c07fc0e8590d4f0d11e),(1245,0x49e101e405d00f6ef07fc0e83c0d4f0d101),
(1255,0x49e101c605d10f6d107fb0e81f0d4f0d0e4),(1265,0x49e101a905d10f6b407fb0e8020d4f0d0c7),(1275,0x49e1018c05d00f69707fb0e7e50d4f0d0a9)] = true := by
  decide +kernel

private def c7_19 : run g7 7 1048576 65536 cl7 1285 [
(1285,0x49f1016e05d00f67a07fc0e7c70d4f0d08c),(1295,0x49e1015105d10f65c07fc0e7aa0d4f0d06f),(1305,0x49e1013405d10f63f07fb0e78d0d4f0d052),(1315,0x49e1011705d00f62207fb0e7700d4f0d035),
(1325,0x49e100f905d00f60507fb0e7530d4f0d018),(1335,0x49e100dc05d10f5e707fc0e7350d4f0cffb),(1345,0x49e100bf05d10f5ca07fc0e7180d4e0cfde)] = true := by
  decide +kernel

private def c7_20 : run g7 7 1048576 65536 cl7 1355 [
(1355,0x49e100a205d10f5ad07fb0e6fb0d4e0cfc1),(1365,0x49e1008505d00f59007fb0e6de0d4e0cfa4),(1375,0x49e1006705d00f57307fb0e6c10d4e0cf87),(1385,0x49e1004a05d00f55607fb0e6a40d4e0cf6a),
(1395,0x49e1002d05d10f53807fb0e6870d4e0cf4d),(1405,0x49e1001005d10f51b07fb0e66a0d4e0cf30)] = true := by
  decide +kernel

private def c7_21 : run g7 7 65536 4096 cl7 1415 [
(1415,0x49dfff35d0f4fe7fce64cd4ecf13),(1425,0x49effd55d0f4e17fbe62fd4ecef6),(1435,0x49effb85d0f4c47fbe612d4eced9),(1445,0x49eff9b5d0f4a77fbe5f5d4ecebc),
(1455,0x49eff7e5d0f48a7fbe5d8d4ece9f),(1465,0x49eff615d1f46c7fbe5bbd4ece82),(1475,0x49eff435d1f44f7fbe59ed4ece65)] = true := by
  decide +kernel

private def c7_22 : run g7 7 65536 4096 cl7 1485 [
(1485,0x49eff265d0f4327fbe581d4ece48),(1495,0x49eff095d0f4157fbe564d4ece2b),(1505,0x49efeec5d0f3f87fbe547d4ece0e),(1515,0x49efecf5d0f3db7fbe52ad4ecdf1),
(1525,0x49efeb25d0f3be7fbe50dd4ecdd4),(1535,0x49dfe955d0f3a17fae4f0d4ecdb7),(1545,0x49dfe785d0f3847fae4d3d4ecd9a)] = true := by
  decide +kernel

private def c7_23 : run g7 7 65536 4096 cl7 1555 [
(1555,0x49efe5a5d0f3677fae4b6d4ecd7d),(1565,0x49efe3d5d1f3497fae499d4ecd60),(1575,0x49efe205d0f32c7fae47cd4ecd43),(1585,0x49efe035d0f30f7fae45fd4ecd26),
(1595,0x49efde65d0f2f27fae442d4dcd0a),(1605,0x49efdc95d0f2d57fae425d4dcced),(1615,0x49efdac5d0f2b87fae408d4dccd0)] = true := by
  decide +kernel

private def c7_24 : run g7 7 65536 4096 cl7 1625 [
(1625,0x49dfd8f5d0f29b7fae3ebd4dccb3),(1635,0x49dfd725d0f27e7fae3ced4dcc96),(1645,0x49dfd555d0f2617fae3b1d4dcc79),(1655,0x49dfd385d0f2447fae394d4dcc5c),
(1665,0x49dfd1b5d0f2277fae377d4ccc40),(1675,0x49dfcfe5d0f20a7fae35ad4ccc23),(1685,0x49dfce15d0f1ed7fae33dd4dcc06)] = true := by
  decide +kernel

private def c7_25 : run g7 7 65536 4096 cl7 1695 [
(1695,0x49dfcc45d0f1d07fae320d4dcbe9),(1705,0x49efca65d0f1b37fae303d4dcbcc),(1715,0x49efc895d0f1967fae2e6d4dcbaf),(1725,0x49efc6c5d0f1797fae2c9d4ccb93),
(1735,0x49efc4f5d0f15c7fbe2acd4ccb76),(1745,0x49efc325d0f13f7fbe28fd4ccb59),(1755,0x49efc155d0f1227fae273d4ccb3c)] = true := by
  decide +kernel

private def c7_26 : run g7 7 65536 4096 cl7 1765 [
(1765,0x49efbf85d0f1057fae256d4ccb20),(1775,0x49efbdb5d0f0e87fae239d4ccb03),(1785,0x49dfbbf5d0f0cb7fae21cd4ccae6),(1795,0x49dfba25cff0af7fae1ffd4ccac9),
(1805,0x49dfb855cff0927fae1e2d4bcaad),(1815,0x49dfb685cff0757fae1c5d4cca90),(1825,0x49dfb4b5cff0587f9e1a9d4cca73)] = true := by
  decide +kernel

private def c7_27 : run g7 7 65536 4096 cl7 1835 [
(1835,0x49dfb2e5cff03b7f9e18cd4cca56),(1845,0x49dfb115cff01e7fae16fd4bca3a),(1855,0x49dfaf45d0f0017fae152d4bca1d),(1865,0x49dfad75d0efe47fae135d4cca00),
(1875,0x49dfaba5d0efc77fae118d4bc9e4),(1885,0x49dfa9d5d0efaa7f9e0fcd4bc9c7),(1895,0x49dfa805cfef8e7f9e0dfd4bc9aa)] = true := by
  decide +kernel

private def c7_28 : run g7 7 65536 4096 cl7 1905 [
(1905,0x49dfa635cfef717fae0c2d4bc98e),(1915,0x49dfa465cfef547fae0a5d4bc971),(1925,0x49efa295cfef377fae088d4bc954),(1935,0x49dfa0d5cfef1a7f9e06cd4ac938),
(1945,0x49df9f05d0eefd7f9e04fd4bc91b),(1955,0x49df9d35cfeee17f9e032d4bc8fe),(1965,0x49df9b65cfeec47fae015d4ac8e2)] = true := by
  decide +kernel

private def c7_29 : run g7 7 65536 4096 cl7 1975 [
(1975,0x49df9995cfeea77f9dff9d4bc8c5),(1985,0x49df97c5cfee8a7f9dfdcd4bc8a8),(1995,0x49df95f5cfee6d7f9dfbfd4ac88c),(2005,0x49df9425cfee507fadfa2d4bc86f),
(2015,0x49df9265cfee347f9df86d4ac853),(2025,0x49df9095cfee177f9df69d4ac836),(2035,0x49df8ec5cfedfa7f9df4cd4bc819)] = true := by
  decide +kernel

private def c7_30 : run g7 7 65536 4096 cl7 2045 [
(2045,0x49df8cf5cfeddd7f9df30d4ac7fd),(2055,0x49df8b25ceedc17f9df13d4ac7e0),(2065,0x49df8955cfeda47f9def6d4ac7c4),(2075,0x49cf8795cfed877f9ded9d4ac7a7),
(2085,0x49df85c5cfed6a7f9debdd49c78b),(2095,0x49df83f5cfed4d7f9dea0d4ac76e),(2105,0x49df8225cfed317f9de83d49c752)] = true := by
  decide +kernel

private def c7_31 : run g7 7 65536 4096 cl7 2115 [
(2115,0x49df8055cfed147f8de67d4ac735),(2125,0x49cf7e95cfecf77f9de4ad49c719),(2135,0x49df7cc5ceecdb7f9de2dd49c6fc),(2145,0x49df7af5ceecbe7f8de11d49c6e0),
(2155,0x49df7925cfeca17f9ddf4d49c6c3),(2165,0x49cf7765cfec847f8ddd8d49c6a7),(2175,0x49cf7595ceec687f8ddbbd49c68a)] = true := by
  decide +kernel

private def c7_32 : run g7 7 65536 4096 cl7 2185 [
(2185,0x49df73c5cfec4b7f9dd9ed48c66e),(2195,0x49df71f5cfec2e7f8dd82d49c651),(2205,0x49cf7035ceec127f8dd65d48c635),(2215,0x49cf6e65ceebf57f8dd49d49c618),
(2225,0x49df6c95cfebd87f8dd2cd48c5fc),(2235,0x49df6ac5ceebbc7f8dd0fd49c5df),(2245,0x49cf6905ceeb9f7f8dcf3d48c5c3)] = true := by
  decide +kernel

private def c7_33 : run g7 7 65536 4096 cl7 2255 [
(2255,0x49cf6735cfeb827f8dcd6d48c5a7),(2265,0x49df6565ceeb667f8dcbad48c58a),(2275,0x49cf63a5ceeb497f8dc9dd48c56e),(2285,0x49cf61d5cfeb2c7f7dc81d48c551),
(2295,0x49df6005ceeb107f8dc64d48c535),(2305,0x49cf5e45ceeaf37f8dc47d47c519),(2315,0x49cf5c75ceead77f8dc2bd48c4fc)] = true := by
  decide +kernel

private def c7_34 : run g7 7 65536 4096 cl7 2325 [
(2325,0x49df5aa5ceeaba7f8dc0ed47c4e0),(2335,0x49cf58e5ceea9d7f8dbf2d48c4c3),(2345,0x49cf5715ceea817f8dbd5d47c4a7),(2355,0x49cf5545ceea647f7dbb9d47c48b),
(2365,0x49cf5385ceea487f8db9cd48c46e),(2375,0x49cf51b5ceea2b7f7db80d47c452),(2385,0x49df4fe5ceea0e7f8db63d47c436)] = true := by
  decide +kernel

private def c7_35 : run g7 7 65536 4096 cl7 2395 [
(2395,0x49cf4e25cee9f27f7db47d47c419),(2405,0x49cf4c55cee9d57f8db2ad47c3fd),(2415,0x49df4a85cee9b97f7db0ed46c3e1),(2425,0x49cf48c5cee99c7f8daf1d47c3c4),
(2435,0x49cf46f5cde9807f7dad5d47c3a8),(2445,0x49cf4535cee9637f7dab9d46c38c),(2455,0x49cf4365cee9467f7da9cd46c370)] = true := by
  decide +kernel

private def c7_36 : run g7 7 65536 4096 cl7 2465 [
(2465,0x49cf4195cee92a7f7da80d46c353),(2475,0x49cf3fd5cee90d7f7da63d46c337),(2485,0x49cf3e05cee8f17f7da47d46c31b),(2495,0x49cf3c45cee8d47f7da2ad46c2fe),
(2505,0x49cf3a75cde8b87f7da0ed46c2e2),(2515,0x49bf38b5cee89b7f6d9f2d46c2c6),(2525,0x49cf36e5cde87f7f7d9d5d45c2aa)] = true := by
  decide +kernel

private def c7_37 : run g7 7 65536 4096 cl7 2535 [
(2535,0x49bf3525cee8627f6d9b9d45c28e),(2545,0x49cf3355cde8467f7d99cd46c271),(2555,0x49cf3185cee8297f7d980d45c255),(2565,0x49cf2fc5cde80d7f6d964d45c239),
(2575,0x49cf2df5cde7f17f7d947d45c21d),(2585,0x49cf2c35cde7d47f6d92bd46c200),(2595,0x49cf2a65cde7b87f7d90ed45c1e4)] = true := by
  decide +kernel

private def c7_38 : run g7 7 65536 4096 cl7 2605 [
(2605,0x49cf28a5cde79b7f7d8f2d45c1c8),(2615,0x49cf26d5cde77f7f6d8d6d45c1ac),(2625,0x49bf2515cee7627f7d8b9d44c190),(2635,0x49cf2345cde7467f6d89dd44c174),
(2645,0x49bf2185cde72a7f6d881d45c157),(2655,0x49cf1fb5cde70d7f7d864d45c13b),(2665,0x49bf1df5cde6f17f6d848d44c11f)] = true := by
  decide +kernel

private def c7_39 : run g7 7 65536 4096 cl7 2675 [
(2675,0x49bf1c35cde6d47f6d82cd44c103),(2685,0x49bf1a65cde6b87f6d810d44c0e7),(2695,0x49bf18a5cce69c7f6d7f3d44c0cb),(2705,0x49cf16d5cde67f7f6d7d7d44c0af),
(2715,0x49bf1515cde6637f5d7bbd43c093),(2725,0x49cf1345cde6467f6d79ed43c077),(2735,0x49bf1185cde62a7f6d782d44c05a)] = true := by
  decide +kernel

private def c7_40 : run g7 7 65536 4096 cl7 2745 [
(2745,0x49cf0fb5cce60e7f6d766d44c03e),(2755,0x49bf0df5cde5f17f5d74ad44c022),(2765,0x49bf0c35cde5d57f6d72dd43c006),(2775,0x49bf0a65cce5b97f6d711d43bfea),
(2785,0x49bf08a5cde59c7f5d6f5d43bfce),(2795,0x49cf06d5cde5807f5d6d9d43bfb2),(2805,0x49bf0515cce5647f6d6bcd43bf96)] = true := by
  decide +kernel

private def c7_41 : run g7 7 65536 4096 cl7 2815 [
(2815,0x49bf0355cde5477f5d6a0d43bf7a),(2825,0x49bf0185cce52b7f5d684d42bf5e),(2835,0x49beffc5cce50f7f5d668d42bf42),(2845,0x49befdf5cde4f27f5d64cd42bf26),
(2855,0x49befc35cce4d67f5d62fd42bf0a),(2865,0x49befa75cce4ba7f5d613d42beee),(2875,0x49bef8a5cce49e7f5d5f7d42bed2)] = true := by
  decide +kernel

private def c7_42 : run g7 7 65536 4096 cl7 2885 [
(2885,0x49bef6e5cce4817f5d5dbd42beb6),(2895,0x49bef525cce4657f5d5bfd42be9a),(2905,0x49bef355cce4497f4d5a3d42be7e),(2915,0x49bef195cde42c7f5d586d42be62),
(2925,0x49beefd5cce4107f5d56ad41be46),(2935,0x49beee05cce3f47f5d54ed41be2a),(2945,0x49beec45cce3d87f5d532d41be0e)] = true := by
  decide +kernel

private def c7_43 : run g7 7 65536 4096 cl7 2955 [
(2955,0x49beea85cce3bb7f4d516d41bdf2),(2965,0x49aee8c5cce39f7f4d4fad41bdd6),(2975,0x49bee6f5cce3837f4d4ded41bdba),(2985,0x49bee535cce3677f4d4c2d40bd9f),
(2995,0x49aee375cbe34b7f5d4a5d40bd83),(3005,0x49bee1a5cce32e7f4d489d40bd67),(3015,0x49bedfe5cce3127f4d46dd40bd4b)] = true := by
  decide +kernel

private def c7_44 : run g7 7 65536 4096 cl7 3025 [
(3025,0x49aede25cce2f67f4d451d40bd2f),(3035,0x49aedc65cbe2da7f4d435d40bd13),(3045,0x49beda95cbe2be7f4d419d40bcf7),(3055,0x49aed8d5cce2a17f4d3fdd40bcdb),
(3065,0x49aed715cce2857f4d3e1d3fbcc0),(3075,0x49aed555cce2697f4d3c5d3fbca4),(3085,0x49bed385cbe24d7f3d3a9d3fbc88)] = true := by
  decide +kernel

private def c7_45 : run g7 7 65536 4096 cl7 3095 [
(3095,0x49aed1c5cbe2317f3d38dd3fbc6c),(3105,0x49aed005cbe2157f3d371d3fbc50),(3115,0x49aece45cbe1f97f3d355d3fbc34),(3125,0x49aecc85cce1dc7f3d339d3fbc19),
(3135,0x49aecab5cce1c07f3d31dd3fbbfd),(3145,0x49aec8f5cbe1a47f3d301d3fbbe1),(3155,0x49aec735cbe1887f3d2e5d3fbbc5)] = true := by
  decide +kernel

private def c7_46 : run g7 7 65536 4096 cl7 3165 [
(3165,0x49aec575cbe16c7f3d2c9d3fbba9),(3175,0x49aec3b5cbe1507f3d2add3ebb8e),(3185,0x49aec1e5cbe1347f3d291d3ebb72),(3195,0x49aec025cbe1187f3d275d3ebb56),
(3205,0x49aebe65cbe0fc7f3d259d3ebb3a),(3215,0x49aebca5cae0e07f3d23dd3dbb1f),(3225,0x49aebae5cbe0c37f3d221d3ebb03)] = true := by
  decide +kernel

private def c7_47 : run g7 7 65536 4096 cl7 3235 [
(3235,0x499eb925cbe0a77f3d205d3ebae7),(3245,0x49aeb755cbe08b7f3d1e9d3ebacb),(3255,0x49aeb595cbe06f7f3d1cdd3dbab0),(3265,0x49aeb3d5cbe0537f3d1b1d3dba94),
(3275,0x49aeb215cbe0377f3d195d3dba78),(3285,0x49aeb055cbe01b7f3d179d3cba5d),(3295,0x49aeae95cbdfff7f3d15dd3dba41)] = true := by
  decide +kernel

private def c7_48 : run g7 7 65536 4096 cl7 3305 [
(3305,0x499eacd5cbdfe37f3d141d3dba25),(3315,0x499eab15cbdfc77f2d126d3cba0a),(3325,0x499ea955cbdfab7f2d10ad3cb9ee),(3335,0x499ea795cbdf8f7f2d0eed3cb9d2),
(3345,0x49aea5c5cadf737f2d0d2d3cb9b7),(3355,0x49aea405cadf577f2d0b6d3cb99b),(3365,0x49aea245cadf3b7f2d09ad3cb97f)] = true := by
  decide +kernel

private def c7_49 : run g7 7 65536 4096 cl7 3375 [
(3375,0x49aea085cadf1f7f2d07ed3bb964),(3385,0x49ae9ec5cadf037f2d062d3cb948),(3395,0x499e9d05cadee77f1d047d3cb92c),(3405,0x499e9b45cadecb7f1d02bd3bb911),
(3415,0x499e9985cadeaf7f1d00fd3bb8f5),(3425,0x499e97c5cade937f2cff3d3bb8da),(3435,0x499e9605cade777f2cfd7d3bb8be)] = true := by
  decide +kernel

private def c7_50 : run g7 7 65536 4096 cl7 3445 [
(3445,0x499e9445cade5b7f1cfbcd3bb8a2),(3455,0x499e9285c9de407f1cfa0d3ab887),(3465,0x499e90c5c9de247f1cf84d3bb86b),(3475,0x499e8f05c9de087f1cf68d3ab850),
(3485,0x499e8d45c9ddec7f1cf4cd3ab834),(3495,0x499e8b85caddd07f0cf31d3ab819),(3505,0x499e89c5caddb47f1cf15d3ab7fd)] = true := by
  decide +kernel

private def c7_51 : run g7 7 65536 4096 cl7 3515 [
(3515,0x499e8805cadd987f1cef9d3ab7e1),(3525,0x499e8645cadd7c7f1ceddd3ab7c6),(3535,0x499e8485cadd607f1cec1d3ab7aa),(3545,0x499e82c5cadd447f0cea6d39b78f),
(3555,0x499e8105c9dd297f0ce8ad3ab773),(3565,0x499e7f45c9dd0d7f1ce6ed39b758),(3575,0x499e7d85c9dcf17f1ce52d39b73c)] = true := by
  decide +kernel

private def c7_52 : run g7 7 65536 4096 cl7 3585 [
(3585,0x499e7bc5c9dcd57f0ce37d39b721),(3595,0x499e7a05c9dcb97f0ce1bd39b705),(3605,0x499e7845c9dc9d7f0cdffd38b6ea),(3615,0x499e7685cadc817f0cde4d39b6ce),
(3625,0x498e74d5c9dc667f0cdc8d38b6b3),(3635,0x498e7315c9dc4a7f0cdacd38b698),(3645,0x498e7155c9dc2e7efcd91d38b67c)] = true := by
  decide +kernel

private def c7_53 : run g7 7 65536 4096 cl7 3655 [
(3655,0x498e6f95c9dc127f0cd75d37b661),(3665,0x498e6dd5c9dbf67f0cd59d38b645),(3675,0x498e6c15c8dbdb7efcd3ed37b62a),(3685,0x499e6a55c9dbbf7efcd22d38b60e),
(3695,0x499e6895c9dba37f0cd06d37b5f3),(3705,0x499e66d5c9db877efccebd37b5d8),(3715,0x498e6525c9db6b7efcccfd37b5bc)] = true := by
  decide +kernel

private def c7_54 : run g7 7 65536 4096 cl7 3725 [
(3725,0x498e6365c8db507f0ccb3d37b5a1),(3735,0x498e61a5c8db347efcc98d37b585),(3745,0x498e5fe5c9db187efcc7cd37b56a),(3755,0x498e5e25c9dafc7efcc60d36b54f),
(3765,0x498e5c65c8dae17efcc45d37b533),(3775,0x498e5ab5c8dac57efcc29d36b518),(3785,0x498e58f5c8daa97eecc0ed36b4fd)] = true := by
  decide +kernel

private def c7_55 : run g7 7 65536 4096 cl7 3795 [
(3795,0x498e5735c9da8d7efcbf2d36b4e1),(3805,0x498e5575c8da727efcbd6d36b4c6),(3815,0x498e53b5c8da567eecbbbd35b4ab),(3825,0x498e51f5c8da3a7efcb9fd36b48f),
(3835,0x497e5045c8da1f7eecb84d35b474),(3845,0x498e4e85c8da037efcb68d35b459),(3855,0x498e4cc5c8d9e77eecb4dd35b43d)] = true := by
  decide +kernel

private def c7_56 : run g7 7 65536 4096 cl7 3865 [
(3865,0x498e4b05c7d9cc7eecb31d35b422),(3875,0x497e4955c8d9b07eecb16d34b407),(3885,0x497e4795c8d9947eecafad34b3ec),(3895,0x498e45d5c8d9787eecaded35b3d0),
(3905,0x498e4415c8d95d7eecac3d34b3b5),(3915,0x498e4255c8d9417eecaa7d34b39a),(3925,0x497e40a5c7d9267eeca8cd33b37f)] = true := by
  decide +kernel

private def c7_57 : run g7 7 65536 4096 cl7 3935 [
(3935,0x497e3ee5c7d90a7eeca70d34b363),(3945,0x498e3d25c8d8ee7eeca55d34b348),(3955,0x497e3b75c7d8d37eeca39d33b32d),(3965,0x497e39b5c7d8b77edca1ed33b312),
(3975,0x497e37f5c8d89b7edca03d33b2f6),(3985,0x498e3635c7d8807edc9e7d33b2db),(3995,0x497e3485c7d8647edc9ccd33b2c0)] = true := by
  decide +kernel

private def c7_58 : run g7 7 65536 4096 cl7 4005 [
(4005,0x497e32c5c7d8497edc9b0d32b2a5),(4015,0x497e3105c7d82d7edc995d32b28a),(4025,0x497e2f55c7d8117edc979d32b26f),(4035,0x497e2d95c7d7f67edc95ed32b253),
(4045,0x497e2bd5c7d7da7edc942d32b238),(4055,0x497e2a25c7d7bf7edc927d32b21d),(4065,0x497e2865c7d7a37ecc90cd31b202)] = true := by
  decide +kernel

private def c7_59 : run g7 7 65536 4096 cl7 4075 [
(4075,0x497e26a5c6d7887edc8f0d31b1e7),(4085,0x496e24f5c7d76c7ecc8d5d31b1cc),(4095,0x497e2335c7d7507edc8b9d31b1b1),(4105,0x497e2175c7d7357ecc89ed31b195),
(4115,0x496e1fc5c7d7197ecc883d31b17a),(4125,0x497e1e05c6d6fe7ecc867d31b15f),(4135,0x497e1c45c7d6e27ecc84cd30b144)] = true := by
  decide +kernel

private def c7_60 : run g7 7 65536 4096 cl7 4145 [
(4145,0x496e1a95c6d6c77ecc830d30b129),(4155,0x497e18d5c7d6ab7ecc815d30b10e),(4165,0x496e1725c6d6907ebc7fad30b0f3),(4175,0x497e1565c7d6747ecc7ded2fb0d8),
(4185,0x497e13a5c6d6597ecc7c3d2fb0bd),(4195,0x496e11f5c6d63d7ebc7a8d2fb0a2),(4205,0x497e1035c6d6227ecc78cd2fb087)] = true := by
  decide +kernel

private def c7_61 : run g7 7 65536 4096 cl7 4215 [
(4215,0x496e0e85c6d6067ebc771d2fb06c),(4225,0x496e0cc5c6d5eb7ebc756d2eb051),(4235,0x496e0b15c6d5cf7ecc73ad2eb036),(4245,0x496e0955c6d5b47ebc71fd2eb01b),
(4255,0x497e0795c5d5997ebc704d2fafff),(4265,0x496e05e5c6d57d7eac6e9d2fafe4),(4275,0x496e0425c5d5627ebc6cdd2eafc9)] = true := by
  decide +kernel

private def c7_62 : run g7 7 65536 4096 cl7 4285 [
(4285,0x496e0275c6d5467ebc6b2d2dafaf),(4295,0x496e00b5c5d52b7eac697d2daf94),(4305,0x496dff05c6d50f7ebc67bd2daf79),(4315,0x496dfd45c5d4f47ebc660d2daf5e),
(4325,0x496dfb95c5d4d97eac645d2daf43),(4335,0x496df9d5c6d4bd7eac62ad2daf28),(4345,0x496df825c5d4a27ebc60ed2caf0d)] = true := by
  decide +kernel

private def c7_63 : run g7 7 65536 4096 cl7 4355 [
(4355,0x496df665c6d4867eac5f3d2caef2),(4365,0x495df4b5c5d46b7eac5d8d2caed7),(4375,0x496df2f5c5d4507eac5bdd2caebc),(4385,0x495df145c5d4347e9c5a2d2caea1),
(4395,0x496def85c5d4197eac586d2cae86),(4405,0x495dedd5c4d3fe7eac56bd2cae6b),(4415,0x496dec15c5d3e27eac550d2cae50)] = true := by
  decide +kernel

private def c7_64 : run g7 7 65536 4096 cl7 4425 [
(4425,0x495dea65c5d3c77e9c535d2cae35),(4435,0x495de8b5c5d3ab7e9c51ad2bae1b),(4445,0x495de6f5c5d3907eac4fed2bae00),(4455,0x495de545c4d3757eac4e3d2bade5),
(4465,0x495de385c4d35a7e9c4c8d2badca),(4475,0x495de1d5c5d33e7e9c4add2badaf),(4485,0x496de015c4d3237e9c492d2bad94)] = true := by
  decide +kernel

private def c7_65 : run g7 7 65536 4096 cl7 4495 [
(4495,0x495dde65c4d3087e9c477d2aad79),(4505,0x495ddcb5c5d2ec7e8c45cd29ad5f),(4515,0x495ddaf5c4d2d17e9c440d29ad44),(4525,0x495dd945c4d2b67e9c425d29ad29),
(4535,0x495dd785c5d29a7e9c40ad29ad0e),(4545,0x495dd5d5c4d27f7e8c3efd29acf3),(4555,0x494dd425c4d2647e8c3d4d2aacd8)] = true := by
  decide +kernel

private def c7_66 : run g7 7 65536 4096 cl7 4565 [
(4565,0x495dd265c4d2497e8c3b9d29acbe),(4575,0x495dd0b5c4d22d7e8c39ed29aca3),(4585,0x495dcef5c4d2127e8c383d29ac88),(4595,0x495dcd45c4d1f77e8c368d29ac6d),
(4605,0x494dcb95c3d1dc7e7c34dd28ac53),(4615,0x495dc9d5c4d1c07e8c331d28ac38),(4625,0x495dc825c4d1a57e8c316d28ac1d)] = true := by
  decide +kernel

private def c7_67 : run g7 7 65536 4096 cl7 4635 [
(4635,0x494dc675c4d18a7e8c2fbd28ac02),(4645,0x495dc4b5c3d16f7e8c2e0d27abe8),(4655,0x495dc305c3d1547e8c2c5d27abcd),(4665,0x494dc155c4d1387e8c2aad27abb2),
(4675,0x494dbfa5c3d11d7e7c28fd27ab97),(4685,0x495dbde5c3d1027e7c274d26ab7d),(4695,0x494dbc35c3d0e77e7c259d27ab62)] = true := by
  decide +kernel

private def c7_68 : run g7 7 65536 4096 cl7 4705 [
(4705,0x494dba85c3d0cc7e7c23ed27ab47),(4715,0x495db8c5c4d0b07e7c223d26ab2d),(4725,0x494db715c3d0957e7c208d26ab12),(4735,0x494db565c3d07a7e7c1edd26aaf7),
(4745,0x494db3b5c3d05f7e7c1d2d25aadd),(4755,0x494db1f5c3d0447e7c1b7d25aac2),(4765,0x494db045c2d0297e7c19cd25aaa7)] = true := by
  decide +kernel

private def c7_69 : run g7 7 65536 4096 cl7 4775 [
(4775,0x494dae95c2d00e7e7c181d25aa8d),(4785,0x493dace5c3cff27e7c166d25aa72),(4795,0x494dab25c3cfd77e7c14bd25aa57),(4805,0x494da975c3cfbc7e6c130d24aa3d),
(4815,0x494da7c5c3cfa17e5c116d24aa22),(4825,0x493da615c2cf867e5c0fbd24aa08),(4835,0x494da455c2cf6b7e5c0e0d24a9ed)] = true := by
  decide +kernel

private def c7_70 : run g7 7 65536 4096 cl7 4845 [
(4845,0x494da2a5c2cf507e5c0c5d24a9d2),(4855,0x493da0f5c2cf357e5c0aad23a9b8),(4865,0x493d9f45c2cf1a7e5c08fd23a99d),(4875,0x493d9d95c2ceff7e5c074d23a983),
(4885,0x494d9bd5c2cee37e5c059d23a968),(4895,0x494d9a25c2cec87e5c03ed22a94e),(4905,0x493d9875c2cead7e5c023d22a933)] = true := by
  decide +kernel

private def c7_71 : run g7 7 65536 4096 cl7 4915 [
(4915,0x493d96c5c2ce927e4c009d22a919),(4925,0x493d9515c2ce777e4bfeed22a8fe),(4935,0x493d9365c2ce5c7e5bfd3d22a8e3),(4945,0x493d91a5c2ce417e5bfb8d22a8c9),
(4955,0x493d8ff5c2ce267e5bf9dd22a8ae),(4965,0x493d8e45c2ce0b7e5bf82d21a894),(4975,0x493d8c95c2cdf07e5bf67d21a879)] = true := by
  decide +kernel

private def c7_72 : run g7 7 65536 4096 cl7 4985 [
(4985,0x493d8ae5c1cdd57e4bf4dd21a85f),(4995,0x493d8935c1cdba7e4bf32d21a844),(5005,0x492d8785c1cd9f7e4bf17d20a82a),(5015,0x493d85c5c1cd847e4befcd20a810),
(5025,0x493d8415c1cd697e4bee1d20a7f5),(5035,0x493d8265c1cd4e7e3bec7d1fa7db),(5045,0x493d80b5c1cd337e3beacd20a7c0)] = true := by
  decide +kernel

private def c7_73 : run g7 7 65536 4096 cl7 5055 [
(5055,0x493d7f05c1cd187e4be91d1fa7a6),(5065,0x493d7d55c1ccfd7e4be76d1fa78b),(5075,0x492d7ba5c1cce27e3be5cd1fa771),(5085,0x492d79f5c1ccc77e3be41d1fa756),
(5095,0x492d7845c1ccac7e3be26d1fa73c),(5105,0x492d7695c0cc927e3be0bd1ea722),(5115,0x492d74e5c0cc777e2bdf1d1ea707)] = true := by
  decide +kernel

private def c7_74 : run g7 7 65536 4096 cl7 5125 [
(5125,0x492d7335c0cc5c7e3bdd6d1ea6ed),(5135,0x492d7185c0cc417e3bdbbd1ea6d2),(5145,0x492d6fd5c0cc267e3bda0d1ea6b8),(5155,0x492d6e25c0cc0b7e2bd86d1da69e),
(5165,0x492d6c75c0cbf07e2bd6bd1da683),(5175,0x491d6ac5c0cbd57e2bd50d1da669),(5185,0x491d6915c0cbba7e3bd35d1ca64f)] = true := by
  decide +kernel

private def c7_75 : run g7 7 65536 4096 cl7 5195 [
(5195,0x491d6765c0cb9f7e2bd1bd1da634),(5205,0x491d65b5bfcb857e2bd00d1ca61a),(5215,0x491d6405bfcb6a7e2bce5d1ca600),(5225,0x491d6255c0cb4f7e1bccbd1ca5e5),
(5235,0x491d60a5c0cb347e2bcb0d1ca5cb),(5245,0x491d5ef5c0cb197e2bc95d1ba5b1),(5255,0x491d5d45c0cafe7e1bc7bd1ca596)] = true := by
  decide +kernel

private def c7_76 : run g7 7 65536 4096 cl7 5265 [
(5265,0x491d5b95c0cae37e1bc60d1ba57c),(5275,0x491d59e5bfcac97e1bc46d1ba562),(5285,0x491d5835bfcaae7e1bc2bd1aa548),(5295,0x491d5685bfca937e1bc10d1ba52d),
(5305,0x491d54d5bfca787e1bbf6d1aa513),(5315,0x491d5325bfca5d7e1bbdbd1aa4f9),(5325,0x491d5175bfca437e1bbc0d19a4df)] = true := by
  decide +kernel

private def c7_77 : run g7 7 65536 4096 cl7 5335 [
(5335,0x491d4fc5bfca287e0bba6d1aa4c4),(5345,0x491d4e15bfca0d7e1bb8bd19a4aa),(5355,0x491d4c65bfc9f27e0bb71d19a490),(5365,0x491d4ab5bfc9d77e0bb56d19a476),
(5375,0x491d4905bec9bd7e1bb3bd19a45b),(5385,0x490d4765bfc9a27e0bb21d19a441),(5395,0x490d45b5bfc9877e0bb06d18a427)] = true := by
  decide +kernel

private def c7_78 : run g7 7 65536 4096 cl7 5405 [
(5405,0x491d4405bfc96c7e0baecd18a40d),(5415,0x491d4255bec9527e0bad1d17a3f3),(5425,0x491d40a5bec9377dfbab7d17a3d9),(5435,0x491d3ef5bec91c7e0ba9cd18a3be),
(5445,0x491d3d45bfc9017dfba82d17a3a4),(5455,0x491d3b95bec8e77dfba67d17a38a),(5465,0x490d39f5bec8cc7dfba4dd17a370)] = true := by
  decide +kernel

private def c7_79 : run g7 7 65536 4096 cl7 5475 [
(5475,0x490d3845bec8b17dfba32d16a356),(5485,0x490d3695bdc8977dfba18d16a33c),(5495,0x490d34e5bec87c7dfb9fdd17a321),(5505,0x490d3335bec8617deb9e3d16a307),
(5515,0x491d3185bdc8477dfb9c8d16a2ed),(5525,0x490d2fe5bdc82c7deb9aed16a2d3),(5535,0x490d2e35bec8117dfb993d15a2b9)] = true := by
  decide +kernel

private def c7_80 : run g7 7 65536 4096 cl7 5545 [
(5545,0x490d2c85bdc7f77deb979d15a29f),(5555,0x490d2ad5bdc7dc7deb95ed15a285),(5565,0x490d2925bec7c17deb944d14a26b),(5575,0x490d2785bdc7a77deb929d14a251),
(5585,0x490d25d5bdc78c7deb90fd14a237),(5595,0x490d2425bdc7717ddb8f5d13a21d),(5605,0x490d2275bdc7577deb8dad13a203)] = true := by
  decide +kernel

private def c7_81 : run g7 7 65536 4096 cl7 5615 [
(5615,0x48fd20d5bdc73c7ddb8c0d13a1e9),(5625,0x48fd1f25bdc7217deb8a5d13a1cf),(5635,0x490d1d75bdc7077ddb88bd12a1b5),(5645,0x490d1bc5bdc6ec7deb870d13a19a),
(5655,0x48fd1a25bcc6d27ddb856d13a180),(5665,0x48fd1875bdc6b77ddb83cd13a166),(5675,0x48fd16c5bdc69c7ddb821d12a14c)] = true := by
  decide +kernel

private def c7_82 : run g7 7 65536 4096 cl7 5685 [
(5685,0x490d1515bcc6827ddb807d11a133),(5695,0x48fd1375bdc6677dcb7edd11a119),(5705,0x48fd11c5bcc64d7ddb7d2d11a0ff),(5715,0x48fd1015bcc6327dcb7b8d11a0e5),
(5725,0x48fd0e75bcc6187dcb79ed10a0cb),(5735,0x48fd0cc5bcc5fd7dcb783d10a0b1),(5745,0x48fd0b15bbc5e37dcb769d10a097)] = true := by
  decide +kernel

private def c7_83 : run g7 7 65536 4096 cl7 5755 [
(5755,0x48ed0975bcc5c87dbb74fd10a07d),(5765,0x48fd07c5bcc5ad7dcb734d10a063),(5775,0x48fd0615bcc5937dbb71ad10a049),(5785,0x48ed0475bcc5787dbb700d0fa02f),
(5795,0x48fd02c5bbc55e7dcb6e5d0fa015),(5805,0x48fd0115bcc5437dbb6cbd0f9ffb),(5815,0x48ecff75bbc5297dbb6b1d0f9fe1)] = true := by
  decide +kernel

private def c7_84 : run g7 7 65536 4096 cl7 5825 [
(5825,0x48ecfdc5bcc50e7dbb696d0f9fc7),(5835,0x48fcfc15bbc4f47dbb67cd0e9fae),(5845,0x48ecfa75bcc4d97dbb662d0e9f94),(5855,0x48ecf8c5bbc4bf7dab648d0e9f7a),
(5865,0x48fcf715bbc4a47dbb62dd0d9f60),(5875,0x48ecf575bbc48a7dbb613d0d9f46),(5885,0x48ecf3c5bac4707dab5f9d0d9f2c)] = true := by
  decide +kernel

private def c7_85 : run g7 7 65536 4096 cl7 5895 [
(5895,0x48ecf225bbc4557dab5dfd0d9f12),(5905,0x48ecf075bac43b7dab5c4d0c9ef9),(5915,0x48eceec5bbc4207dab5aad0c9edf),(5925,0x48eced25bac4067dab590d0c9ec5),
(5935,0x48eceb75bbc3eb7d9b576d0c9eab),(5945,0x48ece9d5bac3d17d9b55cd0c9e91),(5955,0x48ece825bac3b77dab541d0b9e78)] = true := by
  decide +kernel

private def c7_86 : run g7 7 65536 4096 cl7 5965 [
(5965,0x48dce685bac39c7d9b527d0b9e5e),(5975,0x48ece4d5bac3827d9b50dd0b9e44),(5985,0x48dce335bac3677d9b4f3d0b9e2a),(5995,0x48ece185bac34d7d9b4d9d0b9e10),
(6005,0x48ecdfd5b9c3337d9b4bed0a9df7),(6015,0x48dcde35bac3187d9b4a4d0a9ddd),(6025,0x48ecdc85bac2fe7d9b48ad0a9dc3)] = true := by
  decide +kernel

private def c7_87 : run g7 7 65536 4096 cl7 6035 [
(6035,0x48dcdae5bac2e37d8b470d099daa),(6045,0x48ecd935bac2c97d8b456d099d90),(6055,0x48dcd795b9c2af7d8b43cd099d76),(6065,0x48ecd5e5bac2947d8b422d099d5c),
(6075,0x48dcd445b9c27a7d7b408d089d43),(6085,0x48dcd295b9c2607d8b3edd089d29),(6095,0x48dcd0f5bac2457d8b3d3d089d0f)] = true := by
  decide +kernel

private def c7_88 : run g7 7 65536 4096 cl7 6105 [
(6105,0x48cccf55b9c22b7d8b3b9d079cf6),(6115,0x48dccda5b9c2117d8b39fd079cdc),(6125,0x48cccc05b9c1f67d7b385d079cc2),(6135,0x48dcca55b9c1dc7d7b36bd069ca9),
(6145,0x48ccc8b5b9c1c27d7b351d079c8f),(6155,0x48dcc705b8c1a87d7b337d079c75),(6165,0x48ccc565b9c18d7d7b31dd069c5c)] = true := by
  decide +kernel

private def c7_89 : run g7 7 65536 4096 cl7 6175 [
(6175,0x48dcc3b5b8c1737d6b303d069c42),(6185,0x48ccc215b8c1597d6b2e9d069c28),(6195,0x48ccc075b9c13e7d6b2cfd059c0f),(6205,0x48ccbec5b8c1247d6b2b5d059bf5),
(6215,0x48ccbd25b8c10a7d6b29bd049bdc),(6225,0x48ccbb75b8c0f07d6b281d059bc2),(6235,0x48ccb9d5b8c0d57d5b267d059ba8)] = true := by
  decide +kernel

private def c7_90 : run g7 7 65536 4096 cl7 6245 [
(6245,0x48bcb835b8c0bb7d6b24cd049b8f),(6255,0x48ccb685b8c0a17d6b232d049b75),(6265,0x48ccb4e5b8c0877d6b218d039b5c),(6275,0x48ccb335b7c06d7d5b1ffd039b42),
(6285,0x48ccb195b8c0527d5b1e5d049b28),(6295,0x48bcaff5b8c0387d5b1cbd039b0f),(6305,0x48ccae45b7c01e7d5b1b1d039af5)] = true := by
  decide +kernel

private def c7_91 : run g7 7 65536 4096 cl7 6315 [
(6315,0x48bcaca5b7c0047d5b197d029adc),(6325,0x48bcab05b7bfea7d4b17dd029ac2),(6335,0x48cca955b8bfcf7d4b163d029aa9),(6345,0x48bca7b5b7bfb57d4b149d029a8f),
(6355,0x48bca615b7bf9b7d4b12fd019a76),(6365,0x48cca465b7bf817d4b115d019a5c),(6375,0x48bca2c5b7bf677d4b0fbd019a43)] = true := by
  decide +kernel

private def c7_92 : run g7 7 65536 4096 cl7 6385 [
(6385,0x48bca125b6bf4d7d4b0e1d019a29),(6395,0x48bc9f75b7bf327d4b0c7d009a10),(6405,0x48bc9dd5b7bf187d4b0add0099f6),(6415,0x48bc9c35b7befe7d4b093d0099dd),
(6425,0x48bc9a85b6bee47d4b079cff99c4),(6435,0x48bc98e5b6beca7d3b060cff99aa),(6445,0x48bc9745b6beb07d3b046cff9991)] = true := by
  decide +kernel

private def c7_93 : run g7 7 65536 4096 cl7 6455 [
(6455,0x48ac95a5b6be967d3b02ccff9977),(6465,0x48bc93f5b6be7c7d3b012cfe995e),(6475,0x48bc9255b6be617d3aff8cff9944),(6485,0x48ac90b5b6be477d3afdecfe992b),
(6495,0x48ac8f15b6be2d7d3afc4cfd9912),(6505,0x48bc8d65b6be137d2afabcfe98f8),(6515,0x48ac8bc5b6bdf97d2af91cfd98df)] = true := by
  decide +kernel

private def c7_94 : run g7 7 65536 4096 cl7 6525 [
(6525,0x48ac8a25b6bddf7d2af77cfd98c5),(6535,0x48ac8885b5bdc57d2af5dcfd98ac),(6545,0x48ac86e5b5bdab7d2af43cfc9893),(6555,0x48ac8535b5bd917d1af2acfc9879),
(6565,0x48ac8395b5bd777d1af10cfc9860),(6575,0x48ac81f5b5bd5d7d1aef6cfb9847),(6585,0x48ac8055b5bd437d1aedccfc982d)] = true := by
  decide +kernel

private def c7_95 : run g7 7 65536 4096 cl7 6595 [
(6595,0x489c7eb5b5bd297d2aec2cfb9814),(6605,0x48ac7d05b5bd0f7d1aea9cfa97fb),(6615,0x48ac7b65b5bcf57d1ae8fcfb97e1),(6625,0x48ac79c5b4bcdb7d1ae75cfa97c8),
(6635,0x489c7825b4bcc17d1ae5bcfa97af),(6645,0x489c7685b4bca77d0ae42cfa9795),(6655,0x489c74e5b4bc8d7d0ae28cf9977c)] = true := by
  decide +kernel

private def c7_96 : run g7 7 65536 4096 cl7 6665 [
(6665,0x48ac7335b4bc737d0ae0ecf99763),(6675,0x48ac7195b4bc597d0adf4cf8974a),(6685,0x489c6ff5b4bc3f7d0addbcf99730),(6695,0x489c6e55b4bc257d0adc1cf89717),
(6705,0x489c6cb5b4bc0b7d0ada7cf896fe),(6715,0x489c6b15b4bbf17cfad8ecf796e5),(6725,0x489c6975b4bbd77cfad74cf896cb)] = true := by
  decide +kernel

private def c7_97 : run g7 7 65536 4096 cl7 6735 [
(6735,0x488c67d5b4bbbd7cfad5acf796b2),(6745,0x489c6625b4bba37d0ad40cf79699),(6755,0x489c6485b4bb897cfad27cf69680),(6765,0x489c62e5b4bb6f7cfad0dcf79666),
(6775,0x489c6145b4bb557cfacf3cf6964d),(6785,0x489c5fa5b3bb3c7ceacdacf69634),(6795,0x489c5e05b3bb227cfacc0cf5961b)] = true := by
  decide +kernel

private def c7_98 : run g7 7 65536 4096 cl7 6805 [
(6805,0x488c5c65b3bb087ceaca7cf59602),(6815,0x488c5ac5b3baee7ceac8dcf595e9),(6825,0x488c5925b3bad47ceac73cf595cf),(6835,0x488c5785b3baba7ceac5acf595b6),
(6845,0x488c55e5b3baa07ceac40cf4959d),(6855,0x488c5445b3ba867ceac26cf49584),(6865,0x488c52a5b2ba6d7cdac0dcf3956b)] = true := by
  decide +kernel

private def c7_99 : run g7 7 65536 4096 cl7 6875 [
(6875,0x488c5105b2ba537ceabf3cf39552),(6885,0x488c4f65b2ba397cdabdacf39539),(6895,0x488c4dc5b2ba1f7cdabc0cf29520),(6905,0x487c4c25b2ba057cdaba6cf39506),
(6915,0x487c4a85b2b9eb7cdab8dcf294ed),(6925,0x487c48e5b1b9d27cdab73cf294d4),(6935,0x487c4745b2b9b87ccab5acf294bb)] = true := by
  decide +kernel

private def c7_100 : run g7 7 65536 4096 cl7 6945 [
(6945,0x487c45a5b2b99e7cdab40cf194a2),(6955,0x487c4405b2b9847ccab27cf19489),(6965,0x487c4265b2b96a7ccab0dcf19470),(6975,0x487c40c5b1b9517ccaaf4cf09457),
(6985,0x487c3f25b1b9377ccaadacf0943e),(6995,0x487c3d85b1b91d7cbaac1cf09425),(7005,0x487c3be5b1b9037ccaaa7cef940c)] = true := by
  decide +kernel

private def c7_101 : run g7 7 65536 4096 cl7 7015 [
(7015,0x487c3a45b2b8e97cbaa8ecef93f3),(7025,0x487c38a5b1b8d07cbaa74cef93da),(7035,0x487c3705b1b8b67cbaa5bcee93c1),(7045,0x487c3565b1b89c7cbaa41cee93a8),
(7055,0x487c33c5b1b8827caaa28cee938f),(7065,0x486c3235b0b8697cbaa0ecee9376),(7075,0x486c3095b1b84f7caa9f5ced935d)] = true := by
  decide +kernel

private def c7_102 : run g7 7 65536 4096 cl7 7085 [
(7085,0x486c2ef5b1b8357cba9dbced9344),(7095,0x486c2d55b0b81c7caa9c2ced932b),(7105,0x486c2bb5b0b8027caa9a8ced9312),(7115,0x486c2a15b0b7e87caa98fcec92f9),
(7125,0x486c2875b1b7ce7caa975cec92e0),(7135,0x486c26d5b0b7b57caa95ccec92c7),(7145,0x486c2545b0b79b7c9a943cec92ae)] = true := by
  decide +kernel

private def c7_103 : run g7 7 65536 4096 cl7 7155 [
(7155,0x486c23a5b0b7817c9a929ceb9295),(7165,0x486c2205afb7687c9a910ceb927c),(7175,0x486c2065b0b74e7c9a8f6ceb9263),(7185,0x486c1ec5b0b7347c9a8ddcea924b),
(7195,0x486c1d25afb71b7c8a8c4cea9232),(7205,0x486c1b85afb7017c9a8aace99219),(7215,0x485c19f5afb6e87c8a891ce99200)] = true := by
  decide +kernel

private def c7_104 : run g7 7 65536 4096 cl7 7225 [
(7225,0x485c1855afb6ce7c8a878ce991e7),(7235,0x485c16b5afb6b47c8a85ece991ce),(7245,0x486c1515afb69b7c8a845ce991b5),(7255,0x486c1375afb6817c8a82bce9919c),
(7265,0x485c11e5afb6677c8a812ce89184),(7275,0x485c1045aeb64e7c7a7f9ce7916b),(7285,0x485c0ea5afb6347c8a7dfce79152)] = true := by
  decide +kernel

private def c7_105 : run g7 7 65536 4096 cl7 7295 [
(7295,0x485c0d05aeb61b7c7a7c6ce79139),(7305,0x484c0b75aeb6017c7a7adce79120),(7315,0x485c09d5afb5e77c6a794ce69108),(7325,0x485c0835aeb5ce7c7a77ace690ef),
(7335,0x485c0695aeb5b47c7a761ce690d6),(7345,0x484c0505aeb59b7c6a748ce690bd),(7355,0x484c0365aeb5817c7a72ece690a4)] = true := by
  decide +kernel

private def c7_106 : run g7 7 65536 4096 cl7 7365 [
(7365,0x485c01c5adb5687c6a715ce5908c),(7375,0x485c0025aeb54e7c6a6fcce49073),(7385,0x484bfe95adb5357c5a6e3ce4905a),(7395,0x484bfcf5aeb51b7c6a6c9ce49041),
(7405,0x484bfb55adb5027c6a6b0ce39029),(7415,0x484bf9c5adb4e87c5a697ce39010),(7425,0x484bf825adb4cf7c5a67ece38ff7)] = true := by
  decide +kernel

private def c7_107 : run g7 7 65536 4096 cl7 7435 [
(7435,0x484bf685adb4b57c5a664ce28fdf),(7445,0x484bf4e5acb49c7c5a64bce28fc6),(7455,0x484bf355adb4827c5a632ce28fad),(7465,0x484bf1b5acb4697c4a619ce28f94),
(7475,0x484bf015adb44f7c4a600ce18f7c),(7485,0x483bee85acb4367c5a5e6ce18f63),(7495,0x484bece5adb41c7c4a5cdce18f4a)] = true := by
  decide +kernel

private def c7_108 : run g7 7 65536 4096 cl7 7505 [
(7505,0x483beb55acb4037c4a5b4ce08f32),(7515,0x483be9b5acb3e97c4a59bce08f19),(7525,0x484be815acb3d07c3a582ce08f00),(7535,0x483be685acb3b67c4a568cdf8ee8),
(7545,0x483be4e5acb39d7c4a54fcdf8ecf),(7555,0x483be345abb3847c3a536cdf8eb7),(7565,0x483be1b5acb36a7c3a51dcdf8e9e)] = true := by
  decide +kernel

private def c7_109 : run g7 7 65536 4096 cl7 7575 [
(7575,0x483be015abb3517c3a504cdf8e85),(7585,0x482bde85acb3377c3a4ebcde8e6d),(7595,0x483bdce5abb31e7c2a4d2cde8e54),(7605,0x483bdb45acb3047c2a4b9cdd8e3c),
(7615,0x482bd9b5abb2eb7c3a49fcdd8e23),(7625,0x483bd815abb2d27c2a486cdd8e0a),(7635,0x482bd685abb2b87c2a46dcdc8df2)] = true := by
  decide +kernel

private def c7_110 : run g7 7 65536 4096 cl7 7645 [
(7645,0x482bd4e5abb29f7c2a454cdc8dd9),(7655,0x482bd355aab2867c2a43bcdc8dc1),(7665,0x482bd1b5abb26c7c1a422cdc8da8),(7675,0x483bd015aab2537c1a409cdb8d90),
(7685,0x482bce85aab23a7c1a3f0cdb8d77),(7695,0x482bcce5abb2207c1a3d7cda8d5f),(7705,0x482bcb55aab2077c1a3becda8d46)] = true := by
  decide +kernel

private def c7_111 : run g7 7 65536 4096 cl7 7715 [
(7715,0x482bc9b5aab1ee7c0a3a5cda8d2e),(7725,0x482bc825aab1d47c0a38ccda8d15),(7735,0x482bc685aab1bb7c0a373cd98cfd),(7745,0x481bc4f5a9b1a27c0a35acd98ce4),
(7755,0x482bc355aab1887c0a341cd88ccc),(7765,0x481bc1c5aab16f7bfa328cd88cb3),(7775,0x482bc025a9b1567bfa30fcd88c9b)] = true := by
  decide +kernel

private def c7_112 : run g7 7 65536 4096 cl7 7785 [
(7785,0x481bbe95aab13c7bfa2f6cd88c82),(7795,0x482bbcf5a9b1237bfa2ddcd78c6a),(7805,0x481bbb65a9b10a7bfa2c4cd78c51),(7815,0x482bb9c5a9b0f17bfa2abcd78c39),
(7825,0x481bb835a9b0d77bfa292cd78c20),(7835,0x480bb6a5a9b0be7bea279cd68c08),(7845,0x481bb505a9b0a57bea260cd58bf0)] = true := by
  decide +kernel

private def c7_113 : run g7 7 65536 4096 cl7 7855 [
(7855,0x480bb375a8b08c7bea247cd68bd7),(7865,0x481bb1d5a9b0727bea22ecd58bbf),(7875,0x480bb045a9b0597bea215cd58ba6),(7885,0x481baea5a8b0407bea1fccd58b8e),
(7895,0x480bad15a8b0277bea1e3cd48b76),(7905,0x480bab85a9b00d7bea1cacd48b5d),(7915,0x480ba9e5a8aff47bea1b1cd38b45)] = true := by
  decide +kernel

private def c7_114 : run g7 7 65536 4096 cl7 7925 [
(7925,0x480ba855a8afdb7bea198cd38b2d),(7935,0x481ba6b5a8afc27bda180cd38b14),(7945,0x480ba525a7afa97bda167cd28afc),(7955,0x480ba395a7af907bca14ecd28ae4),
(7965,0x480ba1f5a8af767bca135cd28acb),(7975,0x480ba065a8af5d7bca11ccd18ab3),(7985,0x47fb9ed5a7af447bca103cd18a9b)] = true := by
  decide +kernel

private def c7_115 : run g7 7 65536 4096 cl7 7995 [
(7995,0x480b9d35a7af2b7bca0eacd18a82),(8005,0x47fb9ba5a7af127bca0d1cd18a6a),(8015,0x480b9a05a7aef97bba0b9cd08a52),(8025,0x480b9875a7aedf7bba0a0ccf8a3a),
(8035,0x47fb96e5a7aec67bba087cd08a21),(8045,0x480b9545a7aead7bba06eccf8a09),(8055,0x47fb93b5a7ae947bba055ccf89f1)] = true := by
  decide +kernel

private def c7_116 : run g7 7 65536 4096 cl7 8065 [
(8065,0x47fb9225a6ae7b7bba03ccce89d9),(8075,0x47fb9095a6ae627baa024cce89c0),(8085,0x47fb8ef5a6ae497baa00bcce89a8),(8095,0x47fb8d65a6ae307bb9ff2ccd8990),
(8105,0x47eb8bd5a6ae177bb9fd9ccd8978),(8115,0x47fb8a35a5adfe7ba9fc1ccd895f),(8125,0x47fb88a5a6ade47ba9fa8ccd8947)] = true := by
  decide +kernel

private def c7_117 : run g7 7 65536 4096 cl7 8135 [
(8135,0x47eb8715a6adcb7ba9f8fccc892f),(8145,0x47eb8585a6adb27ba9f76ccc8917),(8155,0x47fb83e5a6ad997b99f5eccb88ff),(8165,0x47eb8255a6ad807b99f45ccc88e6),
(8175,0x47eb80c5a5ad677b99f2cccb88ce),(8185,0x47eb7f35a5ad4e7b99f13ccb88b6),(8195,0x47eb7d95a5ad357b89efbcca889e)] = true := by
  decide +kernel

private def c7_118 : run g7 7 65536 4096 cl7 8205 [
(8205,0x47eb7c05a5ad1c7b89ee2cca8886),(8215,0x47eb7a75a5ad037b99ec9cc9886e),(8225,0x47eb78e5a5acea7b99eb0cc98856),(8235,0x47eb7745a5acd17b89e98cc9883d),
(8245,0x47eb75b5a4acb87b89e7fcc98825),(8255,0x47eb7425a4ac9f7b89e66cc8880d),(8265,0x47db7295a4ac867b79e4ecc887f5)] = true := by
  decide +kernel

private def c7_119 : run g7 7 65536 4096 cl7 8275 [
(8275,0x47db7105a4ac6d7b79e35cc787dd),(8285,0x47db6f75a4ac547b89e1ccc787c5),(8295,0x47eb6dd5a4ac3b7b79e04cc787ad),(8305,0x47db6c45a4ac227b79debcc68795),
(8315,0x47db6ab5a4ac097b79dd2cc6877d),(8325,0x47db6925a4abf07b69dbacc58765),(8335,0x47db6795a4abd77b69da1cc5874d)] = true := by
  decide +kernel

private def c7_120 : run g7 7 65536 4096 cl7 8345 [
(8345,0x47cb6605a4abbe7b69d89cc48735),(8355,0x47db6465a3aba67b69d70cc4871d),(8365,0x47db62d5a3ab8d7b69d57cc48705),(8375,0x47db6145a3ab747b59d3fcc386ed),
(8385,0x47db5fb5a3ab5b7b69d26cc386d5),(8395,0x47cb5e25a3ab427b59d0ecc386bd),(8405,0x47cb5c95a3ab297b59cf5cc286a5)] = true := by
  decide +kernel

private def c7_121 : run g7 7 65536 4096 cl7 8415 [
(8415,0x47cb5b05a3ab107b59cdccc2868d),(8425,0x47cb5975a3aaf77b59cc4cc28675),(8435,0x47cb57e5a3aade7b59cabcc1865d),(8445,0x47cb5645a3aac57b49c93cc18645),
(8455,0x47cb54b5a2aaad7b49c7acc1862d),(8465,0x47cb5325a2aa947b49c62cc08615),(8475,0x47cb5195a2aa7b7b49c49cc085fd)] = true := by
  decide +kernel

private def c7_122 : run g7 7 65536 4096 cl7 8485 [
(8485,0x47cb5005a2aa627b39c31cc085e5),(8495,0x47cb4e75a2aa497b49c18cc085cd),(8505,0x47cb4ce5a2aa307b39c00cbf85b5),(8515,0x47bb4b55a1aa187b39be7cbf859d),
(8525,0x47bb49c5a1a9ff7b29bcfcbf8585),(8535,0x47bb4835a1a9e67b39bb6cbe856d),(8545,0x47bb46a5a1a9cd7b29b9ecbe8555)] = true := by
  decide +kernel

private def c7_123 : run g7 7 65536 4096 cl7 8555 [
(8555,0x47bb4515a1a9b47b29b85cbd853e),(8565,0x47bb4385a1a99b7b29b6dcbd8526),(8575,0x47bb41f5a0a9837b29b54cbd850e),(8585,0x47bb4065a0a96a7b29b3ccbc84f6),
(8595,0x47bb3ed5a1a9517b29b23cbc84de),(8605,0x47bb3d45a1a9387b19b0bcbc84c6),(8615,0x47ab3bb5a0a9207b29af2cbc84ae)] = true := by
  decide +kernel

private def c7_124 : run g7 7 65536 4096 cl7 8625 [
(8625,0x47ab3a25a0a9077b19adacbb8497),(8635,0x47ab3895a0a8ee7b19ac1cba847f),(8645,0x47ab3705a0a8d57b19aa9cba8467),(8655,0x47ab35759fa8bd7b09a91cba844f),
(8665,0x47ab33e59fa8a47b19a78cba8437),(8675,0x47ab3255a0a88b7b09a60cb98420),(8685,0x47ab30c5a0a8727b09a47cb98408)] = true := by
  decide +kernel

private def c7_125 : run g7 7 65536 4096 cl7 8695 [
(8695,0x47ab2f359fa85a7b09a2fcb883f0),(8705,0x47ab2da59fa8417af9a17cb883d8),(8715,0x47ab2c159fa8287b099fecb883c0),(8725,0x479b2a959ea8107af99e6cb783a9),
(8735,0x479b29059fa7f77af99cecb78391),(8745,0x479b27759fa7de7af99b5cb78379),(8755,0x479b25e59ea7c67af999dcb68362)] = true := by
  decide +kernel

private def c7_126 : run g7 7 65536 4096 cl7 8765 [
(8765,0x479b24559ea7ad7ae9985cb6834a),(8775,0x479b22c59ea7947af996ccb58332),(8785,0x479b21359ea77c7ae9954cb5831a),(8795,0x479b1fa59ea7637ae993ccb48303),
(8805,0x479b1e159ea74a7ae9923cb482eb),(8815,0x478b1c959da7327ae990bcb482d3),(8825,0x478b1b059ea7197ad98f3cb382bc)] = true := by
  decide +kernel

private def c7_127 : run g7 7 65536 4096 cl7 8835 [
(8835,0x478b19759ea7007ae98dacb382a4),(8845,0x479b17e59da6e87ad98c2cb3828c),(8855,0x479b16559da6cf7ad98aacb28275),(8865,0x479b14c59da6b77ad9891cb2825d),
(8875,0x478b13459da69e7ad9879cb28245),(8885,0x478b11b59da6857ac9861cb1822e),(8895,0x478b10259da66d7ac9849cb18216)] = true := by
  decide +kernel

private def c7_128 : run g7 7 65536 4096 cl7 8905 [
(8905,0x478b0e959da6547ac9830cb181fe),(8915,0x478b0d059ca63c7ac9818cb081e7),(8925,0x478b0b759ca6237ac9800cb081cf),(8935,0x477b09f59da60a7ab97e8caf81b8),
(8945,0x478b08659ca5f27ab97d0caf81a0),(8955,0x478b06d59ca5d97ab97b7caf8188),(8965,0x478b05459ca5c17ab979fcae8171)] = true := by
  decide +kernel

private def c7_129 : run g7 7 65536 4096 cl7 8975 [
(8975,0x477b03c59ca5a87ab9787cae8159),(8985,0x477b02359ba5907aa976fcad8142),(8995,0x477b00a59ca5777aa9757cad812a),(9005,0x477aff159ba55f7aa973ecac8113),
(9015,0x477afd959ba5467aa9726cad80fb),(9025,0x477afc059ba52e7aa970ecac80e4),(9035,0x477afa759ba5157a996f6cac80cc)] = true := by
  decide +kernel

private def c7_130 : run g7 7 65536 4096 cl7 9045 [
(9045,0x477af8e59ba4fd7a996decab80b5),(9055,0x476af7659ba4e47a996c6cab809d),(9065,0x476af5d59aa4cc7a996adcaa8086),(9075,0x477af4459ba4b37a99695caa806e),
(9085,0x476af2c59aa49b7a9967dca98057),(9095,0x476af1359ba4827a89665ca9803f),(9105,0x476aefa59aa46a7a8964dca98028)] = true := by
  decide +kernel

private def c7_131 : run g7 7 65536 4096 cl7 9115 [
(9115,0x477aee159aa4517a89635ca98010),(9125,0x476aec959aa4397a8961dca87ff9),(9135,0x476aeb0599a4217a79605ca87fe1),(9145,0x476ae9759aa4087a795edca77fca),
(9155,0x476ae7f599a3f07a795d5ca77fb2),(9165,0x476ae6659aa3d77a795bcca77f9b),(9175,0x475ae4e599a3bf7a795a4ca67f84)] = true := by
  decide +kernel

private def c7_132 : run g7 7 65536 4096 cl7 9185 [
(9185,0x475ae3559aa3a67a7958cca67f6c),(9195,0x476ae1c599a38e7a79574ca57f55),(9205,0x475ae04599a3767a6955cca57f3d),(9215,0x475adeb599a35d7a69544ca57f26),
(9225,0x475add2599a3457a6952cca47f0f),(9235,0x475adba598a32d7a69514ca47ef7),(9245,0x475ada1599a3147a694fcca37ee0)] = true := by
  decide +kernel

private def c7_133 : run g7 7 65536 4096 cl7 9255 [
(9255,0x474ad89598a2fc7a594e4ca37ec9),(9265,0x475ad70599a2e37a594ccca37eb1),(9275,0x475ad57598a2cb7a594b4ca27e9a),(9285,0x474ad3f598a2b37a5949cca17e83),
(9295,0x475ad26598a29a7a59484ca27e6b),(9305,0x474ad0e598a2827a4946cca17e54),(9315,0x474acf5597a26a7a49454ca07e3d)] = true := by
  decide +kernel

private def c7_134 : run g7 7 65536 4096 cl7 9325 [
(9325,0x474acdd598a2517a4943cca17e25),(9335,0x474acc4597a2397a49424ca07e0e),(9345,0x473acac597a2217a4940cc9f7df7),(9355,0x474ac93597a2097a493f4ca07ddf),
(9365,0x474ac7a597a1f07a493dcc9f7dc8),(9375,0x474ac62597a1d87a293c5c9e7db1),(9385,0x474ac49596a1c07a293adc9e7d9a)] = true := by
  decide +kernel

private def c7_135 : run g7 7 65536 4096 cl7 9395 [
(9395,0x473ac31597a1a77a29395c9e7d82),(9405,0x474ac18596a18f7a2937dc9d7d6b),(9415,0x473ac00596a1777a29365c9d7d54),(9425,0x474abe7596a15f7a2934dc9c7d3d),
(9435,0x473abcf596a1467a29335c9b7d26),(9445,0x473abb6596a12e7a2931dc9c7d0e),(9455,0x473ab9e596a1167a29305c9b7cf7)] = true := by
  decide +kernel

private def c7_136 : run g7 7 65536 4096 cl7 9465 [
(9465,0x473ab85595a0fe7a292edc9b7ce0),(9475,0x473ab6d596a0e57a092d6c9a7cc9),(9485,0x472ab55596a0cd7a092bec997cb2),(9495,0x473ab3c595a0b57a092a6c9a7c9a),
(9505,0x472ab24595a09d7a0928ec997c83),(9515,0x473ab0b595a0857a09276c997c6c),(9525,0x472aaf3595a06c7a0925ec987c55)] = true := by
  decide +kernel

private def c7_137 : run g7 7 65536 4096 cl7 9535 [
(9535,0x472aada595a05479f9247c987c3e),(9545,0x472aac2595a03c79f922fc977c27),(9555,0x471aaaa594a02479f9217c977c10),(9565,0x472aa91594a00c79f91ffc977bf8),
(9575,0x471aa795949ff479f91e7c977be1),(9585,0x472aa605949fdb79e91d0c967bca),(9595,0x471aa485949fc379e91b8c967bb3)] = true := by
  decide +kernel

private def c7_138 : run g7 7 65536 4096 cl7 9605 [
(9605,0x471aa305949fab79e91a0c957b9c),(9615,0x472aa175949f9379e9188c957b85),(9625,0x471a9ff5939f7b79d9171c947b6e),(9635,0x472a9e65939f6379d9159c947b57),
(9645,0x471a9ce5939f4b79d9141c937b40),(9655,0x471a9b65939f3379d9129c937b29),(9665,0x471a99d5939f1a79d9112c927b12)] = true := by
  decide +kernel

private def c7_139 : run g7 7 65536 4096 cl7 9675 [
(9675,0x471a9855939f0279d90fac927afb),(9685,0x470a96d5939eea79d90e2c917ae4),(9695,0x471a9545939ed279d90cac917acd),(9705,0x471a93c5939eba79c90b3c907ab6),
(9715,0x470a9245929ea279c909bc907a9f),(9725,0x471a90b5929e8a79c9083c907a88),(9735,0x470a8f35929e7279b906cc8f7a71)] = true := by
  decide +kernel

private def c7_140 : run g7 7 65536 4096 cl7 9745 [
(9745,0x470a8db5929e5a79b9054c8f7a5a),(9755,0x470a8c35929e4279b903cc8e7a43),(9765,0x470a8aa5919e2a79b9025c8e7a2c),(9775,0x470a8925919e1279b900dc8e7a15),
(9785,0x46fa87a5919dfa79b8ff5c8d79fe),(9795,0x470a8615919de279a8fdec8d79e7),(9805,0x470a8495919dca79a8fc6c8d79d0)] = true := by
  decide +kernel

private def c7_141 : run g7 7 65536 4096 cl7 9815 [
(9815,0x46fa8315919db279a8faec8c79b9),(9825,0x46fa8195909d9a7998f97c8c79a2),(9835,0x470a8005909d8279a8f7fc8c798b),(9845,0x46fa7e85909d6a7998f68c8b7974),
(9855,0x46fa7d05909d527998f50c8b795d),(9865,0x46fa7b85909d3a7998f38c8b7946),(9875,0x46ea7a05909d227988f21c897930)] = true := by
  decide +kernel

private def c7_142 : run g7 7 65536 4096 cl7 9885 [
(9885,0x46fa7875909d0a7998f09c897919),(9895,0x46fa76f5909cf27988ef2c897902),(9905,0x46ea7575909cda7988edac8878eb),(9915,0x46ea73f5909cc27988ec2c8878d4),
(9925,0x46fa72658f9caa7978eabc8878bd),(9935,0x46ea70e58f9c927988e93c8878a6),(9945,0x46ea6f658f9c7a7978e7cc867890)] = true := by
  decide +kernel

private def c7_143 : run g7 7 65536 4096 cl7 9955 [
(9955,0x46ea6de58f9c627978e64c867879),(9965,0x46ea6c658f9c4a7968e4dc867862),(9975,0x46da6ae58e9c337978e35c86784b),(9985,0x46ea69558e9c1b7968e1ec857834),
(9995,0x46ea67d58e9c037968e06c84781e),(10005,0x46ea66558e9beb7968defc847807),(10015,0x46da64d58e9bd37968dd7c8477f0)] = true := by
  decide +kernel

private def c7_144 : run g7 7 65536 4096 cl7 10025 [
(10025,0x46da63558e9bbb7958dc0c8477d9),(10035,0x46da61d58e9ba37968da8c8277c3),(10045,0x46da60558e9b8b7958d91c8277ac),(10055,0x46da5ed58d9b747958d79c827795),
(10065,0x46da5d458d9b5c7948d62c82777e),(10075,0x46da5bc58d9b447958d4ac817768),(10085,0x46da5a458d9b2c7948d33c817751)] = true := by
  decide +kernel

private def c7_145 : run g7 7 65536 4096 cl7 10095 [
(10095,0x46da58c58d9b147938d1cc80773a),(10105,0x46da57458d9afc7948d04c807723),(10115,0x46ca55c58c9ae57938cedc7f770d),(10125,0x46ca54458c9acd7948cd5c7f76f6),
(10135,0x46ca52c58c9ab57938cbec7f76df),(10145,0x46ca51458c9a9d7938ca6c7e76c9),(10155,0x46ca4fc58d9a857938c8fc7e76b2)] = true := by
  decide +kernel

private def c7_146 : run g7 7 65536 4096 cl7 10165 [
(10165,0x46ca4e458c9a6e7928c78c7e769b),(10175,0x46ba4cc58c9a567928c60c7d7685),(10185,0x46ba4b458c9a3e7928c49c7c766e),(10195,0x46ba49c58c9a267918c32c7c7657),
(10205,0x46ba48458b9a0f7928c1ac7b7641),(10215,0x46ba46c58b99f77918c03c7b762a),(10225,0x46ba45458b99df7918becc7a7614)] = true := by
  decide +kernel

private def c7_147 : run g7 7 65536 4096 cl7 10235 [
(10235,0x46ba43c58b99c77918bd4c7a75fd),(10245,0x46ba42458a99b07908bbdc7a75e6),(10255,0x46ba40c58b99987908ba6c7975d0),(10265,0x46aa3f458b99807908b8ec7975b9),
(10275,0x46aa3dc58b99687908b77c7875a3),(10285,0x46aa3c458a995178f8b60c78758c),(10295,0x46aa3ac58a99397908b48c777576)] = true := by
  decide +kernel

private def c7_148 : run g7 7 65536 4096 cl7 10305 [
(10305,0x46aa39458a992178f8b31c77755f),(10315,0x46aa37c58a990a78f8b1ac777548),(10325,0x46aa36458a98f278f8b02c767532),(10335,0x46aa34c58a98da78f8aebc76751b),
(10345,0x46aa33458998c378e8ad4c757505),(10355,0x46aa31c58998ab78e8abdc7574ee),(10365,0x46aa30458a989378e8aa5c7474d8)] = true := by
  decide +kernel

private def c7_149 : run g7 7 65536 4096 cl7 10375 [
(10375,0x46aa2ec589987c78e8a8ec7474c1),(10385,0x46aa2d4589986478d8a77c7374ab),(10395,0x469a2bd589984c78d8a60c737494),(10405,0x469a2a5588983578d8a48c72747e),
(10415,0x469a28d589981d78d8a31c737467),(10425,0x469a275588980678d8a1ac727451),(10435,0x469a25d58897ee78c8a03c71743b)] = true := by
  decide +kernel

private def c7_150 : run g7 7 65536 4096 cl7 10445 [
(10445,0x469a24558897d678c89ecc717424),(10455,0x469a22d58897bf78c89d4c70740e),(10465,0x469a21558897a778c89bdc7073f7),(10475,0x468a1fe587979078c89a6c6f73e1),
(10485,0x468a1e6587977878b898fc6f73ca),(10495,0x468a1ce588976078b8978c6f73b4),(10505,0x468a1b6587974978a8961c6e739e)] = true := by
  decide +kernel

private def c7_151 : run g7 7 65536 4096 cl7 10515 [
(10515,0x468a19e587973178b8949c6e7387),(10525,0x468a186587971a78b8932c6d7371),(10535,0x467a16f587970278a891bc6c735b),(10545,0x468a15758696eb78a8904c6c7344),
(10555,0x468a13f58796d378a88edc6c732e),(10565,0x468a12758696bc78988d6c6c7317),(10575,0x468a10f58696a478988bfc6b7301)] = true := by
  decide +kernel

private def c7_152 : run g7 7 65536 4096 cl7 10585 [
(10585,0x467a0f8586968d78988a8c6a72eb),(10595,0x467a0e058696757898890c6a72d4),(10605,0x467a0c8585965e7898879c6a72be),(10615,0x467a0b058696467898862c6972a8),
(10625,0x466a099585962f788884bc687292),(10635,0x467a08158596177888834c68727b),(10645,0x467a0695859600788881dc687265)] = true := by
  decide +kernel

private def c7_153 : run g7 7 65536 4096 cl7 10655 [
(10655,0x467a05158595e87878806c67724f),(10665,0x466a03a58595d178787efc677238),(10675,0x466a02258595b978787d8c667222),(10685,0x466a00a58495a278787c1c66720c),
(10695,0x4679ff2585958a78687aac6571f6),(10705,0x4669fdb58495737868793c6571df),(10715,0x4669fc3584955c786877cc6471c9)] = true := by
  decide +kernel

private def c7_154 : run g7 7 65536 4096 cl7 10725 [
(10725,0x4669fab58495447868765c6471b3),(10735,0x4659f94583952d785874ec63719d),(10745,0x4659f7c58495157858737c627187),(10755,0x4669f6458394fe7858720c637170),
(10765,0x4659f4d58394e77858709c62715a),(10775,0x4659f3558394cf78586f2c617144),(10785,0x4659f1d58394b878486dbc61712e)] = true := by
  decide +kernel

private def c7_155 : run g7 7 65536 4096 cl7 10795 [
(10795,0x4659f0658394a078486c4c607118),(10805,0x4659eee583948978486adc617101),(10815,0x4659ed658294727848696c6070eb),(10825,0x4649ebf583945a784867fc5f70d5),
(10835,0x4659ea758294437848668c5f70bf),(10845,0x4659e8f582942c7838651c5e70a9),(10855,0x4649e785829414783863ac5d7093)] = true := by
  decide +kernel

private def c7_156 : run g7 7 65536 4096 cl7 10865 [
(10865,0x4649e6058293fd7828624c5d707d),(10875,0x4649e4958193e6782860dc5c7067),(10885,0x4649e3158293ce78285f6c5d7050),(10895,0x4649e1958193b778285dfc5c703a),
(10905,0x4649e0258193a078285c8c5c7024),(10915,0x4649dea581938878185b1c5b700e),(10925,0x4639dd35819371781859ac5b6ff8)] = true := by
  decide +kernel

private def c7_157 : run g7 7 65536 4096 cl7 10935 [
(10935,0x4649dbb581935a7818583c5a6fe2),(10945,0x4649da35809343780856dc596fcc),(10955,0x4639d8c581932b7808556c596fb6),(10965,0x4649d745809314780853fc586fa0),
(10975,0x4639d5d58092fd7808528c586f8a),(10985,0x4639d4557f92e67808511c576f74),(10995,0x4639d2e58092ce78084fac576f5e)] = true := by
  decide +kernel

private def c7_158 : run g7 7 65536 4096 cl7 11005 [
(11005,0x4639d1658092b777f84e4c566f48),(11015,0x4629cff57f92a077f84cdc566f32),(11025,0x4639ce757f928977f84b6c556f1c),(11035,0x4629cd057f927177f849fc556f06),
(11045,0x4629cb857f925a77f8488c556ef0),(11055,0x4629ca157f924377e8472c546eda),(11065,0x4629c8957e922c77e845bc546ec4)] = true := by
  decide +kernel

private def c7_159 : run g7 7 65536 4096 cl7 11075 [
(11075,0x4629c7257e921577e8444c536eae),(11085,0x4629c5a57f91fd77e842dc536e98),(11095,0x4619c4357e91e677d8417c526e82),(11105,0x4629c2b57e91cf77d8400c526e6c),
(11115,0x4619c1457e91b877d83e9c526e56),(11125,0x4629bfc57d91a177d83d2c516e40),(11135,0x4619be557d918a77c83bcc506e2b)] = true := by
  decide +kernel

private def c7_160 : run g7 7 65536 4096 cl7 11145 [
(11145,0x4619bce57e917277c83a5c4f6e15),(11155,0x4619bb657e915b77c838ec4f6dff),(11165,0x4619b9f57d914477b8378c4f6de9),(11175,0x4619b8757d912d77b8361c4e6dd3),
(11185,0x4609b7057d911677b834ac4e6dbd),(11195,0x4619b5857c90ff77a8334c4e6da7)] = true := by
  decide +kernel

private theorem q7_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 795) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 375 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 165 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 25 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c7_0 hk
      · rcases Nat.lt_or_ge d 95 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 25 + 10 * k := ⟨(d - 25) / 10, by omega, by omega⟩
          exact run_sound _ 25 k c7_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 95 + 10 * k := ⟨(d - 95) / 10, by omega, by omega⟩
          exact run_sound _ 95 k c7_2 hk
    · rcases Nat.lt_or_ge d 235 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 165 + 10 * k := ⟨(d - 165) / 10, by omega, by omega⟩
        exact run_sound _ 165 k c7_3 hk
      · rcases Nat.lt_or_ge d 305 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 235 + 10 * k := ⟨(d - 235) / 10, by omega, by omega⟩
          exact run_sound _ 235 k c7_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 305 + 10 * k := ⟨(d - 305) / 10, by omega, by omega⟩
          exact run_sound _ 305 k c7_5 hk
  · rcases Nat.lt_or_ge d 585 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 445 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 375 + 10 * k := ⟨(d - 375) / 10, by omega, by omega⟩
        exact run_sound _ 375 k c7_6 hk
      · rcases Nat.lt_or_ge d 515 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 445 + 10 * k := ⟨(d - 445) / 10, by omega, by omega⟩
          exact run_sound _ 445 k c7_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 515 + 10 * k := ⟨(d - 515) / 10, by omega, by omega⟩
          exact run_sound _ 515 k c7_8 hk
    · rcases Nat.lt_or_ge d 655 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 585 + 10 * k := ⟨(d - 585) / 10, by omega, by omega⟩
        exact run_sound _ 585 k c7_9 hk
      · rcases Nat.lt_or_ge d 725 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 655 + 10 * k := ⟨(d - 655) / 10, by omega, by omega⟩
          exact run_sound _ 655 k c7_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 725 + 10 * k := ⟨(d - 725) / 10, by omega, by omega⟩
          exact run_sound _ 725 k c7_11 hk

private theorem q7_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 795 ≤ d) (hd : d < 1625) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 1215 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 1005 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 865 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 795 + 10 * k := ⟨(d - 795) / 10, by omega, by omega⟩
        exact run_sound _ 795 k c7_12 hk
      · rcases Nat.lt_or_ge d 935 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 865 + 10 * k := ⟨(d - 865) / 10, by omega, by omega⟩
          exact run_sound _ 865 k c7_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 935 + 10 * k := ⟨(d - 935) / 10, by omega, by omega⟩
          exact run_sound _ 935 k c7_14 hk
    · rcases Nat.lt_or_ge d 1075 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1005 + 10 * k := ⟨(d - 1005) / 10, by omega, by omega⟩
        exact run_sound _ 1005 k c7_15 hk
      · rcases Nat.lt_or_ge d 1145 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1075 + 10 * k := ⟨(d - 1075) / 10, by omega, by omega⟩
          exact run_sound _ 1075 k c7_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1145 + 10 * k := ⟨(d - 1145) / 10, by omega, by omega⟩
          exact run_sound _ 1145 k c7_17 hk
  · rcases Nat.lt_or_ge d 1415 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 1285 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1215 + 10 * k := ⟨(d - 1215) / 10, by omega, by omega⟩
        exact run_sound _ 1215 k c7_18 hk
      · rcases Nat.lt_or_ge d 1355 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1285 + 10 * k := ⟨(d - 1285) / 10, by omega, by omega⟩
          exact run_sound _ 1285 k c7_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1355 + 10 * k := ⟨(d - 1355) / 10, by omega, by omega⟩
          exact run_sound _ 1355 k c7_20 hk
    · rcases Nat.lt_or_ge d 1485 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1415 + 10 * k := ⟨(d - 1415) / 10, by omega, by omega⟩
        exact run_sound _ 1415 k c7_21 hk
      · rcases Nat.lt_or_ge d 1555 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1485 + 10 * k := ⟨(d - 1485) / 10, by omega, by omega⟩
          exact run_sound _ 1485 k c7_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1555 + 10 * k := ⟨(d - 1555) / 10, by omega, by omega⟩
          exact run_sound _ 1555 k c7_23 hk

private theorem q7_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1625 ≤ d) (hd : d < 2465) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 2045 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 1835 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 1695 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1625 + 10 * k := ⟨(d - 1625) / 10, by omega, by omega⟩
        exact run_sound _ 1625 k c7_24 hk
      · rcases Nat.lt_or_ge d 1765 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1695 + 10 * k := ⟨(d - 1695) / 10, by omega, by omega⟩
          exact run_sound _ 1695 k c7_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1765 + 10 * k := ⟨(d - 1765) / 10, by omega, by omega⟩
          exact run_sound _ 1765 k c7_26 hk
    · rcases Nat.lt_or_ge d 1905 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1835 + 10 * k := ⟨(d - 1835) / 10, by omega, by omega⟩
        exact run_sound _ 1835 k c7_27 hk
      · rcases Nat.lt_or_ge d 1975 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1905 + 10 * k := ⟨(d - 1905) / 10, by omega, by omega⟩
          exact run_sound _ 1905 k c7_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 1975 + 10 * k := ⟨(d - 1975) / 10, by omega, by omega⟩
          exact run_sound _ 1975 k c7_29 hk
  · rcases Nat.lt_or_ge d 2255 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 2115 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2045 + 10 * k := ⟨(d - 2045) / 10, by omega, by omega⟩
        exact run_sound _ 2045 k c7_30 hk
      · rcases Nat.lt_or_ge d 2185 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2115 + 10 * k := ⟨(d - 2115) / 10, by omega, by omega⟩
          exact run_sound _ 2115 k c7_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2185 + 10 * k := ⟨(d - 2185) / 10, by omega, by omega⟩
          exact run_sound _ 2185 k c7_32 hk
    · rcases Nat.lt_or_ge d 2325 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2255 + 10 * k := ⟨(d - 2255) / 10, by omega, by omega⟩
        exact run_sound _ 2255 k c7_33 hk
      · rcases Nat.lt_or_ge d 2395 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2325 + 10 * k := ⟨(d - 2325) / 10, by omega, by omega⟩
          exact run_sound _ 2325 k c7_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2395 + 10 * k := ⟨(d - 2395) / 10, by omega, by omega⟩
          exact run_sound _ 2395 k c7_35 hk

private theorem q7_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 2465 ≤ d) (hd : d < 3305) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 2885 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 2675 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 2535 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2465 + 10 * k := ⟨(d - 2465) / 10, by omega, by omega⟩
        exact run_sound _ 2465 k c7_36 hk
      · rcases Nat.lt_or_ge d 2605 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2535 + 10 * k := ⟨(d - 2535) / 10, by omega, by omega⟩
          exact run_sound _ 2535 k c7_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2605 + 10 * k := ⟨(d - 2605) / 10, by omega, by omega⟩
          exact run_sound _ 2605 k c7_38 hk
    · rcases Nat.lt_or_ge d 2745 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2675 + 10 * k := ⟨(d - 2675) / 10, by omega, by omega⟩
        exact run_sound _ 2675 k c7_39 hk
      · rcases Nat.lt_or_ge d 2815 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2745 + 10 * k := ⟨(d - 2745) / 10, by omega, by omega⟩
          exact run_sound _ 2745 k c7_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2815 + 10 * k := ⟨(d - 2815) / 10, by omega, by omega⟩
          exact run_sound _ 2815 k c7_41 hk
  · rcases Nat.lt_or_ge d 3095 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 2955 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2885 + 10 * k := ⟨(d - 2885) / 10, by omega, by omega⟩
        exact run_sound _ 2885 k c7_42 hk
      · rcases Nat.lt_or_ge d 3025 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 2955 + 10 * k := ⟨(d - 2955) / 10, by omega, by omega⟩
          exact run_sound _ 2955 k c7_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3025 + 10 * k := ⟨(d - 3025) / 10, by omega, by omega⟩
          exact run_sound _ 3025 k c7_44 hk
    · rcases Nat.lt_or_ge d 3165 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3095 + 10 * k := ⟨(d - 3095) / 10, by omega, by omega⟩
        exact run_sound _ 3095 k c7_45 hk
      · rcases Nat.lt_or_ge d 3235 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3165 + 10 * k := ⟨(d - 3165) / 10, by omega, by omega⟩
          exact run_sound _ 3165 k c7_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3235 + 10 * k := ⟨(d - 3235) / 10, by omega, by omega⟩
          exact run_sound _ 3235 k c7_47 hk

private theorem q7_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3305 ≤ d) (hd : d < 4145) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 3725 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 3515 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 3375 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3305 + 10 * k := ⟨(d - 3305) / 10, by omega, by omega⟩
        exact run_sound _ 3305 k c7_48 hk
      · rcases Nat.lt_or_ge d 3445 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3375 + 10 * k := ⟨(d - 3375) / 10, by omega, by omega⟩
          exact run_sound _ 3375 k c7_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3445 + 10 * k := ⟨(d - 3445) / 10, by omega, by omega⟩
          exact run_sound _ 3445 k c7_50 hk
    · rcases Nat.lt_or_ge d 3585 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3515 + 10 * k := ⟨(d - 3515) / 10, by omega, by omega⟩
        exact run_sound _ 3515 k c7_51 hk
      · rcases Nat.lt_or_ge d 3655 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3585 + 10 * k := ⟨(d - 3585) / 10, by omega, by omega⟩
          exact run_sound _ 3585 k c7_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3655 + 10 * k := ⟨(d - 3655) / 10, by omega, by omega⟩
          exact run_sound _ 3655 k c7_53 hk
  · rcases Nat.lt_or_ge d 3935 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 3795 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3725 + 10 * k := ⟨(d - 3725) / 10, by omega, by omega⟩
        exact run_sound _ 3725 k c7_54 hk
      · rcases Nat.lt_or_ge d 3865 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3795 + 10 * k := ⟨(d - 3795) / 10, by omega, by omega⟩
          exact run_sound _ 3795 k c7_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3865 + 10 * k := ⟨(d - 3865) / 10, by omega, by omega⟩
          exact run_sound _ 3865 k c7_56 hk
    · rcases Nat.lt_or_ge d 4005 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 3935 + 10 * k := ⟨(d - 3935) / 10, by omega, by omega⟩
        exact run_sound _ 3935 k c7_57 hk
      · rcases Nat.lt_or_ge d 4075 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4005 + 10 * k := ⟨(d - 4005) / 10, by omega, by omega⟩
          exact run_sound _ 4005 k c7_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4075 + 10 * k := ⟨(d - 4075) / 10, by omega, by omega⟩
          exact run_sound _ 4075 k c7_59 hk

private theorem q7_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4145 ≤ d) (hd : d < 4985) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 4565 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 4355 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 4215 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4145 + 10 * k := ⟨(d - 4145) / 10, by omega, by omega⟩
        exact run_sound _ 4145 k c7_60 hk
      · rcases Nat.lt_or_ge d 4285 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4215 + 10 * k := ⟨(d - 4215) / 10, by omega, by omega⟩
          exact run_sound _ 4215 k c7_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4285 + 10 * k := ⟨(d - 4285) / 10, by omega, by omega⟩
          exact run_sound _ 4285 k c7_62 hk
    · rcases Nat.lt_or_ge d 4425 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4355 + 10 * k := ⟨(d - 4355) / 10, by omega, by omega⟩
        exact run_sound _ 4355 k c7_63 hk
      · rcases Nat.lt_or_ge d 4495 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4425 + 10 * k := ⟨(d - 4425) / 10, by omega, by omega⟩
          exact run_sound _ 4425 k c7_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4495 + 10 * k := ⟨(d - 4495) / 10, by omega, by omega⟩
          exact run_sound _ 4495 k c7_65 hk
  · rcases Nat.lt_or_ge d 4775 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 4635 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4565 + 10 * k := ⟨(d - 4565) / 10, by omega, by omega⟩
        exact run_sound _ 4565 k c7_66 hk
      · rcases Nat.lt_or_ge d 4705 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4635 + 10 * k := ⟨(d - 4635) / 10, by omega, by omega⟩
          exact run_sound _ 4635 k c7_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4705 + 10 * k := ⟨(d - 4705) / 10, by omega, by omega⟩
          exact run_sound _ 4705 k c7_68 hk
    · rcases Nat.lt_or_ge d 4845 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4775 + 10 * k := ⟨(d - 4775) / 10, by omega, by omega⟩
        exact run_sound _ 4775 k c7_69 hk
      · rcases Nat.lt_or_ge d 4915 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4845 + 10 * k := ⟨(d - 4845) / 10, by omega, by omega⟩
          exact run_sound _ 4845 k c7_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4915 + 10 * k := ⟨(d - 4915) / 10, by omega, by omega⟩
          exact run_sound _ 4915 k c7_71 hk

private theorem q7_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4985 ≤ d) (hd : d < 5825) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 5405 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 5195 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 5055 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 4985 + 10 * k := ⟨(d - 4985) / 10, by omega, by omega⟩
        exact run_sound _ 4985 k c7_72 hk
      · rcases Nat.lt_or_ge d 5125 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5055 + 10 * k := ⟨(d - 5055) / 10, by omega, by omega⟩
          exact run_sound _ 5055 k c7_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5125 + 10 * k := ⟨(d - 5125) / 10, by omega, by omega⟩
          exact run_sound _ 5125 k c7_74 hk
    · rcases Nat.lt_or_ge d 5265 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5195 + 10 * k := ⟨(d - 5195) / 10, by omega, by omega⟩
        exact run_sound _ 5195 k c7_75 hk
      · rcases Nat.lt_or_ge d 5335 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5265 + 10 * k := ⟨(d - 5265) / 10, by omega, by omega⟩
          exact run_sound _ 5265 k c7_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5335 + 10 * k := ⟨(d - 5335) / 10, by omega, by omega⟩
          exact run_sound _ 5335 k c7_77 hk
  · rcases Nat.lt_or_ge d 5615 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 5475 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5405 + 10 * k := ⟨(d - 5405) / 10, by omega, by omega⟩
        exact run_sound _ 5405 k c7_78 hk
      · rcases Nat.lt_or_ge d 5545 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5475 + 10 * k := ⟨(d - 5475) / 10, by omega, by omega⟩
          exact run_sound _ 5475 k c7_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5545 + 10 * k := ⟨(d - 5545) / 10, by omega, by omega⟩
          exact run_sound _ 5545 k c7_80 hk
    · rcases Nat.lt_or_ge d 5685 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5615 + 10 * k := ⟨(d - 5615) / 10, by omega, by omega⟩
        exact run_sound _ 5615 k c7_81 hk
      · rcases Nat.lt_or_ge d 5755 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5685 + 10 * k := ⟨(d - 5685) / 10, by omega, by omega⟩
          exact run_sound _ 5685 k c7_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5755 + 10 * k := ⟨(d - 5755) / 10, by omega, by omega⟩
          exact run_sound _ 5755 k c7_83 hk

private theorem q7_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5825 ≤ d) (hd : d < 6665) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 6245 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 6035 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 5895 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5825 + 10 * k := ⟨(d - 5825) / 10, by omega, by omega⟩
        exact run_sound _ 5825 k c7_84 hk
      · rcases Nat.lt_or_ge d 5965 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5895 + 10 * k := ⟨(d - 5895) / 10, by omega, by omega⟩
          exact run_sound _ 5895 k c7_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 5965 + 10 * k := ⟨(d - 5965) / 10, by omega, by omega⟩
          exact run_sound _ 5965 k c7_86 hk
    · rcases Nat.lt_or_ge d 6105 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6035 + 10 * k := ⟨(d - 6035) / 10, by omega, by omega⟩
        exact run_sound _ 6035 k c7_87 hk
      · rcases Nat.lt_or_ge d 6175 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6105 + 10 * k := ⟨(d - 6105) / 10, by omega, by omega⟩
          exact run_sound _ 6105 k c7_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6175 + 10 * k := ⟨(d - 6175) / 10, by omega, by omega⟩
          exact run_sound _ 6175 k c7_89 hk
  · rcases Nat.lt_or_ge d 6455 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 6315 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6245 + 10 * k := ⟨(d - 6245) / 10, by omega, by omega⟩
        exact run_sound _ 6245 k c7_90 hk
      · rcases Nat.lt_or_ge d 6385 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6315 + 10 * k := ⟨(d - 6315) / 10, by omega, by omega⟩
          exact run_sound _ 6315 k c7_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6385 + 10 * k := ⟨(d - 6385) / 10, by omega, by omega⟩
          exact run_sound _ 6385 k c7_92 hk
    · rcases Nat.lt_or_ge d 6525 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6455 + 10 * k := ⟨(d - 6455) / 10, by omega, by omega⟩
        exact run_sound _ 6455 k c7_93 hk
      · rcases Nat.lt_or_ge d 6595 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6525 + 10 * k := ⟨(d - 6525) / 10, by omega, by omega⟩
          exact run_sound _ 6525 k c7_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6595 + 10 * k := ⟨(d - 6595) / 10, by omega, by omega⟩
          exact run_sound _ 6595 k c7_95 hk

private theorem q7_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6665 ≤ d) (hd : d < 7505) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 7085 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 6875 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 6735 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6665 + 10 * k := ⟨(d - 6665) / 10, by omega, by omega⟩
        exact run_sound _ 6665 k c7_96 hk
      · rcases Nat.lt_or_ge d 6805 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6735 + 10 * k := ⟨(d - 6735) / 10, by omega, by omega⟩
          exact run_sound _ 6735 k c7_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6805 + 10 * k := ⟨(d - 6805) / 10, by omega, by omega⟩
          exact run_sound _ 6805 k c7_98 hk
    · rcases Nat.lt_or_ge d 6945 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6875 + 10 * k := ⟨(d - 6875) / 10, by omega, by omega⟩
        exact run_sound _ 6875 k c7_99 hk
      · rcases Nat.lt_or_ge d 7015 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 6945 + 10 * k := ⟨(d - 6945) / 10, by omega, by omega⟩
          exact run_sound _ 6945 k c7_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7015 + 10 * k := ⟨(d - 7015) / 10, by omega, by omega⟩
          exact run_sound _ 7015 k c7_101 hk
  · rcases Nat.lt_or_ge d 7295 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 7155 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7085 + 10 * k := ⟨(d - 7085) / 10, by omega, by omega⟩
        exact run_sound _ 7085 k c7_102 hk
      · rcases Nat.lt_or_ge d 7225 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7155 + 10 * k := ⟨(d - 7155) / 10, by omega, by omega⟩
          exact run_sound _ 7155 k c7_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7225 + 10 * k := ⟨(d - 7225) / 10, by omega, by omega⟩
          exact run_sound _ 7225 k c7_104 hk
    · rcases Nat.lt_or_ge d 7365 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7295 + 10 * k := ⟨(d - 7295) / 10, by omega, by omega⟩
        exact run_sound _ 7295 k c7_105 hk
      · rcases Nat.lt_or_ge d 7435 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7365 + 10 * k := ⟨(d - 7365) / 10, by omega, by omega⟩
          exact run_sound _ 7365 k c7_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7435 + 10 * k := ⟨(d - 7435) / 10, by omega, by omega⟩
          exact run_sound _ 7435 k c7_107 hk

private theorem q7_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 7505 ≤ d) (hd : d < 8345) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 7925 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 7715 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 7575 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7505 + 10 * k := ⟨(d - 7505) / 10, by omega, by omega⟩
        exact run_sound _ 7505 k c7_108 hk
      · rcases Nat.lt_or_ge d 7645 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7575 + 10 * k := ⟨(d - 7575) / 10, by omega, by omega⟩
          exact run_sound _ 7575 k c7_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7645 + 10 * k := ⟨(d - 7645) / 10, by omega, by omega⟩
          exact run_sound _ 7645 k c7_110 hk
    · rcases Nat.lt_or_ge d 7785 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7715 + 10 * k := ⟨(d - 7715) / 10, by omega, by omega⟩
        exact run_sound _ 7715 k c7_111 hk
      · rcases Nat.lt_or_ge d 7855 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7785 + 10 * k := ⟨(d - 7785) / 10, by omega, by omega⟩
          exact run_sound _ 7785 k c7_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7855 + 10 * k := ⟨(d - 7855) / 10, by omega, by omega⟩
          exact run_sound _ 7855 k c7_113 hk
  · rcases Nat.lt_or_ge d 8135 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 7995 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7925 + 10 * k := ⟨(d - 7925) / 10, by omega, by omega⟩
        exact run_sound _ 7925 k c7_114 hk
      · rcases Nat.lt_or_ge d 8065 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 7995 + 10 * k := ⟨(d - 7995) / 10, by omega, by omega⟩
          exact run_sound _ 7995 k c7_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8065 + 10 * k := ⟨(d - 8065) / 10, by omega, by omega⟩
          exact run_sound _ 8065 k c7_116 hk
    · rcases Nat.lt_or_ge d 8205 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8135 + 10 * k := ⟨(d - 8135) / 10, by omega, by omega⟩
        exact run_sound _ 8135 k c7_117 hk
      · rcases Nat.lt_or_ge d 8275 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8205 + 10 * k := ⟨(d - 8205) / 10, by omega, by omega⟩
          exact run_sound _ 8205 k c7_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8275 + 10 * k := ⟨(d - 8275) / 10, by omega, by omega⟩
          exact run_sound _ 8275 k c7_119 hk

private theorem q7_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 8345 ≤ d) (hd : d < 9185) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 8765 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 8555 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 8415 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8345 + 10 * k := ⟨(d - 8345) / 10, by omega, by omega⟩
        exact run_sound _ 8345 k c7_120 hk
      · rcases Nat.lt_or_ge d 8485 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8415 + 10 * k := ⟨(d - 8415) / 10, by omega, by omega⟩
          exact run_sound _ 8415 k c7_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8485 + 10 * k := ⟨(d - 8485) / 10, by omega, by omega⟩
          exact run_sound _ 8485 k c7_122 hk
    · rcases Nat.lt_or_ge d 8625 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8555 + 10 * k := ⟨(d - 8555) / 10, by omega, by omega⟩
        exact run_sound _ 8555 k c7_123 hk
      · rcases Nat.lt_or_ge d 8695 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8625 + 10 * k := ⟨(d - 8625) / 10, by omega, by omega⟩
          exact run_sound _ 8625 k c7_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8695 + 10 * k := ⟨(d - 8695) / 10, by omega, by omega⟩
          exact run_sound _ 8695 k c7_125 hk
  · rcases Nat.lt_or_ge d 8975 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 8835 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8765 + 10 * k := ⟨(d - 8765) / 10, by omega, by omega⟩
        exact run_sound _ 8765 k c7_126 hk
      · rcases Nat.lt_or_ge d 8905 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8835 + 10 * k := ⟨(d - 8835) / 10, by omega, by omega⟩
          exact run_sound _ 8835 k c7_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8905 + 10 * k := ⟨(d - 8905) / 10, by omega, by omega⟩
          exact run_sound _ 8905 k c7_128 hk
    · rcases Nat.lt_or_ge d 9045 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 8975 + 10 * k := ⟨(d - 8975) / 10, by omega, by omega⟩
        exact run_sound _ 8975 k c7_129 hk
      · rcases Nat.lt_or_ge d 9115 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9045 + 10 * k := ⟨(d - 9045) / 10, by omega, by omega⟩
          exact run_sound _ 9045 k c7_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9115 + 10 * k := ⟨(d - 9115) / 10, by omega, by omega⟩
          exact run_sound _ 9115 k c7_131 hk

private theorem q7_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9185 ≤ d) (hd : d < 10025) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 9605 with hx132_144 | hx132_144
  · rcases Nat.lt_or_ge d 9395 with hx132_138 | hx132_138
    · rcases Nat.lt_or_ge d 9255 with hx132_135 | hx132_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9185 + 10 * k := ⟨(d - 9185) / 10, by omega, by omega⟩
        exact run_sound _ 9185 k c7_132 hk
      · rcases Nat.lt_or_ge d 9325 with hx133_135 | hx133_135
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9255 + 10 * k := ⟨(d - 9255) / 10, by omega, by omega⟩
          exact run_sound _ 9255 k c7_133 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9325 + 10 * k := ⟨(d - 9325) / 10, by omega, by omega⟩
          exact run_sound _ 9325 k c7_134 hk
    · rcases Nat.lt_or_ge d 9465 with hx135_138 | hx135_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9395 + 10 * k := ⟨(d - 9395) / 10, by omega, by omega⟩
        exact run_sound _ 9395 k c7_135 hk
      · rcases Nat.lt_or_ge d 9535 with hx136_138 | hx136_138
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9465 + 10 * k := ⟨(d - 9465) / 10, by omega, by omega⟩
          exact run_sound _ 9465 k c7_136 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9535 + 10 * k := ⟨(d - 9535) / 10, by omega, by omega⟩
          exact run_sound _ 9535 k c7_137 hk
  · rcases Nat.lt_or_ge d 9815 with hx138_144 | hx138_144
    · rcases Nat.lt_or_ge d 9675 with hx138_141 | hx138_141
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9605 + 10 * k := ⟨(d - 9605) / 10, by omega, by omega⟩
        exact run_sound _ 9605 k c7_138 hk
      · rcases Nat.lt_or_ge d 9745 with hx139_141 | hx139_141
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9675 + 10 * k := ⟨(d - 9675) / 10, by omega, by omega⟩
          exact run_sound _ 9675 k c7_139 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9745 + 10 * k := ⟨(d - 9745) / 10, by omega, by omega⟩
          exact run_sound _ 9745 k c7_140 hk
    · rcases Nat.lt_or_ge d 9885 with hx141_144 | hx141_144
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9815 + 10 * k := ⟨(d - 9815) / 10, by omega, by omega⟩
        exact run_sound _ 9815 k c7_141 hk
      · rcases Nat.lt_or_ge d 9955 with hx142_144 | hx142_144
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9885 + 10 * k := ⟨(d - 9885) / 10, by omega, by omega⟩
          exact run_sound _ 9885 k c7_142 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 9955 + 10 * k := ⟨(d - 9955) / 10, by omega, by omega⟩
          exact run_sound _ 9955 k c7_143 hk

private theorem q7_12 {d : ℕ} (hd10 : d % 10 = 5) (hl : 10025 ≤ d) (hd : d < 10865) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 10445 with hx144_156 | hx144_156
  · rcases Nat.lt_or_ge d 10235 with hx144_150 | hx144_150
    · rcases Nat.lt_or_ge d 10095 with hx144_147 | hx144_147
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10025 + 10 * k := ⟨(d - 10025) / 10, by omega, by omega⟩
        exact run_sound _ 10025 k c7_144 hk
      · rcases Nat.lt_or_ge d 10165 with hx145_147 | hx145_147
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10095 + 10 * k := ⟨(d - 10095) / 10, by omega, by omega⟩
          exact run_sound _ 10095 k c7_145 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10165 + 10 * k := ⟨(d - 10165) / 10, by omega, by omega⟩
          exact run_sound _ 10165 k c7_146 hk
    · rcases Nat.lt_or_ge d 10305 with hx147_150 | hx147_150
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10235 + 10 * k := ⟨(d - 10235) / 10, by omega, by omega⟩
        exact run_sound _ 10235 k c7_147 hk
      · rcases Nat.lt_or_ge d 10375 with hx148_150 | hx148_150
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10305 + 10 * k := ⟨(d - 10305) / 10, by omega, by omega⟩
          exact run_sound _ 10305 k c7_148 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10375 + 10 * k := ⟨(d - 10375) / 10, by omega, by omega⟩
          exact run_sound _ 10375 k c7_149 hk
  · rcases Nat.lt_or_ge d 10655 with hx150_156 | hx150_156
    · rcases Nat.lt_or_ge d 10515 with hx150_153 | hx150_153
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10445 + 10 * k := ⟨(d - 10445) / 10, by omega, by omega⟩
        exact run_sound _ 10445 k c7_150 hk
      · rcases Nat.lt_or_ge d 10585 with hx151_153 | hx151_153
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10515 + 10 * k := ⟨(d - 10515) / 10, by omega, by omega⟩
          exact run_sound _ 10515 k c7_151 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10585 + 10 * k := ⟨(d - 10585) / 10, by omega, by omega⟩
          exact run_sound _ 10585 k c7_152 hk
    · rcases Nat.lt_or_ge d 10725 with hx153_156 | hx153_156
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10655 + 10 * k := ⟨(d - 10655) / 10, by omega, by omega⟩
        exact run_sound _ 10655 k c7_153 hk
      · rcases Nat.lt_or_ge d 10795 with hx154_156 | hx154_156
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10725 + 10 * k := ⟨(d - 10725) / 10, by omega, by omega⟩
          exact run_sound _ 10725 k c7_154 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10795 + 10 * k := ⟨(d - 10795) / 10, by omega, by omega⟩
          exact run_sound _ 10795 k c7_155 hk

private theorem q7_13 {d : ℕ} (hd10 : d % 10 = 5) (hl : 10865 ≤ d) (hd : d < 11205) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 11005 with hx156_161 | hx156_161
  · rcases Nat.lt_or_ge d 10935 with hx156_158 | hx156_158
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10865 + 10 * k := ⟨(d - 10865) / 10, by omega, by omega⟩
      exact run_sound _ 10865 k c7_156 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 10935 + 10 * k := ⟨(d - 10935) / 10, by omega, by omega⟩
      exact run_sound _ 10935 k c7_157 hk
  · rcases Nat.lt_or_ge d 11075 with hx158_161 | hx158_161
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11005 + 10 * k := ⟨(d - 11005) / 10, by omega, by omega⟩
      exact run_sound _ 11005 k c7_158 hk
    · rcases Nat.lt_or_ge d 11145 with hx159_161 | hx159_161
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11075 + 10 * k := ⟨(d - 11075) / 10, by omega, by omega⟩
        exact run_sound _ 11075 k c7_159 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 11145 + 10 * k := ⟨(d - 11145) / 10, by omega, by omega⟩
        exact run_sound _ 11145 k c7_160 hk

theorem r7 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((7 - 1) * d - 1) ^ 2) (h1 : 10 ^ 33 ≤ pr 7 a d) (h2 : pr 7 a d < 10 ^ 34) (hd : d < 11205) :
    ¬ IsPalindrome (pr 7 a d) := by
  have key : ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
    rcases Nat.lt_or_ge d 5825 with hx0_14 | hx0_14
    · rcases Nat.lt_or_ge d 2465 with hx0_7 | hx0_7
      · rcases Nat.lt_or_ge d 795 with hx0_3 | hx0_3
        · exact q7_0 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 1625 with hx1_3 | hx1_3
          · exact q7_1 hd10 (by omega) (by omega)
          · exact q7_2 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 4145 with hx3_7 | hx3_7
        · rcases Nat.lt_or_ge d 3305 with hx3_5 | hx3_5
          · exact q7_3 hd10 (by omega) (by omega)
          · exact q7_4 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 4985 with hx5_7 | hx5_7
          · exact q7_5 hd10 (by omega) (by omega)
          · exact q7_6 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 8345 with hx7_14 | hx7_14
      · rcases Nat.lt_or_ge d 6665 with hx7_10 | hx7_10
        · exact q7_7 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 7505 with hx8_10 | hx8_10
          · exact q7_8 hd10 (by omega) (by omega)
          · exact q7_9 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 10025 with hx10_14 | hx10_14
        · rcases Nat.lt_or_ge d 9185 with hx10_12 | hx10_12
          · exact q7_10 hd10 (by omega) (by omega)
          · exact q7_11 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 10865 with hx12_14 | hx12_14
          · exact q7_12 hd10 (by omega) (by omega)
          · exact q7_13 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e7 cov7 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a d ha hd10 ha5 hw hs P h1 h2 hpal
  change 10 ^ 33 ≤ ∏ i ∈ range 7, (a + i * d) at h1
  change ∏ i ∈ range 7, (a + i * d) < 10 ^ 34 at h2
  change IsPalindrome (∏ i ∈ range 7, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r7 ha hd10 ha5 hw h1 h2 hs hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.result
