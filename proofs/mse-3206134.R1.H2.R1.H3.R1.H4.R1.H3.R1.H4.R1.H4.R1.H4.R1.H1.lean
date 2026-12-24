import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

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

def cl7 : List (ℕ × ℕ) := [(33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov7 : Cov 7 32 1 cl7 := by
  unfold Cov cl7
  decide +kernel

private def c7_0 : run g7 7 4096 256 cl7 5 [
(5,0xd2000d2000d2000d2),(15,0x7bc007bc007bc007bc)] = true := by
  decide +kernel

private def c7_1 : run g7 7 65536 4096 cl7 25 [
(25,0x15ae00015ae00015ae00015ae),(35,0x2aa80002aa80002aa80002aa8),(45,0x46aa00046aa00046aa00046aa),(55,0x69b400069b400069b400069b4),
(65,0x93c600093c600093c600093c6),(75,0x1c8c318430bb345bfb09f9969fe3),(85,0x354c2fa431bb165c0b0819969fc5),(95,0x353c2dd430baf95c0b0639969fa7),
(105,0x353c2bf430badb5c0b0459969f89),(115,0x353c2a1430babd5c0b0279969f6b),(125,0x353c283430ba9f5c0b0099969f4d),(135,0x353c265430ba815c0afeb9979f2f),
(145,0x353c247430ba635c0afcd9979f11),(155,0x353c229430ba455c0afaf9969ef4)] = true := by
  decide +kernel

private def c7_2 : run g7 7 65536 4096 cl7 165 [
(165,0x354c20b430ba275bfaf929969ed6),(175,0x354c1ed430ba095c0af749969eb8),(185,0x353c1d0430b9ec5c0af569969e9a),(195,0x353c1b2430b9ce5c0af389979e7c),
(205,0x353c194430b9b05c0af1a9969e5f),(215,0x353c176430b9925c0aefc9969e41),(225,0x353c158430b9745bfaedf9969e23),(235,0x354c13a430b9565c0aec19969e05),
(245,0x353c11d430b9395c0aea39979de7)] = true := by
  decide +kernel

private def c7_3 : run g7 7 65536 4096 cl7 255 [
(255,0x353c0ff430b91b5c0ae859969dca),(265,0x353c0e1430b8fd5c0ae679969dac),(275,0x353c0c3430b8df5bfae4a9969d8e),(285,0x354c0a5430b8c25c0ae2c9969d70),
(295,0x353c088430b8a45c0ae0e9969d53),(305,0x353c06a430b8865c0adf09969d35),(315,0x353c04c430b8685bfadd39969d17),(325,0x354c02e430b84b5c0adb59969cfa),
(335,0x353c011430b82d5c0ad979969cdc)] = true := by
  decide +kernel

private def c7_4 : run g7 7 65536 4096 cl7 345 [
(345,0x353bff3430b80f5bfad7a9969cbe),(355,0x353bfd5430b7f15c0ad5c9969ca1),(365,0x353bfb8430b7d45c0ad3e9969c83),(375,0x353bf9a430b7b65bfad219969c65),
(385,0x353bf7c430b7985c0ad039969c48),(395,0x354bf5e430b77b5c0ace59969c2a),(405,0x353bf41430b75d5bfacc89969c0c),(415,0x353bf23430b73f5c0acaa9969bef),
(425,0x354bf05430b7225c0ac8c9969bd1)] = true := by
  decide +kernel

private def c7_5 : run g7 7 65536 4096 cl7 435 [
(435,0x353bee8430b7045bfac6f9959bb4),(445,0x353beca430b6e65c0ac519969b96),(455,0x354beac430b6c95c0ac339959b79),(465,0x353be8f430b6ab5bfac169969b5b),
(475,0x353be7142fb68e5c0abf89969b3d),(485,0x353be54430b6705bfabdb9969b20),(495,0x353be36430b6525c0abbd9969b02),(505,0x353be18430b6355bfaba09959ae5),
(515,0x353bdfb430b6175c0ab829969ac7)] = true := by
  decide +kernel

private def c7_6 : run g7 7 65536 4096 cl7 525 [
(525,0x353bddd42fb5fa5bfab659959aaa),(535,0x353bdc0430b5dc5bfab479969a8c),(545,0x353bda2430b5be5c0ab299959a6f),(555,0x354bd84430b5a15bfab0c9969a51),
(565,0x353bd67430b5835c0aaee9959a34),(575,0x353bd49430b5665bfaad19959a17),(585,0x353bd2c430b5485c0aab399599f9),(595,0x353bd0e430b52b5bfaa9699599dc),
(605,0x353bcf1430b50d5c0aa7899699be)] = true := by
  decide +kernel

private def c7_7 : run g7 7 65536 4096 cl7 615 [
(615,0x353bcd3430b4f05bfaa5b99599a1),(625,0x353bcb6430b4d25bfaa3e9969983),(635,0x353bc98430b4b55bfaa209959966),(645,0x353bc7b430b4975bfaa039959949),
(655,0x353bc5d430b47a5c0a9e5995992b),(665,0x353bc4042fb45d5bfa9c8995990e),(675,0x353bc22430b43f5c0a9aa99598f1),(685,0x353bc0542fb4225bfa98d99598d3),
(695,0x353bbe7430b4045bfa97099598b6)] = true := by
  decide +kernel

private def c7_8 : run g7 7 65536 4096 cl7 705 [
(705,0x353bbca42fb3e75bfa9529959899),(715,0x353bbad430b3c95bfa935995987b),(725,0x353bb8f430b3ac5bfa918995985e),(735,0x353bb7242fb38f5bfa8fa9959841),
(745,0x353bb54430b3715bfa8dd9959823),(755,0x353bb3742fb3545c0a8bf9959806),(765,0x352bb1a430b3365bfa8a299597e9),(775,0x353bafc430b3195bfa88599497cc),
(785,0x353badf42fb2fc5bfa86899597ae)] = true := by
  decide +kernel

private def c7_9 : run g7 7 65536 4096 cl7 795 [
(795,0x353bac1430b2de5bfa84a9959791),(805,0x353baa4430b2c15bfa82d9949774),(815,0x353ba8742fb2a45bfa8109949757),(825,0x353ba69430b2865bfa7f2994973a),
(835,0x353ba4c430b2695bfa7d5995971c),(845,0x352ba2f42fb24c5bfa7b899596ff),(855,0x353ba1142fb22f5bea79b99496e2),(865,0x353b9f4430b2115bfa77d99496c5),
(875,0x353b9d742fb1f45bfa76099496a8)] = true := by
  decide +kernel

private def c7_10 : run g7 7 65536 4096 cl7 885 [
(885,0x353b9b942fb1d75bfa743994968b),(895,0x353b99c430b1b95bea726995966d),(905,0x353b97f430b19c5bfa7089949650),(915,0x352b96242fb17f5bfa6eb9949633),
(925,0x353b94442fb1625bfa6ce9949616),(935,0x353b927430b1445bfa6b199495f9),(945,0x353b90a430b1275bea69499495dc),(955,0x352b8ed42fb10a5bea67799495bf),
(965,0x353b8cf42fb0ed5bfa65999395a2)] = true := by
  decide +kernel

private def c7_11 : run g7 7 65536 4096 cl7 975 [
(975,0x353b8b242fb0d05bfa63c9939585),(985,0x353b895430b0b25bfa61f9939568),(995,0x352b87842fb0955bea602993954b),(1005,0x353b85a42fb0785bea5e5993952e),
(1015,0x353b83d42fb05b5bea5c89939511),(1025,0x353b82042fb03e5bea5ab99394f4),(1035,0x352b80342fb0215bea58e99394d7),(1045,0x352b7e642fb0045bfa57099394ba),
(1055,0x352b7c942fafe65bfa553993949d)] = true := by
  decide +kernel

private def c7_12 : run g7 7 65536 4096 cl7 1065 [
(1065,0x353b7ab42fafc95bfa5369939480),(1075,0x353b78e42fafac5bfa5199939463),(1085,0x353b77142faf8f5bea4fc9939446),(1095,0x353b75442faf725bea4df9939429),
(1105,0x352b73742faf555bea4c2993940c),(1115,0x352b71a42faf385bea4a599393ef),(1125,0x352b6fd42faf1b5bea48899393d2),(1135,0x352b6e042faefe5bea46b99393b5),
(1145,0x353b6c242faee15bea44e9939398)] = true := by
  decide +kernel

private def c7_13 : run g7 7 65536 4096 cl7 1155 [
(1155,0x353b6a542eaec45bea431993937b),(1165,0x353b68842eaea75bea414993935e),(1175,0x353b66b42eae8a5bea3f79929342),(1185,0x353b64e42fae6c5bea3da9929325),
(1195,0x352b63142fae4f5bea3bd9929308),(1205,0x352b61442fae325bea3a099292eb),(1215,0x352b5f742fae155bea38399292ce),(1225,0x352b5da42fadf85bea36699392b1),
(1235,0x352b5bd42eaddc5bda34a9929295)] = true := by
  decide +kernel

private def c7_14 : run g7 7 65536 4096 cl7 1245 [
(1245,0x352b5a042eadbf5bda32d9929278),(1255,0x352b58342eada25bda310992925b),(1265,0x352b56642ead855bda2f3992923e),(1275,0x352b54942ead685bea2d69919222),
(1285,0x352b52c42ead4b5bea2b99929205),(1295,0x352b50f42ead2e5bea29c99291e8),(1305,0x352b4f242ead115bea27f99291cb),(1315,0x352b4d542facf45bda26399191af),
(1325,0x352b4b842facd75bda2469919192)] = true := by
  decide +kernel

private def c7_15 : run g7 7 65536 4096 cl7 1335 [
(1335,0x352b49b42facba5bda2299929175),(1345,0x352b47e42fac9d5bda20c9929158),(1355,0x352b46142fac805bea1ef991913c),(1365,0x353b44442eac645bea1d2991911f),
(1375,0x352b42842eac475bda1b69929102),(1385,0x352b40b42eac2a5bda19999190e6),(1395,0x352b3ee42eac0d5bda17c99190c9),(1405,0x352b3d142eabf05bda15f99190ac),
(1415,0x352b3b442fabd35bda1439919090)] = true := by
  decide +kernel

private def c7_16 : run g7 7 65536 4096 cl7 1425 [
(1425,0x352b39742eabb75bda1269919073),(1435,0x352b37a42eab9a5bda1099909057),(1445,0x352b35d42eab7d5bda0ec991903a),(1455,0x352b34142eab605bda0d0991901d),
(1465,0x352b32442eab435bda0b39909001),(1475,0x352b30742eab275bda0969918fe4),(1485,0x352b2ea42eab0a5bda0799908fc8),(1495,0x352b2cd42eaaed5bda05d9908fab),
(1505,0x351b2b142eaad05bda0409908f8f)] = true := by
  decide +kernel

private def c7_17 : run g7 7 65536 4096 cl7 1515 [
(1515,0x352b29442eaab45bda0239908f72),(1525,0x352b27742eaa975bca00798f8f56),(1535,0x352b25a42eaa7a5bd9fea9908f39),(1545,0x352b23d42eaa5d5bc9fce98f8f1d),
(1555,0x351b22142eaa415bc9fb19908f00),(1565,0x352b20442eaa245bd9f9498f8ee4),(1575,0x352b1e742eaa075bc9f789908ec7),(1585,0x352b1ca42da9eb5bc9f5b98f8eab),
(1595,0x351b1ae42ea9ce5bd9f3e9908e8e)] = true := by
  decide +kernel

private def c7_18 : run g7 7 65536 4096 cl7 1605 [
(1605,0x352b19142ea9b15bc9f2298f8e72),(1615,0x352b17442da9955bc9f0598f8e55),(1625,0x351b15842ea9785bc9ee998f8e39),(1635,0x351b13b42ea95b5bc9ecc98f8e1c),
(1645,0x352b11e42da93f5bc9eb098f8e00),(1655,0x352b10142ea9225bc9e9398e8de4),(1665,0x351b0e542ea9055bc9e7698f8dc7),(1675,0x352b0c842da8e95bc9e5a98f8dab),
(1685,0x352b0ab42ea8cc5bc9e3d98e8d8f)] = true := by
  decide +kernel

private def c7_19 : run g7 7 65536 4096 cl7 1695 [
(1695,0x351b08f42da8b05bc9e2198f8d72),(1705,0x352b07242da8935bc9e0498e8d56),(1715,0x351b05642ea8765bc9de898e8d3a),(1725,0x351b03942da85a5bc9dcb98e8d1d),
(1735,0x352b01c42ea83d5bc9daf98e8d01),(1745,0x351b00042da8215bc9d9298e8ce5),(1755,0x351afe342da8045bc9d7698e8cc8),(1765,0x352afc642da7e85bb9d5a98e8cac),
(1775,0x351afaa42da7cb5bc9d3d98d8c90)] = true := by
  decide +kernel

private def c7_20 : run g7 7 65536 4096 cl7 1785 [
(1785,0x351af8d42da7af5bb9d2198e8c73),(1795,0x351af7142da7925bc9d0498e8c57),(1805,0x351af5442da7765bb9ce898d8c3b),(1815,0x351af3842da7595bc9ccb98d8c1f),
(1825,0x351af1b42da73d5bb9caf98e8c02),(1835,0x351aeff42da7205bb9c9398d8be6),(1845,0x351aee242da7045bb9c7698d8bca),(1855,0x351aec542da6e75bb9c5a98d8bae),
(1865,0x351aea942da6cb5bb9c3e98c8b92)] = true := by
  decide +kernel

private def c7_21 : run g7 7 65536 4096 cl7 1875 [
(1875,0x351ae8c42da6ae5bb9c2198d8b75),(1885,0x351ae7042da6925bb9c0598d8b59),(1895,0x351ae5342da6755ba9be998d8b3d),(1905,0x351ae3742da6595bb9bcc98c8b21),
(1915,0x351ae1a42ca63d5bb9bb098c8b05),(1925,0x351adfe42da6205ba9b9498c8ae9),(1935,0x350ade242ca6045bb9b7798c8acd),(1945,0x351adc542da5e75bb9b5b98b8ab1),
(1955,0x350ada942da5cb5ba9b3f98c8a94)] = true := by
  decide +kernel

private def c7_22 : run g7 7 65536 4096 cl7 1965 [
(1965,0x351ad8c42ca5af5bb9b2298c8a78),(1975,0x351ad7042da5925bb9b0698c8a5c),(1985,0x351ad5342ca5765ba9aea98c8a40),(1995,0x351ad3742ca55a5ba9ace98b8a24),
(2005,0x350ad1b42da53d5bb9ab198b8a08),(2015,0x351acfe42ca5215ba9a9598b89ec),(2025,0x350ace242ca5055ba9a7998b89d0),(2035,0x351acc542da4e85ba9a5d98b89b4),
(2045,0x351aca942ca4cc5ba9a4198b8998)] = true := by
  decide +kernel

private def c7_23 : run g7 7 65536 4096 cl7 2055 [
(2055,0x350ac8d42ca4b05ba9a2498b897c),(2065,0x351ac7042da4935ba9a0898b8960),(2075,0x350ac5442ca4775ba99ec98a8944),(2085,0x350ac3842ca45b5ba99d098a8928),
(2095,0x351ac1b42ca43f5ba99b498a890c),(2105,0x350abff42ca4225b9999898a88f0),(2115,0x350abe342ca4065ba997b98a88d4),(2125,0x351abc642ca3ea5ba995f98a88b8),
(2135,0x350abaa42ca3ce5ba994398a889c)] = true := by
  decide +kernel

private def c7_24 : run g7 7 65536 4096 cl7 2145 [
(2145,0x350ab8e42ca3b15ba992798a8880),(2155,0x351ab7142ca3955b9990b98a8864),(2165,0x350ab5542ca3795b998ef9898849),(2175,0x350ab3942ca35d5b998d3989882d),
(2185,0x350ab1d42ba3415b998b79898811),(2195,0x351ab0042ca3245b9989b98987f5),(2205,0x350aae442ca3085b9987f98987d9),(2215,0x350aac842ca2ec5b9986398987bd),
(2225,0x350aaac42ca2d05b9984798987a1)] = true := by
  decide +kernel

private def c7_25 : run g7 7 65536 4096 cl7 2235 [
(2235,0x34faa9042ba2b45b8982b9888786),(2245,0x350aa7342ba2985b9980e988876a),(2255,0x350aa5742ba27c5b997f2988874e),(2265,0x350aa3b42ca25f5b997d69888732),
(2275,0x350aa1f42ca2435b997ba9888716),(2285,0x34faa0342ca2275b9979e98886fb),(2295,0x350a9e642ba20b5b9978298886df),(2305,0x350a9ca42ba1ef5b8976798886c3),
(2315,0x350a9ae42ba1d35b8974b98886a7)] = true := by
  decide +kernel

private def c7_26 : run g7 7 65536 4096 cl7 2325 [
(2325,0x350a99242ba1b75b8972f987868c),(2335,0x34fa97642ba19b5b897139878670),(2345,0x34fa95a42ba17f5b896f79878654),(2355,0x34fa93e42ba1635b896db9878638),
(2365,0x350a92142ba1475b896bf987861d),(2375,0x350a90542ba12b5b896a39878601),(2385,0x350a8e942ba10f5b8968798785e5),(2395,0x350a8cd42ba0f35b8966b98685ca),
(2405,0x34fa8b142ba0d75b8964f98685ae)] = true := by
  decide +kernel

private def c7_27 : run g7 7 65536 4096 cl7 2415 [
(2415,0x34fa89542aa0bb5b896339878592),(2425,0x34fa87942aa09f5b796189868577),(2435,0x34fa85d42aa0835b795fc986855b),(2445,0x34fa84142aa0675b795e0986853f),
(2455,0x34fa82542aa04b5b895c49868524),(2465,0x34fa80942aa02f5b895a89868508),(2475,0x34fa7ed42aa0135b8958c98584ed),(2485,0x34fa7d142a9ff75b7957198584d1),
(2495,0x34fa7b542a9fdb5b7955598584b6)] = true := by
  decide +kernel

private def c7_28 : run g7 7 65536 4096 cl7 2505 [
(2505,0x34fa79942b9fbf5b79539985849a),(2515,0x34fa77d42b9fa35b7951d985847e),(2525,0x34fa76142b9f875b795019858463),(2535,0x34fa74542b9f6b5b794e69858447),
(2545,0x34fa72942a9f505b794ca984842c),(2555,0x34fa70d42a9f345b794ae9858410),(2565,0x34fa6f142a9f185b7949298483f5),(2575,0x34fa6d542a9efc5b6947798483d9),
(2585,0x34fa6b942a9ee05b7945b98483be)] = true := by
  decide +kernel

private def c7_29 : run g7 7 65536 4096 cl7 2595 [
(2595,0x34fa69d42a9ec45b7943f98483a2),(2605,0x34fa68142a9ea85b694249848387),(2615,0x34fa6654299e8d5b69408984836b),(2625,0x34fa64942a9e715b693ec9838350),
(2635,0x34fa62d42a9e555b793d09838335),(2645,0x34fa61142a9e395b693b59838319),(2655,0x34ea5f642a9e1d5b6939998382fe),(2665,0x34ea5da4299e025b6937e98382e2),
(2675,0x34ea5be4299de65b6936298382c7)] = true := by
  decide +kernel

private def c7_30 : run g7 7 65536 4096 cl7 2685 [
(2685,0x34ea5a242a9dca5b6934698282ac),(2695,0x34fa58642a9dae5b5932b9828290),(2705,0x34fa56a4299d935b6930f9828275),(2715,0x34fa54e4299d775b692f39828259),
(2725,0x34ea5334299d5b5b592d8982823e),(2735,0x34ea51742a9d3f5b692bc9818223),(2745,0x34ea4fb4299d245b592a19828207),(2755,0x34ea4df4299d085b5928598281ec),
(2765,0x34fa4c34299cec5b5926a98181d1)] = true := by
  decide +kernel

private def c7_31 : run g7 7 65536 4096 cl7 2775 [
(2775,0x34ea4a84299cd15b5924e98181b6),(2785,0x34ea48c4299cb55b59232981819a),(2795,0x34ea4704299c995b59217981817f),(2805,0x34ea4544289c7e5b591fb9808164),
(2815,0x34ea4394299c625b591e09818148),(2825,0x34ea41d4299c465b591c4981812d),(2835,0x34ea4014289c2b5b591a99808112),(2845,0x34ea3e54299c0f5b5918d98080f7),
(2855,0x34ea3ca4299bf35b4917297f80dc)] = true := by
  decide +kernel

private def c7_32 : run g7 7 65536 4096 cl7 2865 [
(2865,0x34ea3ae4289bd85b5915698080c0),(2875,0x34ea3924299bbc5b4913b98080a5),(2885,0x34da3774299ba05b5911f97f808a),(2895,0x34ea35b4289b855b4910497f806f),
(2905,0x34ea33f4299b695b490e997f8054),(2915,0x34da3244289b4e5b490cd97f8038),(2925,0x34da3084289b325b490b297f801d),(2935,0x34ea2ec4289b175b4909697f8002),
(2945,0x34da2d14289afb5b4907b97e7fe7)] = true := by
  decide +kernel

private def c7_33 : run g7 7 65536 4096 cl7 2955 [
(2955,0x34da2b54289ae05b3906097e7fcc),(2965,0x34ea2994289ac45b4904497e7fb1),(2975,0x34da27e4299aa85b3902997e7f96),(2985,0x34da2624289a8d5b4900d97d7f7b),
(2995,0x34ea2464289a715b38ff297d7f60),(3005,0x34da22b4289a565b38fd797e7f44),(3015,0x34da20f4289a3a5b48fbb97e7f29),(3025,0x34da1f44289a1f5b38fa097d7f0e),
(3035,0x34da1d84279a045b38f8597d7ef3)] = true := by
  decide +kernel

private def c7_34 : run g7 7 65536 4096 cl7 3045 [
(3045,0x34da1bd42899e85b38f6997d7ed8),(3055,0x34da1a142799cd5b38f4e97d7ebd),(3065,0x34da18542899b15b38f3397d7ea2),(3075,0x34da16a42799965b28f1897c7e87),
(3085,0x34da14e428997a5b38efc97c7e6c),(3095,0x34da133427995f5b38ee197c7e51),(3105,0x34da11742899435b28ec697c7e36),(3115,0x34da0fc42799285b38eaa97c7e1b),
(3125,0x34da0e0427990d5b28e8f97c7e00)] = true := by
  decide +kernel

private def c7_35 : run g7 7 65536 4096 cl7 3135 [
(3135,0x34ca0c542798f15b28e7497c7de5),(3145,0x34da0a942798d65b28e5997b7dcb),(3155,0x34ca08e42898ba5b28e3e97a7db0),(3165,0x34da072427989f5b28e2297a7d95),
(3175,0x34ca05742798845b28e0797a7d7a),(3185,0x34da03b42798685b28dec97a7d5f),(3195,0x34ca020427984d5b18dd197a7d44),(3205,0x34ca00542698325b18db697a7d29),
(3215,0x34c9fe942798165b28d9a97a7d0e)] = true := by
  decide +kernel

private def c7_36 : run g7 7 65536 4096 cl7 3225 [
(3225,0x34c9fce42797fb5b28d7f97a7cf3),(3235,0x34d9fb242697e05b18d649797cd9),(3245,0x34c9f9742697c55b18d499797cbe),(3255,0x34d9f7b42797a95b18d2e9797ca3),
(3265,0x34c9f60426978e5b18d139797c88),(3275,0x34c9f4542697735b18cf89797c6d),(3285,0x34c9f2942797575b08cdd9787c53),(3295,0x34c9f0e426973c5b08cc29787c38),
(3305,0x34c9ef342697215b18ca69787c1d)] = true := by
  decide +kernel

private def c7_37 : run g7 7 65536 4096 cl7 3315 [
(3315,0x34c9ed742697065b18c8b9787c02),(3325,0x34c9ebc42696ea5b18c709787be7),(3335,0x34b9ea142696cf5b18c559777bcd),(3345,0x34c9e8542696b45b08c3a9777bb2),
(3355,0x34c9e6a42696995b08c1f9787b97),(3365,0x34b9e4f425967e5b08c049777b7d),(3375,0x34c9e3342696625b08be99777b62),(3385,0x34c9e1842696475b08bce9777b47),
(3395,0x34b9dfd426962c5b08bb39767b2d)] = true := by
  decide +kernel

private def c7_38 : run g7 7 65536 4096 cl7 3405 [
(3405,0x34c9de142596115b08b989767b12),(3415,0x34c9dc642595f65b08b7d9767af7),(3425,0x34b9dab42595db5b08b629757add),(3435,0x34b9d9042695bf5b08b479767ac2),
(3445,0x34c9d7442695a45b08b2c9767aa7),(3455,0x34c9d5942595895b08b119757a8d),(3465,0x34b9d3e425956e5af8af69757a72),(3475,0x34b9d2342595535af8adb9757a57),
(3485,0x34b9d0842595385ae8ac19757a3d)] = true := by
  decide +kernel

private def c7_39 : run g7 7 65536 4096 cl7 3495 [
(3495,0x34b9cec425951d5ae8aa69757a22),(3505,0x34b9cd142595025ae8a8b9747a08),(3515,0x34b9cb642594e75ae8a7097479ed),(3525,0x34b9c9b42494cc5ae8a5597379d3),
(3535,0x34b9c8042494b15af8a3a97479b8),(3545,0x34b9c6442494965af8a1f974799d),(3555,0x34b9c49424947b5af8a049737983),(3565,0x34b9c2e42494605af89e99747968),
(3575,0x34b9c1342594445ae89cf973794e)] = true := by
  decide +kernel

private def c7_40 : run g7 7 65536 4096 cl7 3585 [
(3585,0x34b9bf842594295ae89b49737933),(3595,0x34a9bdd425940e5ae89999737919),(3605,0x34a9bc242593f35ae897e97378fe),(3615,0x34a9ba742593d85ae896397278e4),
(3625,0x34b9b8b42493be5ad894997278ca),(3635,0x34b9b7042493a35ad892e97278af),(3645,0x34b9b5542493885ad89139717895),(3655,0x34b9b3a424936d5ae88f8972787a),
(3665,0x34a9b1f42493525ad88de9717860)] = true := by
  decide +kernel

private def c7_41 : run g7 7 65536 4096 cl7 3675 [
(3675,0x34a9b0442493375ad88c39717845),(3685,0x34a9ae9424931c5ad88a8971782b),(3695,0x34a9ace42493015ad888d9707811),(3705,0x34a9ab342492e65ac887397177f6),
(3715,0x34a9a9842492cb5ac885897077dc),(3725,0x34a9a7d42492b05ad883d96f77c2),(3735,0x34a9a6242492955ad882297077a7),(3745,0x34a9a47424927a5ac880896f778d),
(3755,0x34a9a2c42392605ac87ed96f7773)] = true := by
  decide +kernel

private def c7_42 : run g7 7 65536 4096 cl7 3765 [
(3765,0x34a9a1142392455ad87d296f7758),(3775,0x34a99f6423922a5ac87b896f773e),(3785,0x34a99db423920f5ac879d96e7724),(3795,0x34a99c042391f45ac878296f7709),
(3805,0x34a99a542391d95ac876896e76ef),(3815,0x34a998a42291bf5ac874d96e76d5),(3825,0x34a996f42391a45ab873396d76bb),(3835,0x34a995442391895ab871896e76a0),
(3845,0x34a9939423916e5ac86fd96d7686)] = true := by
  decide +kernel

private def c7_43 : run g7 7 65536 4096 cl7 3855 [
(3855,0x34a991e42391535ab86e396d766c),(3865,0x34a990342291395ab86c896d7652),(3875,0x34998e9422911e5ab86ae96d7637),(3885,0x34998ce42291035ab869396d761d),
(3895,0x34998b342390e85aa867996c7603),(3905,0x349989842290ce5ab865e96c75e9),(3915,0x349987d42290b35aa864496c75cf),(3925,0x349986242290985aa862996b75b5),
(3935,0x3499847422907d5ab860e96c759a)] = true := by
  decide +kernel

private def c7_44 : run g7 7 65536 4096 cl7 3945 [
(3945,0x348982d42290635aa85f496b7580),(3955,0x349981242290485aa85d996b7566),(3965,0x34997f7422902d5aa85bf96b754c),(3975,0x34997dc42190135a985a596a7532),
(3985,0x34997c14228ff85aa858a96a7518),(3995,0x34997a64228fdd5a9857096a74fe),(4005,0x348978c4218fc35aa855596a74e4),(4015,0x34897714218fa85a9853b96974ca),
(4025,0x34997564228f8d5a9852096974b0)] = true := by
  decide +kernel

private def c7_45 : run g7 7 65536 4096 cl7 4035 [
(4035,0x349973b4218f735a985069697496),(4045,0x34897214218f585a984eb969747b),(4055,0x34897064218f3e5a984d19697461),(4065,0x34896eb4218f235a884b79697447),
(4075,0x34996d04218f085a9849c969742d),(4085,0x34896b64218eee5a884829687413),(4095,0x348969b4218ed35a9846796873f9),(4105,0x34896804208eb95a8844d96873df),
(4115,0x34796664218e9e5a8843396773c6)] = true := by
  decide +kernel

private def c7_46 : run g7 7 65536 4096 cl7 4125 [
(4125,0x348964b4208e845a8841896773ac),(4135,0x34896304208e695a883fe9667392),(4145,0x34896154218e4e5a883e49667378),(4155,0x34795fb4208e345a883c9966735e),
(4165,0x34895e04218e195a883af9667344),(4175,0x34895c54208dff5a78395966732a),(4185,0x34795ab4208de45a7837b9667310),(4195,0x34895904208dca5a8836096672f6),
(4205,0x34795764208daf5a7834696572dc)] = true := by
  decide +kernel

private def c7_47 : run g7 7 65536 4096 cl7 4215 [
(4215,0x347955b4208d955a7832c96572c2),(4225,0x34895404208d7a5a7831196472a9),(4235,0x34795264208d605a782f7964728f),(4245,0x347950b41f8d465a782dd9647275),
(4255,0x34794f14208d2b5a682c3964725b),(4265,0x34794d641f8d115a682a99647241),(4275,0x34794bb4208cf65a7828e9647227),(4285,0x34794a141f8cdc5a68274963720e),
(4295,0x34794864208cc15a6825a96371f4)] = true := by
  decide +kernel

private def c7_48 : run g7 7 65536 4096 cl7 4305 [
(4305,0x347946c41f8ca75a6824096371da),(4315,0x347945141f8c8d5a5822696371c0),(4325,0x346943741f8c725a6820b96271a7),(4335,0x347941c41f8c585a681f1962718d),
(4345,0x346940241e8c3e5a681d79627173),(4355,0x34793e741f8c235a581bd9627159),(4365,0x34693cd41e8c095a581a39617140),(4375,0x34793b241f8bee5a581899617126),
(4385,0x346939841f8bd45a5816f961710c)] = true := by
  decide +kernel

private def c7_49 : run g7 7 65536 4096 cl7 4395 [
(4395,0x347937d41e8bba5a4815596070f3),(4405,0x346936341e8ba05a5813a96070d9),(4415,0x346934841e8b855a5812096070bf),(4425,0x346932e41e8b6b5a5810695f70a6),
(4435,0x346931341e8b515a580ec960708c),(4445,0x34692f941e8b365a480d29607072),(4455,0x34592df41e8b1c5a480b895f7059),(4465,0x34692c441e8b025a4809e95f703f),
(4475,0x34692aa41d8ae85a4808495f7025)] = true := by
  decide +kernel

private def c7_50 : run g7 7 65536 4096 cl7 4485 [
(4485,0x346928f41e8acd5a4806a95e700c),(4495,0x346927541e8ab35a4805095e6ff2),(4505,0x345925b41d8a995a4803695e6fd9),(4515,0x346924041d8a7f5a3801c95e6fbf),
(4525,0x345922641e8a645a3800295d6fa6),(4535,0x346920b41d8a4a5a37fe895d6f8c),(4545,0x34591f141d8a305a37fce95c6f73),(4555,0x34591d741d8a165a37fb495d6f59),
(4565,0x34691bc41d89fc5a37f9a95d6f3f)] = true := by
  decide +kernel

private def c7_51 : run g7 7 65536 4096 cl7 4575 [
(4575,0x34591a241c89e25a37f8095c6f26),(4585,0x345918841d89c75a37f6695c6f0c),(4595,0x346916d41d89ad5a27f4d95c6ef3),(4605,0x345915341d89935a27f3395b6eda),
(4615,0x345913941c89795a27f1995b6ec0),(4625,0x344911f41c895f5a27eff95a6ea7),(4635,0x345910441c89455a27ee595b6e8d),(4645,0x34590ea41c892b5a27ecb95a6e74),
(4655,0x34490d041d89105a27eb195a6e5a)] = true := by
  decide +kernel

private def c7_52 : run g7 7 65536 4096 cl7 4665 [
(4665,0x34490b641c88f65a27e9795a6e41),(4675,0x345909b41c88dc5a27e7d9596e28),(4685,0x345908141c88c25a17e649596e0e),(4695,0x344906741c88a85a17e4a9596df5),
(4705,0x344904d41c888e5a17e309596ddb),(4715,0x345903241c88745a17e169586dc2),(4725,0x344901841c885a5a17dfc9586da9),(4735,0x3448ffe41b88405a07de39586d8f),
(4745,0x3448fe441b88265a07dc99586d76)] = true := by
  decide +kernel

private def c7_53 : run g7 7 65536 4096 cl7 4755 [
(4755,0x3448fca41b880c5a07daf9576d5d),(4765,0x3448faf41b87f25a07d959576d43),(4775,0x3448f9541b87d859f7d7c9576d2a),(4785,0x3448f7b41b87be5a07d629566d11),
(4795,0x3448f6141b87a45a07d489576cf7),(4805,0x3448f4741b878a5a07d2e9566cde),(4815,0x3438f2d41b877059f7d159566cc5),(4825,0x3438f1341b875659f7cfb9556cac),
(4835,0x3448ef841b873c59f7ce19566c92)] = true := by
  decide +kernel

private def c7_54 : run g7 7 65536 4096 cl7 4845 [
(4845,0x3448ede41b872259e7cc89556c79),(4855,0x3448ec441b870859f7cae9556c60),(4865,0x3448eaa41b86ee59f7c949546c47),(4875,0x3438e9041b86d459e7c7b9546c2e),
(4885,0x3438e7641a86bb59e7c619546c14),(4895,0x3438e5c41a86a159e7c479546bfb),(4905,0x3438e4241a868759e7c2e9536be2),(4915,0x3438e2841a866d59e7c149536bc9),
(4925,0x3438e0e41a865359e7bfa9526bb0)] = true := by
  decide +kernel

private def c7_55 : run g7 7 65536 4096 cl7 4935 [
(4935,0x3438df441a863959d7be19526b97),(4945,0x3438dda41a861f59e7bc79526b7e),(4955,0x3438dc041a860559d7bae9526b64),(4965,0x3428da641985ec59d7b949526b4b),
(4975,0x3428d8c41985d259d7b7a9516b32),(4985,0x3428d7241985b859d7b619516b19),(4995,0x3428d58419859e59d7b479516b00),(5005,0x3428d3e419858459c7b2e9506ae7),
(5015,0x3428d24419856b59d7b149506ace)] = true := by
  decide +kernel

private def c7_56 : run g7 7 65536 4096 cl7 5025 [
(5025,0x3428d0a419855159c7afb9506ab5),(5035,0x3428cf0419853759c7ae194f6a9c),(5045,0x3428cd6419851d59c7ac894f6a83),(5055,0x3428cbc419850359c7aae94f6a6a),
(5065,0x3428ca241884ea59b7a9594e6a51),(5075,0x3428c8841884d059c7a7b94e6a38),(5085,0x3428c6e41984b659b7a6294e6a1f),(5095,0x3428c54418849d59c7a4894e6a06),
(5105,0x3418c3b418848359b7a2f94d69ed)] = true := by
  decide +kernel

private def c7_57 : run g7 7 65536 4096 cl7 5115 [
(5115,0x3418c21418846959b7a1594d69d4),(5125,0x3418c07418844f59b79fc94d69bb),(5135,0x3418bed418843659b79e294d69a2),(5145,0x3418bd3418841c59b79c994c6989),
(5155,0x3428bb9418840259a79b094c6970),(5165,0x3428b9f41783e959b799694c6957),(5175,0x3418b8641783cf59a797d94c693e),(5185,0x3418b6c41883b559a796394c6925),
(5195,0x3418b52417839c59a794a94a690d),(5205,0x3418b384178382599793194a68f4)] = true := by
  decide +kernel

private def c7_58 : run g7 7 65536 4096 cl7 5215 [
(5215,0x3418b1e417836959a791794a68db),(5225,0x3418b04417834f59978fe94a68c2),(5235,0x3408aeb417833559978e594a68a9),(5245,0x3418ad1416831c59a78cb94a6890),
(5255,0x3418ab7417830259978b29496878),(5265,0x3418a9d41682e95997899948685f),(5275,0x3408a8441682cf599787f9486846),(5285,0x3408a6a41782b55997866948682d),
(5295,0x3418a50416829c598784d9486814),(5305,0x3418a364168282598783494767fc)] = true := by
  decide +kernel

private def c7_59 : run g7 7 65536 4096 cl7 5315 [
(5315,0x3408a1d4168269598781a94767e3),(5325,0x3408a03416824f598780194767ca),(5335,0x34089e9416823659877e894767b1),(5345,0x34089d0416821c59777cf9466799),
(5355,0x34089b6415820359877b59466780),(5365,0x340899c41681e9597779c9466767),(5375,0x33f898341581d05977783945674f),(5385,0x340896941681b6597776a9456736),
(5395,0x340894f415819d5967751945671d),(5405,0x33f8936416818359777379446705)] = true := by
  decide +kernel

private def c7_60 : run g7 7 65536 4096 cl7 5415 [
(5415,0x33f891c415816a597771e94466ec),(5425,0x34089024158150596770594466d3),(5435,0x33f88e9415813759676ec94366bb),(5445,0x33f88cf414811e59676d394366a2),
(5455,0x33f88b6415810459676ba9436689),(5465,0x33f889c41480eb59576a19426671),(5475,0x33f888241580d159676879436658),(5485,0x33f886941480b8596766e9426640),
(5495,0x33f884f414809f59676559426627),(5505,0x33e88364148085595763c941660f)] = true := by
  decide +kernel

private def c7_61 : run g7 7 65536 4096 cl7 5515 [
(5515,0x33f881c414806c595762394165f6),(5525,0x33e88034138053595760a94065de),(5535,0x33f87e9414803959575f194065c5),(5545,0x33e87d0414802059475d894065ac),
(5555,0x33e87b6413800759475bf9406594),(5565,0x33f879c4147fed59475a6940657b),(5575,0x33e87834137fd4594758d93f6563),(5585,0x33f87694137fbb594757493e654b),
(5595,0x33e87504147fa1593755b93e6532),(5605,0x33e87374137f88593754293e651a)] = true := by
  decide +kernel

private def c7_62 : run g7 7 65536 4096 cl7 5615 [
(5615,0x33e871d4137f6f593752993e6501),(5625,0x33d87044127f56593751093d64e9),(5635,0x33e86ea4137f3c59374f793d64d0),(5645,0x33d86d14137f2359374de93d64b8),
(5655,0x33e86b74127f0a59374c593d649f),(5665,0x33d869e4127ef159374ac93c6487),(5675,0x33e86844137ed7592749393b646f),(5685,0x33d866b4127ebe592747a93c6456),
(5695,0x33d86524127ea5592746193b643e),(5705,0x33d86384127e8c592744893a6426)] = true := by
  decide +kernel

private def c7_63 : run g7 7 65536 4096 cl7 5715 [
(5715,0x33d861f4117e73591743093b640d),(5725,0x33d86054127e59591741793a63f5),(5735,0x33d85ec4127e4059173fe93963dd),(5745,0x33d85d34127e2759173e593a63c4),
(5755,0x33d85b94117e0e59173cc93963ac),(5765,0x33d85a04117df559173b39396394),(5775,0x33c85874117ddc591739a939637b),(5785,0x33d856d4127dc259073829386363),
(5795,0x33d85544117da95907369938634b),(5805,0x33c853b4117d9059073509376333)] = true := by
  decide +kernel

private def c7_64 : run g7 7 65536 4096 cl7 5815 [
(5815,0x33d85214117d775907337938631a),(5825,0x33c85084117d5e590731e9376302),(5835,0x33c84ef4117d4558f730693662ea),(5845,0x33c84d64107d2c58f72ed93662d2),
(5855,0x33c84bc4107d1358f72d493562ba),(5865,0x33c84a34107cfa58f72bb93662a1),(5875,0x33c848a4107ce158f72a29356289),(5885,0x33c84704107cc858f728a9356271),
(5895,0x33c84574107caf58f72719346259),(5905,0x33c843e40f7c9658f72589346241)] = true := by
  decide +kernel

private def c7_65 : run g7 7 65536 4096 cl7 5915 [
(5915,0x33b842540f7c7d58e72409336229),(5925,0x33b840c40f7c6458e72279336211),(5935,0x33c83f240f7c4b58e720e93361f8),(5945,0x33b83d940f7c3258d71f693361e0),
(5955,0x33b83c040f7c1958d71dd93361c8),(5965,0x33b83a740f7c0058e71c493261b0),(5975,0x33b838e40f7be758d71ac9326198),(5985,0x33b837440f7bce58d71939316180),
(5995,0x33b835b40f7bb558d717a9316168),(6005,0x33b834240f7b9c58c71629316150)] = true := by
  decide +kernel

private def c7_66 : run g7 7 65536 4096 cl7 6015 [
(6015,0x33b832940e7b8358d71499306138),(6025,0x33b831040e7b6a58d71309306120),(6035,0x33a82f740e7b5158c711892f6108),(6045,0x33a82de40e7b3858c70ff92f60f0),
(6055,0x33a82c540e7b1f58c70e792f60d8),(6065,0x33b82ab40e7b0658c70ce92e60c0),(6075,0x33b829240d7aee58b70b692e60a8),(6085,0x33a827940d7ad558b709d92e6090),
(6095,0x33a826040d7abc58c708492d6078),(6105,0x33a824740d7aa358b706c92d6060)] = true := by
  decide +kernel

private def c7_67 : run g7 7 65536 4096 cl7 6115 [
(6115,0x33a822e40e7a8a58b705392d6048),(6125,0x33a821540e7a7158b703b92d6030),(6135,0x33a81fc40e7a5858b702292c6018),(6145,0x33a81e340d7a4058a700a92c6000),
(6155,0x33a81ca40d7a2758b6ff192b5fe9),(6165,0x33981b140d7a0e58a6fd992b5fd1),(6175,0x339819840d79f558a6fc092a5fb9),(6185,0x339817f40d79dc58a6fa892a5fa1),
(6195,0x339816640c79c45896f9092a5f89),(6205,0x339814d40c79ab5896f7792a5f71)] = true := by
  decide +kernel

private def c7_68 : run g7 7 65536 4096 cl7 6215 [
(6215,0x339813440c79925896f5f92a5f59),(6225,0x339811b40d79795896f469285f42),(6235,0x339810240c79615896f2e9285f2a),(6245,0x33980e940c79485896f159285f12),
(6255,0x33980d040c792f5886efd9285efa),(6265,0x33980b740b79175886ee59275ee3),(6275,0x339809e40b78fe5886ecc9275ecb),(6285,0x339808540c78e55886eb49275eb3),
(6295,0x338806d40c78cc5876e9c9265e9b),(6305,0x338805440b78b45886e839255e84)] = true := by
  decide +kernel

private def c7_69 : run g7 7 65536 4096 cl7 6315 [
(6315,0x338803b40b789b5876e6b9255e6c),(6325,0x338802240b78825876e539255e54),(6335,0x338800940b786a5876e3a9255e3c),(6345,0x3387ff040b78515876e229245e25),
(6355,0x3387fd740a78395866e0a9245e0d),(6365,0x3387fbe40a78205876df19245df5),(6375,0x3377fa640b78075866dd99235dde),(6385,0x3377f8d40a77ef5866dc19235dc6),
(6395,0x3377f7440a77d65856da99235dae),(6405,0x3387f5b40a77be5866d909225d97)] = true := by
  decide +kernel

private def c7_70 : run g7 7 65536 4096 cl7 6415 [
(6415,0x3387f4240a77a55856d789225d7f),(6425,0x3377f2a40a778c5856d609215d68),(6435,0x3377f1140977745856d489215d50),(6445,0x3377ef840a775b5856d2f9215d38),
(6455,0x3377edf40977435856d179205d21),(6465,0x3377ec6409772a5846cff9205d09),(6475,0x3367eae40977125846ce791f5cf2),(6485,0x3377e9540976f95846ccf91f5cda),
(6495,0x3377e7c40976e15836cb791e5cc3),(6505,0x3367e6440976c85846c9e91f5cab)] = true := by
  decide +kernel

private def c7_71 : run g7 7 65536 4096 cl7 6515 [
(6515,0x3367e4b40876b05846c8691e5c94),(6525,0x3367e3240976975836c6e91e5c7c),(6535,0x3377e19408767f5836c5691d5c65),(6545,0x3367e0140976665836c3e91d5c4d),
(6555,0x3367de8408764e5826c2691c5c36),(6565,0x3367dcf40876355826c0e91c5c1e),(6575,0x3357db7408761d5826bf691b5c07),(6585,0x3367d9e40876045836bdd91c5bef),
(6595,0x3367d8540875ec5826bc591b5bd8),(6605,0x3357d6d40775d45826bad91a5bc1)] = true := by
  decide +kernel

private def c7_72 : run g7 7 65536 4096 cl7 6615 [
(6615,0x3357d5440875bb5826b9591a5ba9),(6625,0x3367d3b40775a35826b7d9195b92),(6635,0x3357d23408758a5816b6591a5b7a),(6645,0x3357d0a40775725816b4d9195b63),
(6655,0x3357cf2407755a5816b359185b4c),(6665,0x3357cd940775415816b1d9185b34),(6675,0x3357cc040775295806b059185b1d),(6685,0x3357ca840675115806aed9175b06),
(6695,0x3357c8f40774f85806ad59175aee),(6705,0x3347c7740674e05806abd9175ad7)] = true := by
  decide +kernel

private def c7_73 : run g7 7 65536 4096 cl7 6715 [
(6715,0x3357c5e40674c85806aa59165ac0),(6725,0x3347c4640674af5806a8d9165aa8),(6735,0x3347c2d406749757f6a759165a91),(6745,0x3347c15406747f57f6a5d9155a7a),
(6755,0x3347bfc405746757f6a459145a63),(6765,0x3347be4406744e57e6a2e9155a4b),(6775,0x3347bcb405743657e6a169145a34),(6785,0x3337bb3405741e57e69fe9135a1d),
(6795,0x3347b9a405740657e69e69135a06),(6805,0x3337b8240573ed57e69ce91259ef)] = true := by
  decide +kernel

private def c7_74 : run g7 7 65536 4096 cl7 6815 [
(6815,0x3347b6940573d557e69b691259d7),(6825,0x3337b5140573bd57e699e91259c0),(6835,0x3347b3840473a557e698691159a9),(6845,0x3337b20405738c57d696f9115992),
(6855,0x3337b07405737457d6957910597b),(6865,0x3337aef404735c57c693f9105964),(6875,0x3337ad6404734457c6927910594c),(6885,0x3337abe404732c57c690f9105935),
(6895,0x3327aa6403731457b68f890f591e),(6905,0x3337a8d40472fb57c68e090f5907)] = true := by
  decide +kernel

private def c7_75 : run g7 7 65536 4096 cl7 6915 [
(6915,0x3327a7540472e357c68c890e58f0),(6925,0x3327a5d40472cb57c68b090e58d9),(6935,0x3337a4440372b357b689990d58c2),(6945,0x3327a2c403729b57b688190d58ab),
(6955,0x3337a13403728357b686990c5894),(6965,0x33279fb403726b57b685190c587d),(6975,0x33279e3402725357a683a90b5866),(6985,0x33279ca402723b57a682290b584f),
(6995,0x33279b2402722357a680a90a5838),(7005,0x332799a403720a57967f390a5821)] = true := by
  decide +kernel

private def c7_76 : run g7 7 65536 4096 cl7 7015 [
(7015,0x331798240371f257967db90a580a),(7025,0x332796940271da57967c390957f3),(7035,0x331795140271c257967ac90957dc),(7045,0x331793940271aa579679490957c5),
(7055,0x33279204027192579677c90857ae),(7065,0x3317908402717a57867659085797),(7075,0x33178f04027162578674d9075780),(7085,0x33178d8401714a57867359075769),
(7095,0x33178bf4017132578671e9075752),(7105,0x33178a7401711a5786706907573b)] = true := by
  decide +kernel

private def c7_77 : run g7 7 65536 4096 cl7 7115 [
(7115,0x331788f401710257766ef9055725),(7125,0x330787740170ea57766d7905570e),(7135,0x330785f40070d357766bf90556f7),(7145,0x331784640070bb57766a890456e0),
(7155,0x330782e40070a3577669090456c9),(7165,0x3307816400708b576667990456b2),(7175,0x33077fe40070735766661903569c),(7185,0x33077e6400705b576664a9025685),
(7195,0x32f77ce40070435766632902566e),(7205,0x33077b5400702b575661b9025657)] = true := by
  decide +kernel

private def c7_78 : run g7 7 65536 4096 cl7 7215 [
(7215,0x330779d400701357666039025640),(7225,0x33077854006ffb57565ec901562a),(7235,0x330776d3ff6fe457565d49005613),(7245,0x32f77553ff6fcc57465bd90055fc),
(7255,0x32f773d3ff6fb457565a590055e5),(7265,0x32f77253ff6f9c574658e8ff55cf),(7275,0x32f770d3ff6f8457365778ff55b8),(7285,0x32f76f53ff6f6c574655f8ff55a1),
(7295,0x32e76dd3fe6f5557365488fe558b),(7305,0x32e76c53fe6f3d57465308fd5574)] = true := by
  decide +kernel

private def c7_79 : run g7 7 65536 4096 cl7 7315 [
(7315,0x32e76ad3fe6f2557365198fd555d),(7325,0x32e76953fe6f0d57265028fc5547),(7335,0x32f767c3fd6ef657364ea8fc5530),(7345,0x32f76643fd6ede57264d38fc5519),
(7355,0x32f764c3fd6ec657364bb8fb5503),(7365,0x32e76343fe6eae57264a48fb54ec),(7375,0x32e761c3fd6e97572648d8fa54d6),(7385,0x32e76043fd6e7f57264758fa54bf),
(7395,0x32d75ed3fd6e67571645e8fa54a8),(7405,0x32d75d53fd6e4f57164478f95492)] = true := by
  decide +kernel

private def c7_80 : run g7 7 65536 4096 cl7 7415 [
(7415,0x32d75bd3fc6e3857064308f9547b),(7425,0x32d75a53fc6e2057164188f85465),(7435,0x32d758d3fd6e0857064018f8544e),(7445,0x32d75753fc6df157063ea8f75438),
(7455,0x32d755d3fc6dd957063d28f75421),(7465,0x32d75453fc6dc157063bb8f6540b),(7475,0x32d752d3fb6daa57063a48f653f4),(7485,0x32d75153fc6d9256f638d8f553de),
(7495,0x32d74fd3fb6d7b56f63768f553c7),(7505,0x32d74e53fb6d6356f635e8f453b1)] = true := by
  decide +kernel

private def c7_81 : run g7 7 65536 4096 cl7 7515 [
(7515,0x32d74cd3fb6d4b56f63478f5539a),(7525,0x32c74b63fb6d3456e63308f45384),(7535,0x32c749e3fb6d1c56e63198f3536e),(7545,0x32c74863fa6d0556e63028f35357),
(7555,0x32c746e3fb6ced56e62ea8f25341),(7565,0x32c74563fb6cd556e62d38f2532a),(7575,0x32c743e3fa6cbe56d62bc8f15314),(7585,0x32b74273fa6ca656d62a58f152fe),
(7595,0x32b740f3fa6c8f56d628e8f152e7),(7605,0x32b73f73fa6c7756c62778f052d1)] = true := by
  decide +kernel

private def c7_82 : run g7 7 65536 4096 cl7 7615 [
(7615,0x32c73df3f96c6056c62608ef52bb),(7625,0x32c73c73fa6c4856c62498ef52a4),(7635,0x32b73b03f96c3156c62318ef528e),(7645,0x32b73983f96c1956c621a8ee5278),
(7655,0x32b73803f96c0256c62038ee5261),(7665,0x32b73683f96bea56b61ec8ed524b),(7675,0x32a73513f96bd356b61d58ed5235),(7685,0x32b73393f96bbb56b61be8ed521e),
(7695,0x32b73213f86ba456b61a78ec5208),(7705,0x32b73093f86b8d56a61908eb51f2)] = true := by
  decide +kernel

private def c7_83 : run g7 7 65536 4096 cl7 7715 [
(7715,0x32a72f23f86b7556a61798eb51dc),(7725,0x32a72da3f86b5e56a61628ea51c6),(7735,0x32a72c23f86b4656a614b8ea51af),(7745,0x32a72ab3f86b2f56a61348ea5199),
(7755,0x32a72933f76b18569611d8e95183),(7765,0x32a727b3f86b0056961068e8516d),(7775,0x32972643f76ae956960ef8e85157),(7785,0x32a724c3f76ad156960d88e85140),
(7795,0x32a72343f76aba56960c18e7512a),(7805,0x329721d3f66aa356760ab8e75114)] = true := by
  decide +kernel

private def c7_84 : run g7 7 65536 4096 cl7 7815 [
(7815,0x32972053f76a8b56760948e650fe),(7825,0x32971ee3f76a74567607d8e650e8),(7835,0x32971d63f66a5d56760668e550d2),(7845,0x32971be3f76a45567604f8e550bc),
(7855,0x32971a73f66a2e56760388e450a6),(7865,0x329718f3f66a1756760218e35090),(7875,0x32871783f56a00567600a8e3507a),(7885,0x32971603f669e85675ff38e25064),
(7895,0x32871493f569d15655fdd8e2504e),(7905,0x32871313f569ba5655fc68e15038)] = true := by
  decide +kernel

private def c7_85 : run g7 7 65536 4096 cl7 7915 [
(7915,0x328711a3f569a35655faf8e15022),(7925,0x32871023f5698b5655f988e0500c),(7935,0x32770eb3f569745655f818e04ff6),(7945,0x32870d33f4695d5645f6b8df4fe0),
(7955,0x32770bc3f469465645f548df4fca),(7965,0x32870a43f5692e5645f3d8df4fb4),(7975,0x327708d3f469175645f268de4f9e),(7985,0x32770753f469005635f108de4f88),
(7995,0x327705e3f468e95635ef98dd4f72),(8005,0x32770463f368d25635ee28dd4f5c)] = true := by
  decide +kernel

private def c7_86 : run g7 7 65536 4096 cl7 8015 [
(8015,0x327702f3f368bb5635ecb8dd4f46),(8025,0x32770173f468a35625eb58dc4f30),(8035,0x32770003f4688c5625e9e8dc4f1a),(8045,0x3276fe83f368755625e878db4f04),
(8055,0x3266fd13f3685e5625e718da4eef),(8065,0x3266fba3f368475625e5a8da4ed9),(8075,0x3266fa23f268305625e438d94ec3),(8085,0x3266f8b3f268195615e2d8d94ead),
(8095,0x3266f733f268025615e168d94e97),(8105,0x3266f5c3f267eb5615dff8d84e81)] = true := by
  decide +kernel

private def c7_87 : run g7 7 65536 4096 cl7 8115 [
(8115,0x3266f453f167d45605de98d74e6c),(8125,0x3266f2d3f167bd5605dd28d74e56),(8135,0x3266f163f267a555f5dbc8d74e40),(8145,0x3256eff3f2678e5605da58d64e2a),
(8155,0x3266ee73f267775605d8e8d54e15),(8165,0x3256ed03f2676055f5d788d54dff),(8175,0x3256eb93f1674955f5d618d54de9),(8185,0x3246ea23f1673255e5d4b8d44dd3),
(8195,0x3256e8a3f1671b55f5d348d34dbe),(8205,0x3256e733f1670455e5d1e8d34da8)] = true := by
  decide +kernel

private def c7_88 : run g7 7 65536 4096 cl7 8215 [
(8215,0x3246e5c3f166ed55e5d078d34d92),(8225,0x3256e443f066d755d5cf18d24d7d),(8235,0x3246e2d3f066c055e5cda8d24d67),(8245,0x3246e163ef66a955d5cc48d14d51),
(8255,0x3246dff3ef669255d5cad8d04d3c),(8265,0x3246de73ef667b55c5c978d04d26),(8275,0x3246dd03ef666455d5c808d04d10),(8285,0x3246db93ef664d55c5c6a8cf4cfb),
(8295,0x3236da23ef663655c5c538cf4ce5),(8305,0x3236d8b3ef661f55b5c3d8ce4cd0)] = true := by
  decide +kernel

private def c7_89 : run g7 7 65536 4096 cl7 8315 [
(8315,0x3246d733ef660855c5c268ce4cba),(8325,0x3246d5c3ef65f155b5c108cd4ca4),(8335,0x3236d453ee65db55a5bfa8cc4c8f),(8345,0x3236d2e3ee65c455b5be38cc4c79),
(8355,0x3236d173ee65ad55a5bcd8cb4c64),(8365,0x3226d003ee659655b5bb68cb4c4e),(8375,0x3226ce93ee657f55a5ba08ca4c39),(8385,0x3236cd13ee65685595b8a8ca4c23),
(8395,0x3236cba3ed655255a5b738c94c0e),(8405,0x3226ca33ed653b5595b5d8c94bf8)] = true := by
  decide +kernel

private def c7_90 : run g7 7 65536 4096 cl7 8415 [
(8415,0x3226c8c3ed65245595b478c84be3),(8425,0x3226c753ed650d5595b308c84bcd),(8435,0x3226c5e3ed64f65585b1a8c74bb8),(8445,0x3226c473ec64e05585b048c64ba3),
(8455,0x3216c303ec64c95585aed8c64b8d),(8465,0x3216c193ec64b25585ad78c64b78),(8475,0x3216c023ec649b5575ac18c64b62),(8485,0x3216beb3ec64855575aab8c54b4d),
(8495,0x3216bd43ec646e5575a948c44b38),(8505,0x3216bbd3ec64575575a7e8c44b22)] = true := by
  decide +kernel

private def c7_91 : run g7 7 65536 4096 cl7 8515 [
(8515,0x3216ba63eb64415565a688c34b0d),(8525,0x3206b8f3eb642a5565a528c24af8),(8535,0x3206b783eb64135565a3b8c24ae2),(8545,0x3206b613ea63fd5565a258c14acd),
(8555,0x3206b4a3ea63e65555a0f8c14ab8),(8565,0x3206b333eb63cf55559f98c14aa2),(8575,0x3206b1c3ea63b955459e38c04a8d),(8585,0x3206b053ea63a255459cd8bf4a78),
(8595,0x3206aee3ea638b55559b68be4a63),(8605,0x3206ad73e9637555459a08bf4a4d)] = true := by
  decide +kernel

private def c7_92 : run g7 7 65536 4096 cl7 8615 [
(8615,0x3206ac03ea635e554598a8be4a38),(8625,0x3206aa93ea634755359748bd4a23),(8635,0x3206a923e96331553595e8bc4a0e),(8645,0x3206a7b3e9631a55359488bd49f8),
(8655,0x3206a643e9630455259328bc49e3),(8665,0x3206a4d3e962ed552591c8bb49ce),(8675,0x31f6a373e862d755259068ba49b9),(8685,0x31f6a203e862c055258ef8ba49a4),
(8695,0x31f6a093e862aa55258d98b9498f),(8705,0x31f69f23e8629355258c38b94979)] = true := by
  decide +kernel

private def c7_93 : run g7 7 65536 4096 cl7 8715 [
(8715,0x31f69db3e7627d55158ad8b94964),(8725,0x31f69c43e8626655158978b8494f),(8735,0x31e69ae3e7625055158818b7493a),(8745,0x31e69973e76239550586b8b74925),
(8755,0x31e69803e7622355058558b64910),(8765,0x31e69693e7620c550583f8b548fb),(8775,0x31e69523e661f655058298b548e6),(8785,0x31d693c3e761df54f58138b448d1),
(8795,0x31d69253e661c954f57fd8b448bc),(8805,0x31d690e3e761b254f57e78b348a7)] = true := by
  decide +kernel

private def c7_94 : run g7 7 65536 4096 cl7 8815 [
(8815,0x31d68f73e6619c54e57d28b24892),(8825,0x31d68e13e6618554e57bc8b2487d),(8835,0x31d68ca3e6616f54d57a68b14868),(8845,0x31d68b33e5615954d57908b14853),
(8855,0x31d689c3e6614254d577a8b0483e),(8865,0x31c68863e5612c54d57648b04829),(8875,0x31c686f3e5611654d574e8af4814),(8885,0x31d68583e560ff54d57388af47ff),
(8895,0x31c68423e560e954d57228ae47ea),(8905,0x31c682b3e460d354b570d8ae47d5)] = true := by
  decide +kernel

private def c7_95 : run g7 7 65536 4096 cl7 8915 [
(8915,0x31c68143e560bc54b56f78ad47c0),(8925,0x31b67fe3e460a654b56e18ad47ab),(8935,0x31c67e73e4609054b56cb8ac4796),(8945,0x31c67d03e4607954b56b58ac4781),
(8955,0x31b67ba3e4606354a56a08ab476d),(8965,0x31b67a33e3604d54a568a8aa4758),(8975,0x31b678d3e4603654a56748aa4743),(8985,0x31b67763e3602054a565e8a9472e),
(8995,0x31b675f3e3600a54a56488a94719),(9005,0x31a67493e25ff454956338a94704)] = true := by
  decide +kernel

private def c7_96 : run g7 7 65536 4096 cl7 9015 [
(9015,0x31b67323e35fdd549561d8a746f0),(9025,0x31a671c3e35fc754956078a746db),(9035,0x31a67053e25fb154955f18a746c6),(9045,0x31a66ef3e25f9b54855dc8a646b1),
(9055,0x31a66d83e15f8554855c68a5469d),(9065,0x31a66c13e25f6e54855b08a54688),(9075,0x31a66ab3e25f58547559b8a44673),(9085,0x31a66943e15f4254755858a4465e),
(9095,0x319667e3e15f2c547556f8a3464a),(9105,0x31a66673e15f16546555a8a34635)] = true := by
  decide +kernel

private def c7_97 : run g7 7 65536 4096 cl7 9115 [
(9115,0x31966513e05f0054655448a24620),(9125,0x319663b3e15ee9546552e8a1460c),(9135,0x31966243e15ed354555198a145f7),(9145,0x318660e3e05ebd54555038a145e2),
(9155,0x31965f73e05ea754454ee89f45ce),(9165,0x31865e13e05e9154554d889f45b9),(9175,0x31965ca3df5e7b54454c389e45a5),(9185,0x31865b43df5e6554454ad89e4590),
(9195,0x319659d3df5e4f544549789e457b),(9205,0x31865873df5e39543548289d4567)] = true := by
  decide +kernel

private def c7_98 : run g7 7 65536 4096 cl7 9215 [
(9215,0x31765713de5e23543546c89c4552),(9225,0x318655a3de5e0d543545789b453e),(9235,0x31765443de5df7543544189b4529),(9245,0x317652e3df5de0542542c89a4515),
(9255,0x31765173df5dca542541689a4500),(9265,0x31765013de5db4541540189944ec),(9275,0x31764ea3de5d9e54253eb89944d7),(9285,0x31764d43de5d8854153d689844c3),
(9295,0x31764be3dd5d7354153c089844ae),(9305,0x31764a73dd5d5d54053ab897449a)] = true := by
  decide +kernel

private def c7_99 : run g7 7 65536 4096 cl7 9315 [
(9315,0x31764913dd5d4754153958964485),(9325,0x316647b3dc5d3154053808954471),(9335,0x31664653dc5d1b53f536b895445c),(9345,0x316644e3dc5d0554053558944448),
(9355,0x31664383dc5cef53f53408934434),(9365,0x31664223dc5cd953f532a893441f),(9375,0x315640c3dc5cc353e5315892440b),(9385,0x31663f53dc5cad53e530089243f6),
(9395,0x31563df3dc5c9753e52ea89243e2),(9405,0x31563c93dc5c8153e52d589143ce)] = true := by
  decide +kernel

private def c7_100 : run g7 7 65536 4096 cl7 9415 [
(9415,0x31563b33db5c6c53d52c089143b9),(9425,0x315639c3db5c5653d52aa89043a5),(9435,0x31563863db5c4053d529588f4391),(9445,0x31563703da5c2a53c528088f437c),
(9455,0x314635a3da5c1453c526a88e4368),(9465,0x31463443da5bfe53c525588d4354),(9475,0x315632d3d95be953b524088c4340),(9485,0x31463173d95bd353b522b88c432b),
(9495,0x31463013d95bbd53b521588c4317),(9505,0x31462eb3d95ba753b520088b4303)] = true := by
  decide +kernel

private def c7_101 : run g7 7 65536 4096 cl7 9515 [
(9515,0x31462d53da5b9153a51eb88a42ef),(9525,0x31362bf3d95b7c53a51d688a42da),(9535,0x31362a93d95b6653a51c088942c6),(9545,0x31362933d95b5053a51ab88842b2),
(9555,0x314627c3d95b3a5395196888429e),(9565,0x31362663d85b255395181887428a),(9575,0x31362503d85b0f538516c8864276),(9585,0x313623a3d85af953851578864261),
(9595,0x31362243d75ae45385141886424d),(9605,0x313620e3d75ace538512c8854239)] = true := by
  decide +kernel

private def c7_102 : run g7 7 65536 4096 cl7 9615 [
(9615,0x31261f83d75ab853751178844225),(9625,0x31261e23d75aa353751028834211),(9635,0x31261cc3d75a8d53650ed88341fd),(9645,0x31261b63d75a7753650d888241e9),
(9655,0x31261a03d65a6253650c388141d5),(9665,0x312618a3d65a4c53550ae88141c1),(9675,0x31161743d65a36536509888041ad),(9685,0x311615e3d65a21535508387f4199),
(9695,0x31161483d65a0b535506e87f4185),(9705,0x31161323d559f6535505987e4171)] = true := by
  decide +kernel

private def c7_103 : run g7 7 65536 4096 cl7 9715 [
(9715,0x311611c3d559e0534504487e415d),(9725,0x31161063d559ca534502f87d4149),(9735,0x31160f03d559b5534501a87c4135),(9745,0x31160da3d5599f533500587c4121),
(9755,0x31160c43d4598a5334ff087b410d),(9765,0x31060af3d459745334fdb87b40f9),(9775,0x31060993d4595f5334fc687a40e5),(9785,0x31060833d459495324fb187940d1),
(9795,0x310606d3d359345324f9c87940bd),(9805,0x31060573d4591e5324f8787840a9)] = true := by
  decide +kernel

private def c7_104 : run g7 7 65536 4096 cl7 9815 [
(9815,0x31060413d359095314f738784095),(9825,0x310602b3d358f35304f5e8764082),(9835,0x31060153d258de5304f49876406e),(9845,0x30f60003d358c85304f34875405a),
(9855,0x30f5fea3d258b35304f1f8754046),(9865,0x30f5fd43d3589d5304f0a8754032),(9875,0x30f5fbe3d2588852f4ef5874401e),(9885,0x30f5fa83d2587252f4ee0873400b),
(9895,0x30e5f933d2585d52f4ecb8723ff7),(9905,0x30e5f7d3d1584852e4eb78723fe3)] = true := by
  decide +kernel

private def c7_105 : run g7 7 65536 4096 cl7 9915 [
(9915,0x30e5f673d1583252e4ea28713fcf),(9925,0x30e5f513d1581d52e4e8d8703fbc),(9935,0x30d5f3c3d1580752d4e788703fa8),(9945,0x30d5f263d157f252d4e6386f3f94),
(9955,0x30d5f103d057dd52c4e4f86f3f80),(9965,0x30d5efa3d157c752c4e3a86e3f6d),(9975,0x30d5ee53d057b252c4e2586d3f59),(9985,0x30d5ecf3d0579d52c4e1086d3f45),
(9995,0x30d5eb93d0578752b4dfc86c3f32)] = true := by
  decide +kernel

private theorem q7_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 1065) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 525 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 255 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 25 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c7_0 hk
      · rcases Nat.lt_or_ge d 165 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 25 + 10 * k := ⟨(d - 25) / 10, by omega, by omega⟩
          exact run_sound _ 25 k c7_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 165 + 10 * k := ⟨(d - 165) / 10, by omega, by omega⟩
          exact run_sound _ 165 k c7_2 hk
    · rcases Nat.lt_or_ge d 345 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 255 + 10 * k := ⟨(d - 255) / 10, by omega, by omega⟩
        exact run_sound _ 255 k c7_3 hk
      · rcases Nat.lt_or_ge d 435 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 345 + 10 * k := ⟨(d - 345) / 10, by omega, by omega⟩
          exact run_sound _ 345 k c7_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 435 + 10 * k := ⟨(d - 435) / 10, by omega, by omega⟩
          exact run_sound _ 435 k c7_5 hk
  · rcases Nat.lt_or_ge d 795 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 615 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 525 + 10 * k := ⟨(d - 525) / 10, by omega, by omega⟩
        exact run_sound _ 525 k c7_6 hk
      · rcases Nat.lt_or_ge d 705 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 615 + 10 * k := ⟨(d - 615) / 10, by omega, by omega⟩
          exact run_sound _ 615 k c7_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 705 + 10 * k := ⟨(d - 705) / 10, by omega, by omega⟩
          exact run_sound _ 705 k c7_8 hk
    · rcases Nat.lt_or_ge d 885 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 795 + 10 * k := ⟨(d - 795) / 10, by omega, by omega⟩
        exact run_sound _ 795 k c7_9 hk
      · rcases Nat.lt_or_ge d 975 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 885 + 10 * k := ⟨(d - 885) / 10, by omega, by omega⟩
          exact run_sound _ 885 k c7_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 975 + 10 * k := ⟨(d - 975) / 10, by omega, by omega⟩
          exact run_sound _ 975 k c7_11 hk

private theorem q7_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1065 ≤ d) (hd : d < 2145) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 1605 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 1335 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 1155 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1065 + 10 * k := ⟨(d - 1065) / 10, by omega, by omega⟩
        exact run_sound _ 1065 k c7_12 hk
      · rcases Nat.lt_or_ge d 1245 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1155 + 10 * k := ⟨(d - 1155) / 10, by omega, by omega⟩
          exact run_sound _ 1155 k c7_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1245 + 10 * k := ⟨(d - 1245) / 10, by omega, by omega⟩
          exact run_sound _ 1245 k c7_14 hk
    · rcases Nat.lt_or_ge d 1425 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1335 + 10 * k := ⟨(d - 1335) / 10, by omega, by omega⟩
        exact run_sound _ 1335 k c7_15 hk
      · rcases Nat.lt_or_ge d 1515 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1425 + 10 * k := ⟨(d - 1425) / 10, by omega, by omega⟩
          exact run_sound _ 1425 k c7_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1515 + 10 * k := ⟨(d - 1515) / 10, by omega, by omega⟩
          exact run_sound _ 1515 k c7_17 hk
  · rcases Nat.lt_or_ge d 1875 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 1695 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1605 + 10 * k := ⟨(d - 1605) / 10, by omega, by omega⟩
        exact run_sound _ 1605 k c7_18 hk
      · rcases Nat.lt_or_ge d 1785 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1695 + 10 * k := ⟨(d - 1695) / 10, by omega, by omega⟩
          exact run_sound _ 1695 k c7_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1785 + 10 * k := ⟨(d - 1785) / 10, by omega, by omega⟩
          exact run_sound _ 1785 k c7_20 hk
    · rcases Nat.lt_or_ge d 1965 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1875 + 10 * k := ⟨(d - 1875) / 10, by omega, by omega⟩
        exact run_sound _ 1875 k c7_21 hk
      · rcases Nat.lt_or_ge d 2055 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 1965 + 10 * k := ⟨(d - 1965) / 10, by omega, by omega⟩
          exact run_sound _ 1965 k c7_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2055 + 10 * k := ⟨(d - 2055) / 10, by omega, by omega⟩
          exact run_sound _ 2055 k c7_23 hk

private theorem q7_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 2145 ≤ d) (hd : d < 3225) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 2685 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 2415 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 2235 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2145 + 10 * k := ⟨(d - 2145) / 10, by omega, by omega⟩
        exact run_sound _ 2145 k c7_24 hk
      · rcases Nat.lt_or_ge d 2325 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2235 + 10 * k := ⟨(d - 2235) / 10, by omega, by omega⟩
          exact run_sound _ 2235 k c7_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2325 + 10 * k := ⟨(d - 2325) / 10, by omega, by omega⟩
          exact run_sound _ 2325 k c7_26 hk
    · rcases Nat.lt_or_ge d 2505 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2415 + 10 * k := ⟨(d - 2415) / 10, by omega, by omega⟩
        exact run_sound _ 2415 k c7_27 hk
      · rcases Nat.lt_or_ge d 2595 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2505 + 10 * k := ⟨(d - 2505) / 10, by omega, by omega⟩
          exact run_sound _ 2505 k c7_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2595 + 10 * k := ⟨(d - 2595) / 10, by omega, by omega⟩
          exact run_sound _ 2595 k c7_29 hk
  · rcases Nat.lt_or_ge d 2955 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 2775 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2685 + 10 * k := ⟨(d - 2685) / 10, by omega, by omega⟩
        exact run_sound _ 2685 k c7_30 hk
      · rcases Nat.lt_or_ge d 2865 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2775 + 10 * k := ⟨(d - 2775) / 10, by omega, by omega⟩
          exact run_sound _ 2775 k c7_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2865 + 10 * k := ⟨(d - 2865) / 10, by omega, by omega⟩
          exact run_sound _ 2865 k c7_32 hk
    · rcases Nat.lt_or_ge d 3045 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 2955 + 10 * k := ⟨(d - 2955) / 10, by omega, by omega⟩
        exact run_sound _ 2955 k c7_33 hk
      · rcases Nat.lt_or_ge d 3135 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3045 + 10 * k := ⟨(d - 3045) / 10, by omega, by omega⟩
          exact run_sound _ 3045 k c7_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3135 + 10 * k := ⟨(d - 3135) / 10, by omega, by omega⟩
          exact run_sound _ 3135 k c7_35 hk

private theorem q7_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3225 ≤ d) (hd : d < 4305) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 3765 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 3495 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 3315 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3225 + 10 * k := ⟨(d - 3225) / 10, by omega, by omega⟩
        exact run_sound _ 3225 k c7_36 hk
      · rcases Nat.lt_or_ge d 3405 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3315 + 10 * k := ⟨(d - 3315) / 10, by omega, by omega⟩
          exact run_sound _ 3315 k c7_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3405 + 10 * k := ⟨(d - 3405) / 10, by omega, by omega⟩
          exact run_sound _ 3405 k c7_38 hk
    · rcases Nat.lt_or_ge d 3585 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3495 + 10 * k := ⟨(d - 3495) / 10, by omega, by omega⟩
        exact run_sound _ 3495 k c7_39 hk
      · rcases Nat.lt_or_ge d 3675 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3585 + 10 * k := ⟨(d - 3585) / 10, by omega, by omega⟩
          exact run_sound _ 3585 k c7_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3675 + 10 * k := ⟨(d - 3675) / 10, by omega, by omega⟩
          exact run_sound _ 3675 k c7_41 hk
  · rcases Nat.lt_or_ge d 4035 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 3855 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3765 + 10 * k := ⟨(d - 3765) / 10, by omega, by omega⟩
        exact run_sound _ 3765 k c7_42 hk
      · rcases Nat.lt_or_ge d 3945 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3855 + 10 * k := ⟨(d - 3855) / 10, by omega, by omega⟩
          exact run_sound _ 3855 k c7_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 3945 + 10 * k := ⟨(d - 3945) / 10, by omega, by omega⟩
          exact run_sound _ 3945 k c7_44 hk
    · rcases Nat.lt_or_ge d 4125 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4035 + 10 * k := ⟨(d - 4035) / 10, by omega, by omega⟩
        exact run_sound _ 4035 k c7_45 hk
      · rcases Nat.lt_or_ge d 4215 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4125 + 10 * k := ⟨(d - 4125) / 10, by omega, by omega⟩
          exact run_sound _ 4125 k c7_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4215 + 10 * k := ⟨(d - 4215) / 10, by omega, by omega⟩
          exact run_sound _ 4215 k c7_47 hk

private theorem q7_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4305 ≤ d) (hd : d < 5415) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 4845 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 4575 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 4395 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4305 + 10 * k := ⟨(d - 4305) / 10, by omega, by omega⟩
        exact run_sound _ 4305 k c7_48 hk
      · rcases Nat.lt_or_ge d 4485 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4395 + 10 * k := ⟨(d - 4395) / 10, by omega, by omega⟩
          exact run_sound _ 4395 k c7_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4485 + 10 * k := ⟨(d - 4485) / 10, by omega, by omega⟩
          exact run_sound _ 4485 k c7_50 hk
    · rcases Nat.lt_or_ge d 4665 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4575 + 10 * k := ⟨(d - 4575) / 10, by omega, by omega⟩
        exact run_sound _ 4575 k c7_51 hk
      · rcases Nat.lt_or_ge d 4755 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4665 + 10 * k := ⟨(d - 4665) / 10, by omega, by omega⟩
          exact run_sound _ 4665 k c7_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4755 + 10 * k := ⟨(d - 4755) / 10, by omega, by omega⟩
          exact run_sound _ 4755 k c7_53 hk
  · rcases Nat.lt_or_ge d 5115 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 4935 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4845 + 10 * k := ⟨(d - 4845) / 10, by omega, by omega⟩
        exact run_sound _ 4845 k c7_54 hk
      · rcases Nat.lt_or_ge d 5025 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 4935 + 10 * k := ⟨(d - 4935) / 10, by omega, by omega⟩
          exact run_sound _ 4935 k c7_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 5025 + 10 * k := ⟨(d - 5025) / 10, by omega, by omega⟩
          exact run_sound _ 5025 k c7_56 hk
    · rcases Nat.lt_or_ge d 5215 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5115 + 10 * k := ⟨(d - 5115) / 10, by omega, by omega⟩
        exact run_sound _ 5115 k c7_57 hk
      · rcases Nat.lt_or_ge d 5315 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5215 + 10 * k := ⟨(d - 5215) / 10, by omega, by omega⟩
          exact run_sound _ 5215 k c7_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5315 + 10 * k := ⟨(d - 5315) / 10, by omega, by omega⟩
          exact run_sound _ 5315 k c7_59 hk

private theorem q7_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5415 ≤ d) (hd : d < 6615) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 6015 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 5715 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 5515 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5415 + 10 * k := ⟨(d - 5415) / 10, by omega, by omega⟩
        exact run_sound _ 5415 k c7_60 hk
      · rcases Nat.lt_or_ge d 5615 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5515 + 10 * k := ⟨(d - 5515) / 10, by omega, by omega⟩
          exact run_sound _ 5515 k c7_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5615 + 10 * k := ⟨(d - 5615) / 10, by omega, by omega⟩
          exact run_sound _ 5615 k c7_62 hk
    · rcases Nat.lt_or_ge d 5815 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5715 + 10 * k := ⟨(d - 5715) / 10, by omega, by omega⟩
        exact run_sound _ 5715 k c7_63 hk
      · rcases Nat.lt_or_ge d 5915 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5815 + 10 * k := ⟨(d - 5815) / 10, by omega, by omega⟩
          exact run_sound _ 5815 k c7_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 5915 + 10 * k := ⟨(d - 5915) / 10, by omega, by omega⟩
          exact run_sound _ 5915 k c7_65 hk
  · rcases Nat.lt_or_ge d 6315 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 6115 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6015 + 10 * k := ⟨(d - 6015) / 10, by omega, by omega⟩
        exact run_sound _ 6015 k c7_66 hk
      · rcases Nat.lt_or_ge d 6215 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6115 + 10 * k := ⟨(d - 6115) / 10, by omega, by omega⟩
          exact run_sound _ 6115 k c7_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6215 + 10 * k := ⟨(d - 6215) / 10, by omega, by omega⟩
          exact run_sound _ 6215 k c7_68 hk
    · rcases Nat.lt_or_ge d 6415 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6315 + 10 * k := ⟨(d - 6315) / 10, by omega, by omega⟩
        exact run_sound _ 6315 k c7_69 hk
      · rcases Nat.lt_or_ge d 6515 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6415 + 10 * k := ⟨(d - 6415) / 10, by omega, by omega⟩
          exact run_sound _ 6415 k c7_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6515 + 10 * k := ⟨(d - 6515) / 10, by omega, by omega⟩
          exact run_sound _ 6515 k c7_71 hk

private theorem q7_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6615 ≤ d) (hd : d < 7815) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 7215 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 6915 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 6715 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6615 + 10 * k := ⟨(d - 6615) / 10, by omega, by omega⟩
        exact run_sound _ 6615 k c7_72 hk
      · rcases Nat.lt_or_ge d 6815 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6715 + 10 * k := ⟨(d - 6715) / 10, by omega, by omega⟩
          exact run_sound _ 6715 k c7_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6815 + 10 * k := ⟨(d - 6815) / 10, by omega, by omega⟩
          exact run_sound _ 6815 k c7_74 hk
    · rcases Nat.lt_or_ge d 7015 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 6915 + 10 * k := ⟨(d - 6915) / 10, by omega, by omega⟩
        exact run_sound _ 6915 k c7_75 hk
      · rcases Nat.lt_or_ge d 7115 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7015 + 10 * k := ⟨(d - 7015) / 10, by omega, by omega⟩
          exact run_sound _ 7015 k c7_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7115 + 10 * k := ⟨(d - 7115) / 10, by omega, by omega⟩
          exact run_sound _ 7115 k c7_77 hk
  · rcases Nat.lt_or_ge d 7515 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 7315 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7215 + 10 * k := ⟨(d - 7215) / 10, by omega, by omega⟩
        exact run_sound _ 7215 k c7_78 hk
      · rcases Nat.lt_or_ge d 7415 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7315 + 10 * k := ⟨(d - 7315) / 10, by omega, by omega⟩
          exact run_sound _ 7315 k c7_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7415 + 10 * k := ⟨(d - 7415) / 10, by omega, by omega⟩
          exact run_sound _ 7415 k c7_80 hk
    · rcases Nat.lt_or_ge d 7615 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7515 + 10 * k := ⟨(d - 7515) / 10, by omega, by omega⟩
        exact run_sound _ 7515 k c7_81 hk
      · rcases Nat.lt_or_ge d 7715 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7615 + 10 * k := ⟨(d - 7615) / 10, by omega, by omega⟩
          exact run_sound _ 7615 k c7_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7715 + 10 * k := ⟨(d - 7715) / 10, by omega, by omega⟩
          exact run_sound _ 7715 k c7_83 hk

private theorem q7_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 7815 ≤ d) (hd : d < 9015) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 8415 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 8115 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 7915 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7815 + 10 * k := ⟨(d - 7815) / 10, by omega, by omega⟩
        exact run_sound _ 7815 k c7_84 hk
      · rcases Nat.lt_or_ge d 8015 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 7915 + 10 * k := ⟨(d - 7915) / 10, by omega, by omega⟩
          exact run_sound _ 7915 k c7_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8015 + 10 * k := ⟨(d - 8015) / 10, by omega, by omega⟩
          exact run_sound _ 8015 k c7_86 hk
    · rcases Nat.lt_or_ge d 8215 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8115 + 10 * k := ⟨(d - 8115) / 10, by omega, by omega⟩
        exact run_sound _ 8115 k c7_87 hk
      · rcases Nat.lt_or_ge d 8315 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8215 + 10 * k := ⟨(d - 8215) / 10, by omega, by omega⟩
          exact run_sound _ 8215 k c7_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8315 + 10 * k := ⟨(d - 8315) / 10, by omega, by omega⟩
          exact run_sound _ 8315 k c7_89 hk
  · rcases Nat.lt_or_ge d 8715 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 8515 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8415 + 10 * k := ⟨(d - 8415) / 10, by omega, by omega⟩
        exact run_sound _ 8415 k c7_90 hk
      · rcases Nat.lt_or_ge d 8615 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8515 + 10 * k := ⟨(d - 8515) / 10, by omega, by omega⟩
          exact run_sound _ 8515 k c7_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8615 + 10 * k := ⟨(d - 8615) / 10, by omega, by omega⟩
          exact run_sound _ 8615 k c7_92 hk
    · rcases Nat.lt_or_ge d 8815 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8715 + 10 * k := ⟨(d - 8715) / 10, by omega, by omega⟩
        exact run_sound _ 8715 k c7_93 hk
      · rcases Nat.lt_or_ge d 8915 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8815 + 10 * k := ⟨(d - 8815) / 10, by omega, by omega⟩
          exact run_sound _ 8815 k c7_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 8915 + 10 * k := ⟨(d - 8915) / 10, by omega, by omega⟩
          exact run_sound _ 8915 k c7_95 hk

private theorem q7_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9015 ≤ d) (hd : d < 10005) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 9515 with hx96_106 | hx96_106
  · rcases Nat.lt_or_ge d 9215 with hx96_101 | hx96_101
    · rcases Nat.lt_or_ge d 9115 with hx96_98 | hx96_98
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9015 + 10 * k := ⟨(d - 9015) / 10, by omega, by omega⟩
        exact run_sound _ 9015 k c7_96 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9115 + 10 * k := ⟨(d - 9115) / 10, by omega, by omega⟩
        exact run_sound _ 9115 k c7_97 hk
    · rcases Nat.lt_or_ge d 9315 with hx98_101 | hx98_101
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9215 + 10 * k := ⟨(d - 9215) / 10, by omega, by omega⟩
        exact run_sound _ 9215 k c7_98 hk
      · rcases Nat.lt_or_ge d 9415 with hx99_101 | hx99_101
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9315 + 10 * k := ⟨(d - 9315) / 10, by omega, by omega⟩
          exact run_sound _ 9315 k c7_99 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9415 + 10 * k := ⟨(d - 9415) / 10, by omega, by omega⟩
          exact run_sound _ 9415 k c7_100 hk
  · rcases Nat.lt_or_ge d 9715 with hx101_106 | hx101_106
    · rcases Nat.lt_or_ge d 9615 with hx101_103 | hx101_103
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9515 + 10 * k := ⟨(d - 9515) / 10, by omega, by omega⟩
        exact run_sound _ 9515 k c7_101 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9615 + 10 * k := ⟨(d - 9615) / 10, by omega, by omega⟩
        exact run_sound _ 9615 k c7_102 hk
    · rcases Nat.lt_or_ge d 9815 with hx103_106 | hx103_106
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9715 + 10 * k := ⟨(d - 9715) / 10, by omega, by omega⟩
        exact run_sound _ 9715 k c7_103 hk
      · rcases Nat.lt_or_ge d 9915 with hx104_106 | hx104_106
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 9815 + 10 * k := ⟨(d - 9815) / 10, by omega, by omega⟩
          exact run_sound _ 9815 k c7_104 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 9915 + 10 * k := ⟨(d - 9915) / 10, by omega, by omega⟩
          exact run_sound _ 9915 k c7_105 hk

theorem r7 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((7 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 7 a d) (h2 : pr 7 a d < 10 ^ 33) (hd : d < 10005) :
    ¬ IsPalindrome (pr 7 a d) := by
  have key : ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
    rcases Nat.lt_or_ge d 4305 with hx0_9 | hx0_9
    · rcases Nat.lt_or_ge d 2145 with hx0_4 | hx0_4
      · rcases Nat.lt_or_ge d 1065 with hx0_2 | hx0_2
        · exact q7_0 hd10 (by omega) (by omega)
        · exact q7_1 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 3225 with hx2_4 | hx2_4
        · exact q7_2 hd10 (by omega) (by omega)
        · exact q7_3 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 6615 with hx4_9 | hx4_9
      · rcases Nat.lt_or_ge d 5415 with hx4_6 | hx4_6
        · exact q7_4 hd10 (by omega) (by omega)
        · exact q7_5 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 7815 with hx6_9 | hx6_9
        · exact q7_6 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 9015 with hx7_9 | hx7_9
          · exact q7_7 hd10 (by omega) (by omega)
          · exact q7_8 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e7 cov7 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a d ha hd10 ha5 hw hs P h1 h2 hpal
  change 10 ^ 32 ≤ ∏ i ∈ range 7, (a + i * d) at h1
  change ∏ i ∈ range 7, (a + i * d) < 10 ^ 33 at h2
  change IsPalindrome (∏ i ∈ range 7, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r7 ha hd10 ha5 hw h1 h2 hs hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1.result
