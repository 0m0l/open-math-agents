import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

private def c7_0 : run g7 7 65536 4096 cl7 11205 [
(11205,0x4609b4157c90e877a831dc4d6d91),(11215,0x4609b2a57c90d177a8306c4c6d7c),(11225,0x4609b1257c90ba77982f0c4c6d66),(11235,0x4609afb57c90a277a82d9c4b6d50),
(11245,0x45f9ae457c908b77a82c2c4b6d3a),(11255,0x4609acc57c907477982acc4b6d24),(11265,0x45f9ab557c905d7798295c496d0f)] = true := by
  decide +kernel

private def c7_1 : run g7 7 65536 4096 cl7 11275 [
(11275,0x4609a9d57b9046779827ec496cf9),(11285,0x4609a8657b902f7788268c496ce3),(11295,0x45f9a6f57b90187788251c496ccd),(11305,0x4609a5757b9001777823bc486cb7),
(11315,0x45f9a4057b8fea7788224c476ca2),(11325,0x45f9a2957a8fd3778820dc476c8c),(11335,0x45f9a1157a8fbc77781f7c466c76)] = true := by
  decide +kernel

private def c7_2 : run g7 7 65536 4096 cl7 11345 [
(11345,0x45f99fa57a8fa577781e0c466c60),(11355,0x45e99e357a8f8e77681cac456c4b),(11365,0x45f99cb57a8f7777781b3c456c35),(11375,0x45f99b457a8f60776819dc456c1f),
(11385,0x45e999d5798f497768186c436c0a),(11395,0x45e99865798f327758170c436bf4),(11405,0x45e996e5798f1b7758159c436bde)] = true := by
  decide +kernel

private def c7_3 : run g7 7 65536 4096 cl7 11415 [
(11415,0x45e99575798f047768142c426bc9),(11425,0x45e99405798eed775812cc426bb3),(11435,0x45d99295798ed67758115c416b9d),(11445,0x45e99115798ebf77480ffc406b88),
(11455,0x45e98fa5798ea877580e8c406b72),(11465,0x45d98e35788e9177480d2c406b5c),(11475,0x45d98cc5788e7a77480bbc3f6b47)] = true := by
  decide +kernel

private def c7_4 : run g7 7 65536 4096 cl7 11485 [
(11485,0x45d98b45788e6377380a5c3f6b31),(11495,0x45d989d5788e4c773808fc3f6b1b),(11505,0x45d98865778e367738078c3d6b06),(11515,0x45c986f5778e1f7728062c3d6af0),
(11525,0x45c98585778e08773804bc3c6adb),(11535,0x45d98405778df17728035c3c6ac5),(11545,0x45d98295778dda772801ec3c6aaf)] = true := by
  decide +kernel

private def c7_5 : run g7 7 65536 4096 cl7 11555 [
(11555,0x45c98125778dc37718008c3b6a9a),(11565,0x45c97fb5778dac7727ff1c3b6a84),(11575,0x45c97e45778d957717fdbc3a6a6f),(11585,0x45c97cc5768d7f7707fc5c3a6a59),
(11595,0x45c97b55768d687717faec396a44),(11605,0x45c979e5768d517707f98c396a2e),(11615,0x45c97875768d3a7717f81c386a19)] = true := by
  decide +kernel

private def c7_6 : run g7 7 65536 4096 cl7 11625 [
(11625,0x45b97705768d237707f6bc386a03),(11635,0x45b97595768d0c76f7f55c3769ee),(11645,0x45b97425768cf57707f3ec3769d8),(11655,0x45c972a5758cdf76f7f28c3669c3),
(11665,0x45b97135758cc876e7f12c3669ad),(11675,0x45b96fc5758cb176f7efbc356998),(11685,0x45b96e55758c9a76e7ee5c356982)] = true := by
  decide +kernel

private def c7_7 : run g7 7 65536 4096 cl7 11695 [
(11695,0x45b96ce5758c8376e7ecfc34696d),(11705,0x45a96b75748c6d76e7eb8c346957),(11715,0x45a96a05748c5676e7ea2c336942),(11725,0x45a96895748c3f76d7e8cc33692c),
(11735,0x45a96725748c2876d7e75c326917),(11745,0x45a965b5738c1276d7e5fc316902),(11755,0x45996445738bfb76c7e49c3168ec)] = true := by
  decide +kernel

private def c7_8 : run g7 7 65536 4096 cl7 11765 [
(11765,0x459962d5738be476c7e33c3068d7),(11775,0x45996165738bcd76c7e1cc3068c1),(11785,0x45995ff5738bb776c7e06c2f68ac),(11795,0x45a95e75738ba076b7df0c2e6897),
(11805,0x45a95d05738b8976b7ddac2e6881),(11815,0x45a95b95728b7376b7dc3c2d686c),(11825,0x45995a25728b5c76b7dadc2e6856)] = true := by
  decide +kernel

private def c7_9 : run g7 7 65536 4096 cl7 11835 [
(11835,0x459958b5728b4576a7d97c2d6841),(11845,0x45995745728b2e76a7d81c2c682c),(11855,0x459955d5718b1876a7d6ac2c6816),(11865,0x45995465728b0176a7d54c2b6801),
(11875,0x459952f5728aea7697d3ec2a67ec),(11885,0x45995185718ad47697d28c2967d7),(11895,0x45995015718abd7687d12c2a67c1)] = true := by
  decide +kernel

private def c7_10 : run g7 7 65536 4096 cl7 11905 [
(11905,0x45794eb5718aa67697cfbc2967ac),(11915,0x45794d45718a907697ce5c286797),(11925,0x45794bd5718a797687ccfc286781),(11935,0x45794a65708a637687cb9c27676c),
(11945,0x457948f5708a4c7677ca3c276757),(11955,0x45794785708a357677c8dc266742),(11965,0x45794615708a1f7677c77c26672c)] = true := by
  decide +kernel

private def c7_11 : run g7 7 65536 4096 cl7 11975 [
(11975,0x457944a5708a087677c60c256717),(11985,0x457943356f89f27677c4ac246702),(11995,0x457941c56f89db7667c34c2466ed),(12005,0x457940557089c47667c1ec2466d7),
(12015,0x45793ee56f89ae7667c08c2366c2),(12025,0x45793d756f89977657bf2c2366ad),(12035,0x45693c156e89817657bdcc226698)] = true := by
  decide +kernel

private def c7_12 : run g7 7 65536 4096 cl7 12045 [
(12045,0x45693aa56f896a7657bc6c216683),(12055,0x456939356e89547647bb0c20666e),(12065,0x456937c56e893d7647b9ac216658),(12075,0x456936556e89267647b84c206643),
(12085,0x456934e56e89107637b6ec1f662e),(12095,0x456933756e88f97647b57c1f6619),(12105,0x455932156d88e37647b41c1e6604)] = true := by
  decide +kernel

private def c7_13 : run g7 7 65536 4096 cl7 12115 [
(12115,0x455930a56e88cc7637b2bc1d65ef),(12125,0x45592f356d88b67637b15c1d65da),(12135,0x45592dc56d889f7637affc1d65c4),(12145,0x45592c556d88897627ae9c1c65af),
(12155,0x45492af56d88727627ad3c1c659a),(12165,0x454929856c885c7627abdc1b6585),(12175,0x454928156d88457627aa7c1a6570)] = true := by
  decide +kernel

private def c7_14 : run g7 7 65536 4096 cl7 12185 [
(12185,0x455926a56c882f7617a91c1a655b),(12195,0x455925356b88197617a7bc196546),(12205,0x454923d56c88027617a65c196531),(12215,0x454922656b87ec7607a50c18651c),
(12225,0x454920f56c87d57607a3ac176507),(12235,0x45491f856b87bf75f7a24c1764f2),(12245,0x45391e256b87a875f7a0ec1664dd)] = true := by
  decide +kernel

private def c7_15 : run g7 7 65536 4096 cl7 12255 [
(12255,0x45391cb56b879275f79f8c1664c8),(12265,0x45391b456a877c75f79e2c1564b3),(12275,0x454919d56b876575f79ccc15649e),(12285,0x453918756a874f75e79b6c146489),
(12295,0x453917056a873875e79a0c146474),(12305,0x453915956a872275e798ac13645f),(12315,0x4539142569870c75e7974c13644a)] = true := by
  decide +kernel

private def c7_16 : run g7 7 65536 4096 cl7 12325 [
(12325,0x452912c56a86f575e795ec126435),(12335,0x453911556986df75d7949c116420),(12345,0x45390fe56986c975c7933c11640b),(12355,0x45290e856986b275c791dc1163f6),
(12365,0x45290d1569869c75c7907c1063e1),(12375,0x45290ba569868575c78f1c1063cc),(12385,0x45290a4569866f75c78dbc0f63b7)] = true := by
  decide +kernel

private def c7_17 : run g7 7 65536 4096 cl7 12395 [
(12395,0x452908d568865975c78c5c0e63a3),(12405,0x4529076568864375b78b0c0d638e),(12415,0x4519060568862c75b789ac0d6379),(12425,0x4519049568861675b7884c0c6364),
(12435,0x4519033567860075a786ec0c634f),(12445,0x451901c56885e975a7858c0b633a),(12455,0x451900556785d37597843c0b6325)] = true := by
  decide +kernel

private def c7_18 : run g7 7 65536 4096 cl7 12465 [
(12465,0x4508fef56785bd759782dc0a6311),(12475,0x4518fd856785a67597817c0962fc),(12485,0x4518fc156785907597801c0962e7),(12495,0x4508fab566857a75877ecc0962d2),
(12505,0x4518f94566856475877d6c0862bd),(12515,0x4508f7e567854d75877c0c0862a8),(12525,0x4508f67566853775877aac066294)] = true := by
  decide +kernel

private def c7_19 : run g7 7 65536 4096 cl7 12535 [
(12535,0x44f8f5156685217577795c06627f),(12545,0x4508f3a565850b757777fc06626a),(12555,0x4508f2356584f57577769c056255),(12565,0x44f8f0d56684de7577753c046241),
(12575,0x4508ef656584c8756773ec04622c),(12585,0x44f8ee056584b27567728c036217),(12595,0x44f8ec9564849c7567712c036202)] = true := by
  decide +kernel

private def c7_20 : run g7 7 65536 4096 cl7 12605 [
(12605,0x44f8eb3564848675576fdc0261ee),(12615,0x44f8e9c565846f75576e7c0261d9),(12625,0x44e8e86564845975576d1c0161c4),(12635,0x44f8e6f564844375476bcc0061b0),
(12645,0x44e8e59564842d75476a6c00619b),(12655,0x44f8e4256384177547690bff6186),(12665,0x44e8e2c5638401754767bbff6171)] = true := by
  decide +kernel

private def c7_21 : run g7 7 65536 4096 cl7 12675 [
(12675,0x44e8e1556483ea7547665bfe615d),(12685,0x44e8dff56383d47537650bfe6148),(12695,0x44e8de856383be753763abfc6134),(12705,0x44e8dd256383a87537624bfc611f),
(12715,0x44e8dbb5628392752760fbfc610a),(12725,0x44d8da5562837c75275f9bfb60f6),(12735,0x44d8d8f562836675175e4bfb60e1)] = true := by
  decide +kernel

private def c7_22 : run g7 7 65536 4096 cl7 12745 [
(12745,0x44d8d78562835075175cebfa60cc),(12755,0x44d8d62561833a75275b8bf960b8),(12765,0x44d8d4b561832475175a3bf960a3),(12775,0x44d8d35562830d751758dbf8608f),
(12785,0x44d8d1e56282f77507578bf8607a),(12795,0x44c8d0856182e17507562bf86065),(12805,0x44c8cf256182cb74f754dbf66051)] = true := by
  decide +kernel

private def c7_23 : run g7 7 65536 4096 cl7 12815 [
(12815,0x44c8cdb56182b57507537bf6603c),(12825,0x44c8cc5561829f74f7522bf56028),(12835,0x44b8caf560828974f750cbf56013),(12845,0x44c8c98560827374e74f7bf45fff),
(12855,0x44b8c82560825d74e74e1bf45fea),(12865,0x44c8c6b560824774e74ccbf35fd6),(12875,0x44b8c55560823174e74b6bf35fc1)] = true := by
  decide +kernel

private def c7_24 : run g7 7 65536 4096 cl7 12885 [
(12885,0x44b8c3f55f821b74d74a1bf25fad),(12895,0x44b8c2855f820574d748bbf25f98),(12905,0x44b8c1255f81ef74d7476bf05f84),(12915,0x44b8bfc55f81d974d7460bf05f6f),
(12925,0x44b8be555f81c374c744bbef5f5b),(12935,0x44b8bcf55f81ad74c7435bef5f46),(12945,0x44a8bb955e819774c7420bee5f32)] = true := by
  decide +kernel

private def c7_25 : run g7 7 65536 4096 cl7 12955 [
(12955,0x44a8ba355e818174b740bbee5f1d),(12965,0x44a8b8c55e816b74b73f5bed5f09),(12975,0x44a8b7655e815574a73e0bec5ef5),(12985,0x4498b6055d814074b73cabec5ee0),
(12995,0x44a8b4955d812a74a73b5beb5ecc),(13005,0x44a8b3355d811474a739fbeb5eb7),(13015,0x4498b1d55d80fe74a738abea5ea3)] = true := by
  decide +kernel

private def c7_26 : run g7 7 65536 4096 cl7 13025 [
(13025,0x4498b0755d80e87497375be95e8f),(13035,0x4498af055c80d2749735fbe95e7a),(13045,0x4498ada55c80bc749734abe85e66),(13055,0x4498ac455c80a67487335be75e52),
(13065,0x4488aae55c8090748731fbe75e3d),(13075,0x4498a9755b807b748730abe65e29),(13085,0x4498a8155b806574772f5be55e15)] = true := by
  decide +kernel

private def c7_27 : run g7 7 65536 4096 cl7 13095 [
(13095,0x4488a6b55b804f74872dfbe65e00),(13105,0x4488a5555b803974772cabe55dec),(13115,0x4488a3f55b802374672b5be45dd8),(13125,0x4488a2855b800d747729fbe45dc3),
(13135,0x4488a1255b7ff7746728abe35daf),(13145,0x44889fc55a7fe27467275be25d9b),(13155,0x44789e655a7fcc7457260be25d86)] = true := by
  decide +kernel

private def c7_28 : run g7 7 65536 4096 cl7 13165 [
(13165,0x44789d055a7fb6745724abe15d72),(13175,0x44789ba55a7fa07457235be05d5e),(13185,0x44789a355a7f8a7447220be05d4a),(13195,0x447898d5597f75745720abe05d35),
(13205,0x44789775597f5f74471f5bdf5d21),(13215,0x44789615597f4974471e0bde5d0d),(13225,0x446894b5597f3374371cbbdd5cf9)] = true := by
  decide +kernel

private def c7_29 : run g7 7 65536 4096 cl7 13235 [
(13235,0x44689355587f1e74371b6bdc5ce5),(13245,0x446891f5587f0874371a0bdd5cd0),(13255,0x44689095587ef2743718bbdc5cbc),(13265,0x44588f35587edc7427176bdb5ca8),
(13275,0x44688dc5577ec77427161bda5c94),(13285,0x44688c65577eb1741714cbd95c80),(13295,0x44688b05587e9b7427136bda5c6b)] = true := by
  decide +kernel

private def c7_30 : run g7 7 65536 4096 cl7 13305 [
(13305,0x445889a5587e857417121bd95c57),(13315,0x44588845577e70741710cbd85c43),(13325,0x445886e5577e5a74070f7bd75c2f),(13335,0x44588585577e4474070e2bd75c1b),
(13345,0x44588425567e2f73f70cdbd65c07),(13355,0x444882c5567e1974070b7bd55bf3),(13365,0x44488165567e0373f70a2bd45bdf)] = true := by
  decide +kernel

private def c7_31 : run g7 7 65536 4096 cl7 13375 [
(13375,0x44488005557dee73f708dbd55bca),(13385,0x44487ea5567dd873f7078bd45bb6),(13395,0x44487d45567dc273e7063bd35ba2),(13405,0x44487be5557dad73e704ebd35b8e),
(13415,0x44387a85557d9773d7039bd25b7a),(13425,0x44387925557d8173d7024bd15b66),(13435,0x443877c5547d6c73d700fbd15b52)] = true := by
  decide +kernel

private def c7_32 : run g7 7 65536 4096 cl7 13445 [
(13445,0x44387665557d5673c6ffabd05b3e),(13455,0x44387505557d4073d6fe4bcf5b2a),(13465,0x443873a5547d2b73c6fcfbcf5b16),(13475,0x44387245547d1573c6fbabce5b02),
(13485,0x443870e5537d0073c6fa5bcd5aee),(13495,0x44386f85547cea73b6f90bcd5ada),(13505,0x44286e25537cd573b6f7bbcc5ac6)] = true := by
  decide +kernel

private def c7_33 : run g7 7 65536 4096 cl7 13515 [
(13515,0x44286cc5537cbf73b6f66bcc5ab2),(13525,0x44286b65537ca973a6f51bcb5a9e),(13535,0x44286a05537c9473a6f3cbca5a8a),(13545,0x442868a5537c7e73a6f27bca5a76),
(13555,0x44286745527c697396f12bc95a62),(13565,0x441865f5527c537396efdbc95a4e),(13575,0x44186495527c3e7396ee8bc85a3a)] = true := by
  decide +kernel

private def c7_34 : run g7 7 65536 4096 cl7 13585 [
(13585,0x44186335527c287396ed3bc85a26),(13595,0x441861d5517c137386ebebc65a13),(13605,0x44186075517bfd7386ea9bc659ff),(13615,0x44185f15517be87386e94bc559eb),
(13625,0x44185db5517bd27386e7fbc559d7),(13635,0x44185c55507bbd7366e6bbc459c3),(13645,0x44185af5517ba77366e56bc459af)] = true := by
  decide +kernel

private def c7_35 : run g7 7 65536 4096 cl7 13655 [
(13655,0x440859a5507b927366e41bc3599b),(13665,0x44085845507b7c7366e2cbc35987),(13675,0x440856e5507b677356e17bc15974),(13685,0x44085585507b517356e02bc15960),
(13695,0x440854254f7b3c7356dedbc0594c),(13705,0x43f852d5507b267356dd8bc05938),(13715,0x43f851754f7b117356dc3bbf5924)] = true := by
  decide +kernel

private def c7_36 : run g7 7 65536 4096 cl7 13725 [
(13725,0x43f850154e7afc7336dafbbe5911),(13735,0x43f84eb54f7ae67336d9abbd58fd),(13745,0x43f84d554e7ad17336d85bbd58e9),(13755,0x43e84c054f7abb7336d70bbc58d5),
(13765,0x43e84aa54e7aa67336d5bbbc58c1),(13775,0x43e849454d7a917336d46bbb58ae),(13785,0x43f847e54e7a7b7336d31bba589a)] = true := by
  decide +kernel

private def c7_37 : run g7 7 65536 4096 cl7 13795 [
(13795,0x43f846854d7a667316d1dbba5886),(13805,0x43e845354e7a507316d08bba5872),(13815,0x43e843d54d7a3b7316cf3bb8585f),(13825,0x43e842754c7a267316cdebb8584b),
(13835,0x43e841154d7a107316cc9bb75837),(13845,0x43d83fc54c79fb7306cb5bb65824),(13855,0x43d83e654c79e67306ca0bb65810)] = true := by
  decide +kernel

private def c7_38 : run g7 7 65536 4096 cl7 13865 [
(13865,0x43d83d054c79d07306c8bbb557fc),(13875,0x43d83bb54c79bb7306c76bb457e9),(13885,0x43d83a554b79a672f6c62bb457d5),(13895,0x43d838f54c799072e6c4dbb357c1),
(13905,0x43c837a54b797b72e6c38bb257ae),(13915,0x43c836454b796672e6c23bb2579a),(13925,0x43c834e54b795072d6c0fbb25786)] = true := by
  decide +kernel

private def c7_39 : run g7 7 65536 4096 cl7 13935 [
(13935,0x43c833954b793b72d6bfabb05773),(13945,0x43c832354a792672d6be5bb0575f),(13955,0x43c830d54a791172c6bd1bb0574b),(13965,0x43b82f854a78fb72c6bbcbaf5738),
(13975,0x43b82e254a78e672c6ba7bae5724),(13985,0x43c82cc54978d172b6b93bad5711),(13995,0x43b82b754978bc72b6b7ebad56fd)] = true := by
  decide +kernel

private def c7_40 : run g7 7 65536 4096 cl7 14005 [
(14005,0x43b82a154978a672b6b69bac56ea),(14015,0x43b828b549789172a6b55bab56d6),(14025,0x43b8276549787c72a6b40bab56c2),(14035,0x43b8260548786772a6b2bbaa56af),
(14045,0x43a824b54978517296b17baa569b),(14055,0x43a8235548783c7296b02ba95688),(14065,0x43b821f548782772a6aedba85674)] = true := by
  decide +kernel

private def c7_41 : run g7 7 65536 4096 cl7 14075 [
(14075,0x43a820a54878127296ad9ba75661),(14085,0x43a81f454777fd7296ac4ba7564d),(14095,0x43981df54777e87286ab0ba6563a),(14105,0x43a81c954777d27286a9bba65626),
(14115,0x43981b454777bd7286a86ba55613),(14125,0x439819e54777a87276a72ba555ff),(14135,0x439818954677937276a5dba355ec)] = true := by
  decide +kernel

private def c7_42 : run g7 7 65536 4096 cl7 14145 [
(14145,0x4398173546777e7266a49ba255d9),(14155,0x438815e54677697266a34ba255c5),(14165,0x439814854677537266a20ba155b2),(14175,0x4398132546773e7266a0bba1559e),
(14185,0x438811d546772972569f7ba0558b),(14195,0x4398107545771472569e2ba05577),(14205,0x43880f254576ff72469ceb9f5564)] = true := by
  decide +kernel

private def c7_43 : run g7 7 65536 4096 cl7 14215 [
(14215,0x43780dd54576ea72469b9b9e5551),(14225,0x43880c754476d572369a5b9e553d),(14235,0x43780b254476c07246990b9d552a),(14245,0x437809c54476ab723697cb9c5517),
(14255,0x437808754376967236967b9c5503),(14265,0x437807154376817226953b9b54f0),(14275,0x437805c543766c722693eb9a54dd)] = true := by
  decide +kernel

private def c7_44 : run g7 7 65536 4096 cl7 14285 [
(14285,0x43780465437657722692ab9a54c9),(14295,0x436803154376417226915b9954b6),(14305,0x437801b543762c7216901b9854a3),(14315,0x4368006543761772168ecb98548f),
(14325,0x4367ff1543760272168d8b97547c),(14335,0x4367fdb54275ed72068c4b965469),(14345,0x4367fc654275d872068afb965455)] = true := by
  decide +kernel

private def c7_45 : run g7 7 65536 4096 cl7 14355 [
(14355,0x4367fb054275c371f689bb955442),(14365,0x4357f9b54275ae7206886b94542f),(14375,0x4357f86542759971f6872b93541c),(14385,0x4357f70541758471e685eb935408),
(14395,0x4357f5b541756f71f6849b9253f5),(14405,0x4347f46540755b71e6835b9153e2),(14415,0x4357f30540754671d6821b9053cf)] = true := by
  decide +kernel

private def c7_46 : run g7 7 65536 4096 cl7 14425 [
(14425,0x4347f1b540753171d680cb8f53bc),(14435,0x4347f06540751c71d67f8b8f53a8),(14445,0x4347ef053f750771c67e4b8f5395),(14455,0x4347edb53f74f271c67cfb8e5382),
(14465,0x4337ec653f74dd71c67bbb8d536f),(14475,0x4347eb053f74c871b67a7b8c535c),(14485,0x4337e9b53f74b371c6792b8c5348),(14495,0x4337e8653f749e71b677eb8b5335)] = true := by
  decide +kernel

private def c7_47 : run g7 7 65536 4096 cl7 14505 [
(14505,0x4347e7053f748971a676ab8a5322),(14515,0x4337e5b53f747471b6755b8a530f),(14525,0x4337e4653e746071a6741b8952fc),(14535,0x4337e3053d744b719672db8852e9),
(14545,0x4337e1b53d74367196719b8752d6),(14555,0x4327e0653d74217196704b8652c3),(14565,0x4327df153d740c71966f0b8652b0),(14575,0x4337ddb53d73f771866dcb86529c)] = true := by
  decide +kernel

private def c7_48 : run g7 7 65536 4096 cl7 14585 [
(14585,0x4327dc653d73e271866c8b855289),(14595,0x4327db153c73ce71866b3b845276),(14605,0x4317d9c53c73b9717669fb845263),(14615,0x4317d8753c73a4717668bb835250),
(14625,0x4327d7153c738f7166677b82523d),(14635,0x4317d5c53c737a7166663b81522a),(14645,0x4317d4753b7366715664fb815217),(14655,0x4317d3253b7351716663ab805204)] = true := by
  decide +kernel

private def c7_49 : run g7 7 65536 4096 cl7 14665 [
(14665,0x4307d1d53b733c7156626b7f51f1),(14675,0x4317d0753b73277156612b7f51de),(14685,0x4317cf253b731271465feb7e51cb),(14695,0x4307cdd53a72fe71465eab7d51b8),
(14705,0x4307cc853a72e971365d6b7d51a5),(14715,0x4307cb353a72d471465c1b7c5192),(14725,0x42f7c9e53a72bf71365adb7b517f),(14735,0x4307c8853972ab7136599b7b516c)] = true := by
  decide +kernel

private def c7_50 : run g7 7 65536 4096 cl7 14745 [
(14745,0x4307c7353972967126585b7a5159),(14755,0x42f7c5e53972817126571b785147),(14765,0x42f7c49538726d711655db785134),(14775,0x42f7c3453872587116549b775121),
(14785,0x42f7c1f53872437116535b76510e),(14795,0x42e7c0a538722e7106521b7650fb),(14805,0x42e7bf5538721a710650db7550e8),(14815,0x42f7bdf538720570f64f9b7550d5)] = true := by
  decide +kernel

private def c7_51 : run g7 7 65536 4096 cl7 14825 [
(14825,0x42e7bca53871f070f64e5b7450c2),(14835,0x42e7bb553771dc71064d0b7450af),(14845,0x42e7ba053771c770f64bcb72509d),(14855,0x42e7b8b53771b270f64a8b71508a),
(14865,0x42e7b76536719e70f6494b715077),(14875,0x42d7b61536718970e6480b705064),(14885,0x42d7b4c536717570e646cb705051),(14895,0x42d7b37536716070d6458b6f503e)] = true := by
  decide +kernel

private def c7_52 : run g7 7 65536 4096 cl7 14905 [
(14905,0x42d7b22536714b70d6444b6e502c),(14915,0x42d7b0d535713770d6430b6d5019),(14925,0x42c7af8535712270c641cb6d5006),(14935,0x42c7ae3534710e70c6408b6c4ff3),
(14945,0x42c7ace53570f970b63f5b6b4fe1),(14955,0x42c7ab953570e470b63e1b6a4fce),(14965,0x42c7aa453470d070a63cdb6a4fbb),(14975,0x42c7a8f53470bb70a63b9b694fa8)] = true := by
  decide +kernel

private def c7_53 : run g7 7 65536 4096 cl7 14985 [
(14985,0x42b7a7a53370a770a63a5b684f96),(14995,0x42b7a6553470927096391b684f83),(15005,0x42b7a50533707e709637db674f70),(15015,0x42b7a3b53370697096369b664f5e),
(15025,0x42b7a2653370547096355b654f4b),(15035,0x42b7a1153370407086341b654f38),(15045,0x42b79fc533702b708632db644f25),(15055,0x42b79e753270177086319b634f13)] = true := by
  decide +kernel

private def c7_54 : run g7 7 65536 4096 cl7 15065 [
(15065,0x42b79d253270027076306b634f00),(15075,0x42a79bd5326fee70662f2b624eed),(15085,0x42979a95326fd970662deb614edb),(15095,0x42979945316fc570662cab614ec8),
(15105,0x429797f5316fb070662b6b5f4eb6),(15115,0x429796a5316f9c70662a2b5f4ea3),(15125,0x42979555306f88705628fb5f4e90),(15135,0x42979405306f73704627bb5d4e7e)] = true := by
  decide +kernel

private def c7_55 : run g7 7 65536 4096 cl7 15145 [
(15145,0x429792b5306f5f7046267b5d4e6b),(15155,0x42979165306f4a7046253b5c4e59),(15165,0x428790252f6f36704623fb5b4e46),(15175,0x42878ed5306f21703622cb5b4e33),
(15185,0x42878d852f6f0d7036218b5a4e21),(15195,0x42878c352e6ef97026204b594e0e),(15205,0x42878ae52f6ee470261f0b584dfc),(15215,0x428789952e6ed070161ddb584de9)] = true := by
  decide +kernel

private def c7_56 : run g7 7 65536 4096 cl7 15225 [
(15225,0x427788552f6ebb70161c9b574dd7),(15235,0x427787052e6ea770161b5b564dc4),(15245,0x427785b52d6e9370161a1b554db2),(15255,0x427784652e6e7e700618eb554d9f),
(15265,0x427783152d6e6a700617ab544d8d),(15275,0x426781d52d6e567006166b534d7a),(15285,0x426780852d6e417006152b524d68),(15295,0x42677f352c6e2d6ff613fb524d55)] = true := by
  decide +kernel

private def c7_57 : run g7 7 65536 4096 cl7 15305 [
(15305,0x42677de52d6e186ff612bb514d43),(15315,0x42677c952c6e046fe6117b504d31),(15325,0x42577b552c6df06fd6104b504d1e),(15335,0x42677a052b6ddc6fd60f0b4e4d0c),
(15345,0x426778b52c6dc76fd60dcb4e4cf9),(15355,0x426777652b6db36fc60c9b4d4ce7),(15365,0x425776252b6d9f6fc60b5b4c4cd5),(15375,0x425774d52b6d8a6fb60a2b4c4cc2)] = true := by
  decide +kernel

private def c7_58 : run g7 7 65536 4096 cl7 15385 [
(15385,0x425773852b6d766fb608eb4b4cb0),(15395,0x424772452a6d626fb607ab4b4c9d),(15405,0x424770f52a6d4e6fa6067b494c8b),(15415,0x42476fa52a6d396fa6053b484c79),
(15425,0x42476e652a6d256fa6040b484c66),(15435,0x42476d15296d116fa602cb474c54),(15445,0x42476bc5296cfd6fa6018b464c42),(15455,0x42376a85296ce86f96005b464c2f)] = true := by
  decide +kernel

private def c7_59 : run g7 7 65536 4096 cl7 15465 [
(15465,0x42376935296cd46f95ff1b454c1d),(15475,0x423767e5286cc06f85fdeb444c0b),(15485,0x423766a5286cac6f85fcab444bf8),(15495,0x42376555276c986f75fb7b434be6),
(15505,0x42376405286c836f75fa3b424bd4),(15515,0x422762c5286c6f6f65f90b414bc2),(15525,0x42276175276c5b6f65f7cb414baf),(15535,0x42376025276c476f65f68b404b9d)] = true := by
  decide +kernel

private def c7_60 : run g7 7 65536 4096 cl7 15545 [
(15545,0x42275ee5266c336f65f55b3f4b8b),(15555,0x42275d95276c1e6f65f41b3e4b79),(15565,0x42175c55266c0a6f55f2eb3e4b66),(15575,0x42275b05266bf66f45f1bb3d4b54),
(15585,0x421759c5266be26f45f07b3c4b42),(15595,0x42175875256bce6f35ef4b3b4b30),(15605,0x42175725256bba6f45ee0b3a4b1e),(15615,0x421755e5256ba66f35ecdb394b0c)] = true := by
  decide +kernel

private def c7_61 : run g7 7 65536 4096 cl7 15625 [
(15625,0x42175495246b926f35eb9b394af9),(15635,0x42075355256b7d6f25ea6b384ae7),(15645,0x42075205256b696f25e92b374ad5),(15655,0x420750c5246b556f15e7fb364ac3),
(15665,0x42074f75246b416f15e6cb354ab1),(15675,0x41f74e35246b2d6f15e58b354a9f),(15685,0x42074ce5236b196f05e45b344a8d),(15695,0x41f74ba5236b056f05e31b344a7a)] = true := by
  decide +kernel

private def c7_62 : run g7 7 65536 4096 cl7 15705 [
(15705,0x41f74a55236af16f05e1eb334a68),(15715,0x41f74915226add6ef5e0bb324a56),(15725,0x41f747c5226ac96ef5df7b314a44),(15735,0x41e74685226ab56ee5de4b304a32),
(15745,0x41f74535226aa16ee5dd1b2f4a20),(15755,0x41e743f5216a8d6ee5dbdb2f4a0e),(15765,0x41e742a5216a796ed5daab2e49fc),(15775,0x41e74165216a656ed5d97b2d49ea)] = true := by
  decide +kernel

private def c7_63 : run g7 7 65536 4096 cl7 15785 [
(15785,0x41e74015216a516ed5d83b2c49d8),(15795,0x41e73ed5206a3d6ec5d70b2b49c6),(15805,0x41d73d95206a296eb5d5db2b49b4),(15815,0x41d73c45206a156ec5d49b2a49a2),
(15825,0x41d73b05206a016eb5d36b294990),(15835,0x41d739b52069ed6eb5d23b28497e),(15845,0x41d738751f69d96ea5d10b28496c),(15855,0x41d737251f69c56ea5cfcb27495a)] = true := by
  decide +kernel

private def c7_64 : run g7 7 65536 4096 cl7 15865 [
(15865,0x41c735e51f69b16ea5ce9b264948),(15875,0x41c734a51f699d6e95cd6b254936),(15885,0x41c733551f69896e85cc3b254924),(15895,0x41c732151f69756e95cafb244912),
(15905,0x41b730d51e69616e85c9cb234900),(15915,0x41c72f851d694e6e75c89b2348ee),(15925,0x41b72e451d693a6e75c76b2248dc),(15935,0x41b72d051d69266e75c62b2048cb)] = true := by
  decide +kernel

private def c7_65 : run g7 7 65536 4096 cl7 15945 [
(15945,0x41b72bb51d69126e75c4fb2048b9),(15955,0x41b72a751d68fe6e65c3cb1f48a7),(15965,0x41a729351d68ea6e65c29b1e4895),(15975,0x41b727e51d68d66e55c16b1e4883),
(15985,0x41a726a51c68c26e55c03b1d4871),(15995,0x41a725651b68af6e55befb1c485f),(16005,0x41a724151b689b6e45bdcb1b484e),(16015,0x41a722d51b68876e45bc9b1a483c)] = true := by
  decide +kernel

private def c7_66 : run g7 7 65536 4096 cl7 16025 [
(16025,0x419721951b68736e35bb6b19482a),(16035,0x419720551b685f6e35ba3b194818),(16045,0x41971f051b684b6e25b90b184806),(16055,0x41971dc51a68386e25b7db1747f5),
(16065,0x41871c851a68246e15b6ab1647e3),(16075,0x41971b351a68106e25b56b1647d1),(16085,0x419719f51a67fc6e15b43b1547bf),(16095,0x418718b51967e96e15b30b1347ae)] = true := by
  decide +kernel

private def c7_67 : run g7 7 65536 4096 cl7 16105 [
(16105,0x418717751967d56e15b1db13479c),(16115,0x417716351967c16e05b0ab12478a),(16125,0x418714e51967ad6e05af7b124778),(16135,0x418713a518679a6df5ae4b104767),
(16145,0x417712651867866df5ad1b104755),(16155,0x417711251867726de5abeb0f4743),(16165,0x41770fe518675e6de5aabb0e4732),(16175,0x41770e9517674b6de5a98b0d4720)] = true := by
  decide +kernel

private def c7_68 : run g7 7 65536 4096 cl7 16185 [
(16185,0x41770d551767376dd5a85b0d470e),(16195,0x41670c151767236dd5a72b0b46fd),(16205,0x41670ad51667106dc5a5fb0b46eb),(16215,0x416709951666fc6dc5a4cb0b46d9),
(16225,0x415708551666e86dc5a39b0946c8),(16235,0x416707051566d56db5a26b0946b6),(16245,0x416705c51566c16db5a13b0846a4),(16255,0x415704851566ad6db5a00b074693)] = true := by
  decide +kernel

private def c7_69 : run g7 7 65536 4096 cl7 16265 [
(16265,0x4157034514669a6da59edb064681),(16275,0x415702051566866da59dab054670),(16285,0x415700c51566726da59c7b05465e),(16295,0x4146ff8514665f6d959b4b03464d),
(16305,0x4146fe4514664b6d859a2b03463b),(16315,0x4146fd051466376d8598fb024629),(16325,0x4146fbc51366246d7597cb014618),(16335,0x4146fa751366106d75969b014606)] = true := by
  decide +kernel

private def c7_70 : run g7 7 65536 4096 cl7 16345 [
(16345,0x4146f9351265fd6d75956aff45f5),(16355,0x4146f7f51365e96d65943aff45e3),(16365,0x4146f6b51365d56d65930afe45d2),(16375,0x4136f5751265c26d6591dafd45c0),
(16385,0x4136f4351265ae6d6590aafc45af),(16395,0x4136f2f511659b6d458f8afc459d),(16405,0x4136f1b51265876d458e5afb458c),(16415,0x4126f0751165746d458d2afa457a)] = true := by
  decide +kernel

private def c7_71 : run g7 7 65536 4096 cl7 16425 [
(16425,0x4126ef351165606d458bfaf94569),(16435,0x4126edf510654d6d458acaf94557),(16445,0x4126ecb51065396d2589aaf74546),(16455,0x4126eb751065266d25887af64535),
(16465,0x4126ea351065126d25874af64523),(16475,0x4116e8f50f64ff6d25861af54512),(16485,0x4116e7b50f64eb6d2584eaf54500),(16495,0x4116e6750f64d86d0583caf344ef)] = true := by
  decide +kernel

private def c7_72 : run g7 7 65536 4096 cl7 16505 [
(16505,0x4116e5350f64c46d05829af244de),(16515,0x4116e3f50e64b16d05816af244cc),(16525,0x4116e2b50e649d6d05803af144bb),(16535,0x4106e1850e648a6cf57f1af044aa),
(16545,0x40f6e0450e64766cf57deaef4498),(16555,0x40f6df050d64636cf57cbaee4487),(16565,0x40f6ddc50e644f6cd57b9aed4476),(16575,0x40f6dc850d643c6cd57a6aed4464)] = true := by
  decide +kernel

private def c7_73 : run g7 7 65536 4096 cl7 16585 [
(16585,0x40f6db450c64296cd5793aec4453),(16595,0x40f6da050d64156cd5780aeb4442),(16605,0x40f6d8c50c64026cc576eaea4430),(16615,0x40f6d7850c63ee6cc575bae9441f),
(16625,0x40f6d6450c63db6cc5748ae8440e),(16635,0x40e6d5150b63c86cb5736ae743fd),(16645,0x40e6d3d50b63b46cb5723ae743eb),(16655,0x40e6d2950b63a16cb5710ae643da)] = true := by
  decide +kernel

private def c7_74 : run g7 7 65536 4096 cl7 16665 [
(16665,0x40e6d1550b638d6ca56feae543c9),(16675,0x40e6d0150a637a6ca56ebae443b8),(16685,0x40e6ced50a63676c956d9ae443a6),(16695,0x40d6cda50a63536c956c6ae34395),
(16705,0x40d6cc650a63406c956b3ae24384),(16715,0x40d6cb2509632d6c856a1ae14373),(16725,0x40d6c9e50963196c8568eae04362),(16735,0x40d6c8a50963066c7567cae04350)] = true := by
  decide +kernel

private def c7_75 : run g7 7 65536 4096 cl7 16745 [
(16745,0x40d6c7650862f36c75669adf433f),(16755,0x40c6c6350862e06c65657ade432e),(16765,0x40c6c4f50862cc6c65644add431d),(16775,0x40c6c3b50862b96c65631adc430c),
(16785,0x40c6c2750762a66c5561fadb42fb),(16795,0x40b6c1450862926c5560cada42ea),(16805,0x40b6c00507627f6c455faad942d9),(16815,0x40b6bec507626c6c455e7ad942c7)] = true := by
  decide +kernel

private def c7_76 : run g7 7 65536 4096 cl7 16825 [
(16825,0x40b6bd850662596c355d5ad842b6),(16835,0x40a6bc550762456c355c2ad742a5),(16845,0x40a6bb150662326c255b0ad64294),(16855,0x40a6b9d506621f6c2559dad54283),
(16865,0x4096b8a505620c6c2558bad44272),(16875,0x4096b7650561f96c25578ad34261),(16885,0x40a6b6250561e56c15566ad24250),(16895,0x40a6b4e50561d26c05554ad1423f)] = true := by
  decide +kernel

private def c7_77 : run g7 7 65536 4096 cl7 16905 [
(16905,0x4096b3b50461bf6c05541ad1422e),(16915,0x4096b2750461ac6bf552fad0421d),(16925,0x4096b1350361996bf551cacf420c),(16935,0x4086b0050461856bf550aace41fb),
(16945,0x4086aec50361726bf54f7acd41ea),(16955,0x4086ad9503615f6be54e5acc41d9),(16965,0x4086ac5503614c6bd54d3acc41c8),(16975,0x4086ab150261396bd54c0acb41b7)] = true := by
  decide +kernel

private def c7_78 : run g7 7 65536 4096 cl7 16985 [
(16985,0x4076a9e50261266bc54aeaca41a6),(16995,0x4076a8a50161136bd549bac94195),(17005,0x4076a7650161006bc5489ac84184),(17015,0x4076a6350260ec6bb5477ac84173),
(17025,0x4076a4f50160d96bb5464ac74162),(17035,0x4066a3c50160c66bb5452ac54152),(17045,0x4066a2850160b36ba5440ac44141),(17055,0x4076a1450060a06ba542dac44130)] = true := by
  decide +kernel

private def c7_79 : run g7 7 65536 4096 cl7 17065 [
(17065,0x4066a01500608d6b9541bac3411f),(17075,0x40669ed500607a6b95409ac2410e),(17085,0x40569da4ff60676b853f7ac140fd),(17095,0x40569c64ff60546b853e4ac140ec),
(17105,0x40569b34ff60416b753d2abf40dc),(17115,0x405699f4fe602e6b753c0abe40cb),(17125,0x404698c4fe601b6b753adabe40ba),(17135,0x40569784fe60086b6539babd40a9)] = true := by
  decide +kernel

private def c7_80 : run g7 7 65536 4096 cl7 17145 [
(17145,0x40469654fd5ff56b65389abc4098),(17155,0x40469514fd5fe26b55377abb4088),(17165,0x403693e4fd5fcf6b55364aba4077),(17175,0x404692a4fd5fbc6b55352ab94066),
(17185,0x40369174fc5fa96b45340ab94055),(17195,0x40369034fc5f966b3532eab74045),(17205,0x40368f04fc5f836b3531cab64034),(17215,0x40368dc4fc5f706b35309ab64023)] = true := by
  decide +kernel

private def c7_81 : run g7 7 65536 4096 cl7 17225 [
(17225,0x40268c94fb5f5d6b352f7ab54012),(17235,0x40368b54fb5f4a6b252e5ab44002),(17245,0x40268a24fb5f376b152d3ab33ff1),(17255,0x403688e4fb5f246b152c1ab23fe0),
(17265,0x402687b4fb5f116b052afab13fd0),(17275,0x40168684fa5efe6b1529cab03fbf),(17285,0x40268544fa5eeb6b0528aab03fae),(17295,0x40168414fa5ed86b05278aae3f9e)] = true := by
  decide +kernel

private def c7_82 : run g7 7 65536 4096 cl7 17305 [
(17305,0x401682d4f95ec66af5266aae3f8d),(17315,0x401681a4f95eb36ae5254aad3f7c),(17325,0x40068074f95ea06ae5242aac3f6c),(17335,0x40167f34f85e8d6ad5230aab3f5b),
(17345,0x40067e04f85e7a6ad521eaab3f4a),(17355,0x40167cc4f85e676ac520caa93f3a),(17365,0x40067b94f85e546ad51f9aa93f29),(17375,0x3ff67a64f75e426ac51e7aa73f19)] = true := by
  decide +kernel

private def c7_83 : run g7 7 65536 4096 cl7 17385 [
(17385,0x40067924f75e2f6ac51d5aa73f08),(17395,0x3ff677f4f75e1c6ab51c3aa53ef8),(17405,0x3ff676c4f75e096ab51b1aa53ee7),(17415,0x3ff67584f75df66aa519faa43ed6),
(17425,0x3ff67454f65de36aa518daa33ec6),(17435,0x3fe67324f55dd16a9517baa23eb5),(17445,0x3ff671e4f55dbe6a95169aa13ea5),(17455,0x3fe670b4f55dab6a95157aa13e94)] = true := by
  decide +kernel

private def c7_84 : run g7 7 65536 4096 cl7 17465 [
(17465,0x3fe66f84f55d986a85145a9f3e84),(17475,0x3fd66e54f45d866a85133a9f3e73),(17485,0x3fe66d14f45d736a75121a9d3e63),(17495,0x3fd66be4f45d606a7510fa9d3e52),
(17505,0x3fd66ab4f45d4d6a750fda9c3e42),(17515,0x3fc66984f35d3b6a650eba9b3e31),(17525,0x3fd66844f35d286a650d9a9a3e21),(17535,0x3fc66714f35d156a550c7a993e11)] = true := by
  decide +kernel

private def c7_85 : run g7 7 65536 4096 cl7 17545 [
(17545,0x3fc665e4f35d026a550b5a983e00),(17555,0x3fc664b4f25cf06a450a4a973df0),(17565,0x3fc66374f25cdd6a35092a973ddf),(17575,0x3fc66244f25cca6a35080a953dcf),
(17585,0x3fb66114f15cb86a3506ea943dbf),(17595,0x3fb65fe4f15ca56a2505ca943dae),(17605,0x3fb65eb4f15c926a2504aa923d9e),(17615,0x3fb65d74f05c806a25038a923d8d)] = true := by
  decide +kernel

private def c7_86 : run g7 7 65536 4096 cl7 17625 [
(17625,0x3fb65c44f05c6d6a15026a913d7d),(17635,0x3fa65b14f05c5a6a15014a903d6d),(17645,0x3fa659e4ef5c486a05003a8f3d5c),(17655,0x3fa658b4f05c3569f4ff1a8e3d4c),
(17665,0x3f965784f05c2269f4fdfa8d3d3c),(17675,0x3fa65644ef5c1069f4fcda8c3d2c),(17685,0x3fa65514ef5bfd69f4fbba8c3d1b),(17695,0x3f9653e4ee5beb69e4fa9a8a3d0b)] = true := by
  decide +kernel

private def c7_87 : run g7 7 65536 4096 cl7 17705 [
(17705,0x3f9652b4ee5bd869d4f98a893cfb),(17715,0x3f965184ee5bc569d4f86a893cea),(17725,0x3f865054ed5bb369d4f74a883cda),(17735,0x3f864f24ed5ba069c4f62a873cca),
(17745,0x3f864df4ed5b8e69b4f51a853cba),(17755,0x3f864cb4ed5b7b69b4f3fa853ca9),(17765,0x3f864b84ec5b6969b4f2da843c99),(17775,0x3f864a54ec5b5669b4f1ba833c89)] = true := by
  decide +kernel

private def c7_88 : run g7 7 65536 4096 cl7 17785 [
(17785,0x3f864924ec5b436994f0aa823c79),(17795,0x3f7647f4eb5b316994ef8a813c69),(17805,0x3f7646c4ec5b1e6994ee6a813c58),(17815,0x3f764594eb5b0c6994ed4a803c48),
(17825,0x3f764464eb5af96984ec3a7f3c38),(17835,0x3f664334ea5ae76984eb1a7d3c28),(17845,0x3f664204ea5ad46974e9fa7c3c18),(17855,0x3f6640d4ea5ac26964e8ea7b3c08)] = true := by
  decide +kernel

private def c7_89 : run g7 7 65536 4096 cl7 17865 [
(17865,0x3f663fa4ea5aaf6964e7ca7a3bf8),(17875,0x3f563e74e95a9d6964e6aa7a3be7),(17885,0x3f563d44e85a8b6954e59a793bd7),(17895,0x3f563c14e95a786954e47a783bc7),
(17905,0x3f563ae4e85a666954e35a773bb7),(17915,0x3f5639b4e85a536944e24a763ba7),(17925,0x3f463884e75a416944e12a753b97),(17935,0x3f463754e85a2e6934e01a743b87)] = true := by
  decide +kernel

private def c7_90 : run g7 7 65536 4096 cl7 17945 [
(17945,0x3f463624e75a1c6934defa733b77),(17955,0x3f4634f4e75a096924ddda723b67),(17965,0x3f4633c4e759f76914dcca713b57),(17975,0x3f463294e659e56914dbaa703b47),
(17985,0x3f463164e659d26904da9a6f3b37),(17995,0x3f263044e659c06904d97a6e3b27),(18005,0x3f262f14e559ae6904d85a6d3b17),(18015,0x3f262de4e5599b68f4d74a6c3b07)] = true := by
  decide +kernel

private def c7_91 : run g7 7 65536 4096 cl7 18025 [
(18025,0x3f262cb4e5598968f4d62a6c3af7),(18035,0x3f262b84e5597668e4d51a6b3ae7),(18045,0x3f262a54e4596468e4d3fa6a3ad7),(18055,0x3f262924e4595268d4d2ea693ac7),
(18065,0x3f2627f4e4593f68d4d1ca683ab7),(18075,0x3f2626c4e4592d68c4d0ba673aa7),(18085,0x3f1625a4e3591b68c4cf9a663a97),(18095,0x3f162474e2590968c4ce8a653a87)] = true := by
  decide +kernel

private def c7_92 : run g7 7 65536 4096 cl7 18105 [
(18105,0x3f062344e358f668c4cd6a643a77),(18115,0x3f062214e258e468b4cc5a633a68),(18125,0x3f0620e4e258d268b4cb3a623a58),(18135,0x3f061fb4e258bf68a4ca2a613a48),
(18145,0x3ef61e94e158ad6894c91a603a38),(18155,0x3ef61d64e1589b6894c7fa5f3a28),(18165,0x3ef61c34e058896884c6ea5f3a18),(18175,0x3ef61b04e158766884c5ca5e3a08)] = true := by
  decide +kernel

private def c7_93 : run g7 7 65536 4096 cl7 18185 [
(18185,0x3ef619d4e058646874c4ba5c39f9),(18195,0x3ee618b4e058526884c39a5b39e9),(18205,0x3ee61784df58406874c28a5a39d9),(18215,0x3ee61654e0582d6864c17a5a39c9),
(18225,0x3ee61524df581b6864c05a5939b9),(18235,0x3ed61404df58096854bf4a5739aa),(18245,0x3ed612d4de57f76844be3a57399a),(18255,0x3ed611a4de57e56854bd1a56398a)] = true := by
  decide +kernel

private def c7_94 : run g7 7 65536 4096 cl7 18265 [
(18265,0x3ee61074dd57d36844bc0a55397a),(18275,0x3ed60f54de57c06834bafa53396b),(18285,0x3ed60e24dd57ae6834b9da53395b),(18295,0x3ed60cf4dd579c6824b8ca52394b),
(18305,0x3ec60bd4dc578a6824b7ba51393b),(18315,0x3ec60aa4dc57786824b69a50392c),(18325,0x3ec60974dc57666814b58a4f391c),(18335,0x3eb60854db57546804b47a4e390c)] = true := by
  decide +kernel

private def c7_95 : run g7 7 65536 4096 cl7 18345 [
(18345,0x3eb60724dc57416814b35a4d38fd),(18355,0x3eb605f4db572f6804b24a4c38ed),(18365,0x3eb604d4db571d67f4b13a4c38dd),(18375,0x3eb603a4db570b67e4b02a4a38ce),
(18385,0x3eb60274da56f967f4af0a4938be),(18395,0x3ea60154da56e767e4adfa4838af),(18405,0x3ea60024d956d567d4acea47389f),(18415,0x3ea5fef4d956c367c4abda47388f)] = true := by
  decide +kernel

private def c7_96 : run g7 7 65536 4096 cl7 18425 [
(18425,0x3e95fdd4d956b167d4aaba453880),(18435,0x3ea5fca4d8569f67c4a9aa443870),(18445,0x3e95fb84d8568d67b4a89a433861),(18455,0x3e95fa54d8567b67b4a78a423851),
(18465,0x3e95f924d7566967a4a67a423841),(18475,0x3e85f804d7565767a4a56a403832),(18485,0x3e95f6d4d7564567a4a44a403822),(18495,0x3e85f5b4d656336794a33a3e3813)] = true := by
  decide +kernel

private def c7_97 : run g7 7 65536 4096 cl7 18505 [
(18505,0x3e85f484d656216794a22a3e3803),(18515,0x3e75f364d6560f6784a11a3c37f4),(18525,0x3e75f234d555fd6774a00a3c37e4),(18535,0x3e75f114d555eb67749efa3a37d5),
(18545,0x3e75efe4d555d967649dea3a37c5),(18555,0x3e75eeb4d555c767749cca3837b6),(18565,0x3e75ed94d455b567649bba3837a6),(18575,0x3e75ec64d455a367549aaa363797)] = true := by
  decide +kernel

private def c7_98 : run g7 7 65536 4096 cl7 18585 [
(18585,0x3e65eb44d455916754999a353788),(18595,0x3e65ea14d4557f6744988a353778),(18605,0x3e65e8f4d3556d6744977a333769),(18615,0x3e55e7d4d3555b6734966a333759),
(18625,0x3e55e6a4d355496734955a31374a),(18635,0x3e55e584d355376724944a31373a),(18645,0x3e55e454d355256724933a30372b),(18655,0x3e45e334d155146714922a2e371c)] = true := by
  decide +kernel

private def c7_99 : run g7 7 65536 4096 cl7 18665 [
(18665,0x3e55e204d155026714911a2e370c),(18675,0x3e45e0e4d154f06704900a2d36fd),(18685,0x3e45dfb4d154de67048efa2b36ee),(18695,0x3e45de94d154cc66f48dea2b36de),
(18705,0x3e35dd74d154ba66f48cda2a36cf),(18715,0x3e35dc44d054a866e48bca2836c0),(18725,0x3e35db24cf549766e48aba2836b0),(18735,0x3e35d9f4cf548566d489aa2736a1)] = true := by
  decide +kernel

private def c7_100 : run g7 7 65536 4096 cl7 18745 [
(18745,0x3e35d8d4cf547366d4889a253692),(18755,0x3e25d7b4cf546166d4878a243683),(18765,0x3e25d684cf544f66c4867a243673),(18775,0x3e25d564ce543e66c4856a233664),
(18785,0x3e15d444ce542c66b4845a213655),(18795,0x3e25d314ce541a66b4834a203646),(18805,0x3e15d1f4ce540866a4824a203636),(18815,0x3e05d0d4cc53f76694813a1f3627)] = true := by
  decide +kernel

private def c7_101 : run g7 7 65536 4096 cl7 18825 [
(18825,0x3e15cfa4cc53e56694802a1d3618),(18835,0x3e05ce84cc53d366947f1a1c3609),(18845,0x3e05cd64cc53c166847e0a1c35f9),(18855,0x3e05cc34cb53b066847cfa1b35ea),
(18865,0x3e05cb14cb539e66747bea1a35db),(18875,0x3df5c9f4cb538c66747ada1835cc),(18885,0x3e05c8c4cb537a666479da1735bd),(18895,0x3df5c7a4ca5369666478ca1635ae)] = true := by
  decide +kernel

private def c7_102 : run g7 7 65536 4096 cl7 18905 [
(18905,0x3df5c684ca5357665477ba15359f),(18915,0x3de5c564ca5345665476aa15358f),(18925,0x3df5c434c953346654759a143580),(18935,0x3de5c314c953226634749a133571),
(18945,0x3de5c1f4c953106634738a113562),(18955,0x3dd5c0d4c852ff6634727a103553),(18965,0x3de5bfa4c852ed6634716a0f3544),(18975,0x3de5be84c852db6614706a0e3535)] = true := by
  decide +kernel

private def c7_103 : run g7 7 65536 4096 cl7 18985 [
(18985,0x3dd5bd64c752ca66146f5a0d3526),(18995,0x3dd5bc44c752b866146e4a0c3517),(19005,0x3dc5bb24c752a766146d3a0b3508),(19015,0x3dd5b9f4c7529565f46c3a0a34f9),
(19025,0x3dc5b8d4c7528365f46b2a0934ea),(19035,0x3dc5b7b4c6527265f46a1a0834db),(19045,0x3dc5b694c6526065e4691a0734cc),(19055,0x3db5b574c5524f65e4680a0634bd)] = true := by
  decide +kernel

private def c7_104 : run g7 7 65536 4096 cl7 19065 [
(19065,0x3db5b454c5523d65d466fa0534ae),(19075,0x3db5b324c5522b65d465ea04349f),(19085,0x3db5b204c4521a65c464ea033490),(19095,0x3db5b0e4c4520865c463da023481),
(19105,0x3da5afc4c451f765c462ca013472),(19115,0x3da5aea4c451e565b461ca003463),(19125,0x3da5ad84c351d465b460b9ff3454),(19135,0x3d95ac64c351c265945fb9fe3445)] = true := by
  decide +kernel

private def c7_105 : run g7 7 65536 4096 cl7 19145 [
(19145,0x3d95ab44c251b165945ea9fd3436),(19155,0x3d95aa24c2519f65945d99fc3427),(19165,0x3d95a8f4c2518e65845c99fa3419),(19175,0x3d95a7d4c2517c65845b89f9340a),
(19185,0x3d95a6b4c1516b65745a89f933fb),(19195,0x3d95a594c1515965745979f833ec),(19205,0x3d85a474c1514865745869f733dd),(19215,0x3d85a354c1513665645769f633ce)] = true := by
  decide +kernel

private def c7_106 : run g7 7 65536 4096 cl7 19225 [
(19225,0x3d85a234c0512565645659f533bf),(19235,0x3d75a114bf511465545559f333b1),(19245,0x3d759ff4bf510265545449f233a2),(19255,0x3d759ed4bf50f165445349f13393),
(19265,0x3d759db4bf50df65445239f13384),(19275,0x3d659c94be50ce65345139f03375),(19285,0x3d659b74be50bd65345029ee3367),(19295,0x3d659a54be50ab65244f29ed3358),
(19305,0x3d659934bd509a65244e19ec3349)] = true := by
  decide +kernel

private def c7_107 : run g7 7 65536 4096 cl7 19315 [
(19315,0x3d659814bd508865144d19ec333a),(19325,0x3d5596f4bd507765144c09ea332c),(19335,0x3d5595d4bc506665044b09e9331d),(19345,0x3d5594b4bc5054650449f9e8330e),
(19355,0x3d559394bc504364f448f9e73300),(19365,0x3d559274bb503264e447f9e632f1),(19375,0x3d559154bb502064e446e9e532e2),(19385,0x3d359044bb500f64d445e9e332d4),
(19395,0x3d358f24ba4ffe64d444d9e332c5)] = true := by
  decide +kernel

private def c7_108 : run g7 7 65536 4096 cl7 19405 [
(19405,0x3d358e04ba4fec64c443d9e232b6),(19415,0x3d358ce4ba4fdb64b442d9e032a8),(19425,0x3d358bc4b94fca64b441c9e03299),(19435,0x3d358aa4ba4fb864a440c9df328a),
(19445,0x3d358984b94fa764a43fc9dd327c),(19455,0x3d258864b84f9664a43eb9dd326d),(19465,0x3d258744b84f8564943db9db325f),(19475,0x3d158634b84f7364943ca9da3250),
(19485,0x3d158514b84f6264843ba9d93242)] = true := by
  decide +kernel

private def c7_109 : run g7 7 65536 4096 cl7 19495 [
(19495,0x3d1583f4b74f5164743aa9d83233),(19505,0x3d1582d4b74f40647439a9d83224),(19515,0x3d1581b4b64f2f64743899d63216),(19525,0x3d158094b64f1d64643799d53207),
(19535,0x3d057f84b64f0c64543699d431f9),(19545,0x3d057e64b54efb64543589d331ea),(19555,0x3d057d44b54eea64543489d231dc),(19565,0x3d057c24b44ed964443389d131cd),
(19575,0x3d057b04b54ec764343289d031bf)] = true := by
  decide +kernel

private def c7_110 : run g7 7 65536 4096 cl7 19585 [
(19585,0x3cf579f4b44eb664343179cf31b0),(19595,0x3cf578d4b44ea564243079cd31a2),(19605,0x3cf577b4b34e9464242f79cd3193),(19615,0x3cf57694b34e8364142e79cb3185),
(19625,0x3ce57584b34e7264142d69ca3177),(19635,0x3ce57464b34e6064142c69c93168),(19645,0x3ce57344b34e4f64042b69c8315a),(19655,0x3ce57224b24e3e63f42a69c7314b),
(19665,0x3cd57114b24e2d63e42969c6313d)] = true := by
  decide +kernel

private def c7_111 : run g7 7 65536 4096 cl7 19675 [
(19675,0x3cd56ff4b14e1c63e42869c5312f),(19685,0x3cd56ed4b14e0b63e42759c43120),(19695,0x3cc56dc4b04dfa63d42659c33112),(19705,0x3cc56ca4b04de963d42559c13104),
(19715,0x3cc56b84b04dd863c42459c130f5),(19725,0x3cb56a74af4dc763b42359bf30e7),(19735,0x3cb56954af4db663b42259be30d9),(19745,0x3cc56834af4da563a42159be30ca),
(19755,0x3cb56724ae4d9463a42059bc30bc)] = true := by
  decide +kernel

private def c7_112 : run g7 7 65536 4096 cl7 19765 [
(19765,0x3cb56604ae4d8363a41f49bb30ae),(19775,0x3cb564e4ad4d7263941e49bb309f),(19785,0x3ca563d4ad4d6163941d49b93091),(19795,0x3ca562b4ad4d5063841c49b83083),
(19805,0x3c9561a4ac4d3f63841b49b63075),(19815,0x3ca56084ac4d2e63741a49b63066),(19825,0x3ca55f64ac4d1d63641949b53058),(19835,0x3c955e54ab4d0c63641849b4304a),
(19845,0x3c955d34ab4cfb63541749b2303c)] = true := by
  decide +kernel

private def c7_113 : run g7 7 65536 4096 cl7 19855 [
(19855,0x3c855c24ab4cea63541649b2302d),(19865,0x3c855b04ab4cd963441549b1301f),(19875,0x3c9559e4aa4cc863441449af3011),(19885,0x3c8558d4aa4cb763341349ae3003),
(19895,0x3c8557b4aa4ca663341249ad2ff5),(19905,0x3c7556a4aa4c9563241149ac2fe7),(19915,0x3c755584a94c8463241049ab2fd8),(19925,0x3c755474a94c7363140f49aa2fca),
(19935,0x3c755354a94c6263140e49a92fbc)] = true := by
  decide +kernel

private def c7_114 : run g7 7 65536 4096 cl7 19945 [
(19945,0x3c655244a94c5163040d49a82fae),(19955,0x3c655124a74c4163040c49a62fa0),(19965,0x3c655014a74c3062f40b49a52f92),(19975,0x3c654ef4a74c1f62e40a59a42f84),
(19985,0x3c554de4a74c0e62e40959a32f76),(19995,0x3c654cc4a74bfd62d40859a22f68),(20005,0x3c554bb4a64bec62d40759a12f5a),(20015,0x3c554a94a54bdc62c406599f2f4c),
(20025,0x3c454984a54bcb62c405599f2f3d)] = true := by
  decide +kernel

private def c7_115 : run g7 7 65536 4096 cl7 20035 [
(20035,0x3c454874a54bba62b404599e2f2f),(20045,0x3c454754a54ba962b403599d2f21),(20055,0x3c354644a54b9862a402699c2f13),(20065,0x3c454524a44b88629401699b2f05),
(20075,0x3c354414a34b77629400699a2ef7),(20085,0x3c3542f4a34b666293ff69992ee9),(20095,0x3c3541e4a34b556283fe69972edc),(20105,0x3c2540d4a34b446273fd79962ece),
(20115,0x3c253fb4a24b346273fc79942ec0)] = true := by
  decide +kernel

private def c7_116 : run g7 7 65536 4096 cl7 20125 [
(20125,0x3c253ea4a24b236263fb79932eb2),(20135,0x3c153d94a24b126263fa79922ea4),(20145,0x3c253c74a24b016263f979912e96),(20155,0x3c153b64a14af16243f889902e88),
(20165,0x3c153a44a14ae06243f7898f2e7a),(20175,0x3c153934a14acf6243f6898e2e6c),(20185,0x3c053824a04abf6243f5898d2e5e),(20195,0x3c153704a04aae6223f4998c2e50),
(20205,0x3c0535f4a04a9d6223f3998a2e43)] = true := by
  decide +kernel

private def c7_117 : run g7 7 65536 4096 cl7 20215 [
(20215,0x3c0534e49f4a8d6223f299892e35),(20225,0x3bf533d49f4a7c6213f1a9882e27),(20235,0x3bf532b49f4a6b6203f0a9882e19),(20245,0x3bf531a49e4a5b6203efa9872e0b),
(20255,0x3be530949e4a4a61f3eeb9862dfd),(20265,0x3bf52f749e4a3961f3edb9842df0),(20275,0x3be52e649d4a2961f3ecb9832de2),(20285,0x3be52d549d4a1861d3ebc9822dd4),
(20295,0x3bd52c449c4a0861d3eac9812dc6)] = true := by
  decide +kernel

private def c7_118 : run g7 7 65536 4096 cl7 20305 [
(20305,0x3be52b249c49f761d3e9c97f2db9),(20315,0x3bd52a149c49e661c3e8d97e2dab),(20325,0x3bd529049b49d661c3e7d97d2d9d),(20335,0x3bc527f49b49c561b3e6e97d2d8f),
(20345,0x3bc526e49a49b561a3e5e97b2d82),(20355,0x3bd525c49a49a461a3e4e97a2d74),(20365,0x3bc524b49949946193e3f9792d66),(20375,0x3bc523a49949836193e2f9782d58),
(20385,0x3bb522949949726183e209762d4b)] = true := by
  decide +kernel

private def c7_119 : run g7 7 65536 4096 cl7 20395 [
(20395,0x3bb521849949626183e109762d3d),(20405,0x3bb520649949516173e019752d2f),(20415,0x3bb51f549849416173df19732d22),(20425,0x3bb51e449849306163de29722d14),
(20435,0x3ba51d349749206153dd29712d07),(20445,0x3ba51c2497490f6143dc39702cf9),(20455,0x3b951b149648ff6143db396f2ceb),(20465,0x3b951a049748ee6133da496d2cde),
(20475,0x3ba518e49648de6133d9496d2cd0)] = true := by
  decide +kernel

private def c7_120 : run g7 7 65536 4096 cl7 20485 [
(20485,0x3b9517d49548ce6123d8596b2cc3),(20495,0x3b9516c49548bd6123d7596a2cb5),(20505,0x3b9515b49448ad6113d669692ca7),(20515,0x3b8514a495489c6113d569682c9a),
(20525,0x3b85139494488c6103d479672c8c),(20535,0x3b85128494487b6103d379652c7f),(20545,0x3b75117493486b60f3d289652c71),(20555,0x3b75106493485b60e3d199632c64),
(20565,0x3b750f5493484a60e3d099622c56)] = true := by
  decide +kernel

private def c7_121 : run g7 7 65536 4096 cl7 20575 [
(20575,0x3b650e4492483a60d3cfa9612c49),(20585,0x3b650d3492482960e3cea9602c3b),(20595,0x3b650c2492481960d3cdb95f2c2e),(20605,0x3b650b1491480960c3ccc95e2c20),
(20615,0x3b550a049147f860c3cbc95c2c13),(20625,0x3b5508f49047e860b3cad95b2c06),(20635,0x3b5507e49047d860a3c9e95a2bf8),(20645,0x3b5506d49047c760a3c8e9592beb),
(20655,0x3b4505c48f47b76093c7f9582bdd)] = true := by
  decide +kernel

private def c7_122 : run g7 7 65536 4096 cl7 20665 [
(20665,0x3b4504b48f47a76083c709572bd0),(20675,0x3b4503a48f47966083c609552bc3),(20685,0x3b4502948e47866083c519542bb5),(20695,0x3b3501848e47766073c429532ba8),
(20705,0x3b3500748d47666073c329522b9a),(20715,0x3b34ff648e47556063c239512b8d),(20725,0x3b34fe548d47456053c1494f2b80),(20735,0x3b34fd448c47356043c0594f2b72),
(20745,0x3b24fc348d47246053bf594d2b65)] = true := by
  decide +kernel

private def c7_123 : run g7 7 65536 4096 cl7 20755 [
(20755,0x3b24fb248c47146043be694c2b58),(20765,0x3b24fa148b47046033bd794c2b4a),(20775,0x3b14f9148b46f46023bc894a2b3d),(20785,0x3b14f8048a46e46013bb99492b30),
(20795,0x3b14f6f48b46d36023ba99472b23),(20805,0x3b14f5e48a46c36013b9a9472b15),(20815,0x3b04f4d48a46b36003b8b9452b08),(20825,0x3b04f3c48946a35ff3b7c9442afb),
(20835,0x3b04f2b48946935ff3b6d9432aee)] = true := by
  decide +kernel

private def c7_124 : run g7 7 65536 4096 cl7 20845 [
(20845,0x3af4f1b48946825ff3b5d9422ae0),(20855,0x3af4f0a48846725fe3b4e9412ad3),(20865,0x3af4ef948846625fe3b3f93f2ac6),(20875,0x3af4ee848746525fd3b3093e2ab9),
(20885,0x3af4ed748746425fc3b2193d2aac),(20895,0x3ae4ec748646325fc3b1293b2a9f),(20905,0x3ae4eb648646225fb3b0393b2a91),(20915,0x3ae4ea548646125fa3af493a2a84),
(20925,0x3ae4e9448646015fa3ae59382a77)] = true := by
  decide +kernel

private def c7_125 : run g7 7 65536 4096 cl7 20935 [
(20935,0x3ae4e8348645f15fa3ad59372a6a),(20945,0x3ad4e7348545e15f93ac69362a5d),(20955,0x3ad4e6248545d15f93ab79352a50),(20965,0x3ad4e5148445c15f83aa89332a43),
(20975,0x3ad4e4048445b15f73a999322a36),(20985,0x3ac4e3048345a15f73a8a9312a29),(20995,0x3ac4e1f48345915f63a7b9312a1b),(21005,0x3ac4e0e48345815f63a6c92f2a0e),
(21015,0x3ab4dfe48245715f53a5d92e2a01)] = true := by
  decide +kernel

private def c7_126 : run g7 7 65536 4096 cl7 21025 [
(21025,0x3ab4ded48245615f43a4e92d29f4),(21035,0x3ab4ddc48145515f43a3f92c29e7),(21045,0x3ab4dcb48145415f33a3092a29da),(21055,0x3aa4dbb48145315f33a2192929cd),
(21065,0x3aa4daa48045215f23a1292829c0),(21075,0x3aa4d9948045115f23a0392729b3),(21085,0x3a94d8948045015f139f492629a6),(21095,0x3a94d7847f44f15f139e59252999),
(21105,0x3a84d6847f44e15ef39d7923298c)] = true := by
  decide +kernel

private def c7_127 : run g7 7 65536 4096 cl7 21115 [
(21115,0x3a84d5747f44d15ef39c8922297f),(21125,0x3a84d4647e44c15ee39b99202973),(21135,0x3a84d3647e44b15ee39aa91f2966),(21145,0x3a84d2547e44a15ed399b91e2959),
(21155,0x3a84d1447d44915ed398c91d294c),(21165,0x3a74d0447d44815ec397d91c293f),(21175,0x3a74cf347d44715ec396e91b2932),(21185,0x3a64ce347c44625eb395f91a2925),
(21195,0x3a64cd247b44525ea39519192918)] = true := by
  decide +kernel

private def c7_128 : run g7 7 65536 4096 cl7 21205 [
(21205,0x3a64cc247b44425ea3942918290b),(21215,0x3a64cb147b44325e9393391628ff),(21225,0x3a64ca047b44225e9392491528f2),(21235,0x3a54c9047a44125e8391591328e5),
(21245,0x3a54c7f47a44025e8390691228d8),(21255,0x3a54c6f47943f35e738f891128cb),(21265,0x3a54c5e47943e35e638e990f28bf),(21275,0x3a44c4e47943d35e638da90f28b2),
(21285,0x3a44c3d47843c35e538cb90e28a5)] = true := by
  decide +kernel

private def c7_129 : run g7 7 65536 4096 cl7 21295 [
(21295,0x3a44c2d47843b35e438bd90d2898),(21305,0x3a44c1c47843a35e438ae90c288b),(21315,0x3a34c0c47743945e3389f90a287f),(21325,0x3a34bfb47743845e338909092872),
(21335,0x3a34beb47743745e238829082865),(21345,0x3a24bdb47643645e238739062859),(21355,0x3a24bca47543555e13864905284c),(21365,0x3a14bba47543455e13855904283f),
(21375,0x3a24ba947543355e038479032832)] = true := by
  decide +kernel

private def c7_130 : run g7 7 65536 4096 cl7 21385 [
(21385,0x3a14b9947543255df38389012826),(21395,0x3a14b8847443165df38299002819),(21405,0x3a14b7847443065de381b900280c),(21415,0x3a04b6847442f65de380c8fe2800),
(21425,0x3a04b5747342e75dd37fd8fd27f3),(21435,0x3a04b4747342d75dc37ef8fb27e7),(21445,0x3a04b3647242c75dc37e08fa27da),(21455,0x39f4b2647242b75db37d28f927cd),
(21465,0x39f4b1647142a85db37c38f827c1)] = true := by
  decide +kernel

private def c7_131 : run g7 7 65536 4096 cl7 21475 [
(21475,0x39f4b0547142985da37b48f727b4),(21485,0x39e4af547042895d937a68f527a8),(21495,0x39e4ae547042795d937978f4279b),(21505,0x39e4ad447042695d837898f2278f),
(21515,0x39e4ac446f425a5d8377a8f22782),(21525,0x39d4ab446f424a5d6376c8f12775),(21535,0x39d4aa346f423a5d6375d8ef2769),(21545,0x39d4a9346e422b5d6374e8ef275c),
(21555,0x39c4a8346e421b5d537408ed2750)] = true := by
  decide +kernel

private def c7_132 : run g7 7 65536 4096 cl7 21565 [
(21565,0x39d4a7246d420c5d537318ec2743),(21575,0x39c4a6246d41fc5d437238ea2737),(21585,0x39c4a5246d41ec5d437148ea272a),(21595,0x39b4a4246d41dd5d337068e8271e),
(21605,0x39c4a3146d41cd5d336f78e62712),(21615,0x39b4a2146c41be5d236e98e62705),(21625,0x39b4a1146c41ae5d136da8e426f9),(21635,0x39a4a0146b419f5d036cc8e326ec),
(21645,0x39a49f046b418f5cf36be8e226e0)] = true := by
  decide +kernel

private def c7_133 : run g7 7 65536 4096 cl7 21655 [
(21655,0x39a49e046a41805cf36af8e026d4),(21665,0x39a49d046a41705ce36a18df26c7),(21675,0x39949c046941615ce36928de26bb),(21685,0x39949b046941515cd36848dd26ae),
(21695,0x399499f46941425cd36758dc26a2),(21705,0x399498f46941325cc36678da2696),(21715,0x398497f46841235cb36598da2689),(21725,0x398496f46841135cb364a8d8267d),
(21735,0x397495f46741045ca363c8d62671)] = true := by
  decide +kernel

private def c7_134 : run g7 7 65536 4096 cl7 21745 [
(21745,0x397494f46740f45c9362e8d62664),(21755,0x397493e46740e55c9361f8d42658),(21765,0x397492e46640d65c836118d3264c),(21775,0x397491e46640c65c736038d12640),
(21785,0x396490e46540b75c835f48d12633),(21795,0x39648fe46540a75c735e68cf2627),(21805,0x39548ee46540985c635d88ce261b),(21815,0x39548de46440895c635c98cc260f),
(21825,0x39548ce46440795c535bb8cc2602)] = true := by
  decide +kernel

private def c7_135 : run g7 7 65536 4096 cl7 21835 [
(21835,0x39448be463406a5c435ad8ca25f6),(21845,0x39448ae463405b5c4359e8c925ea),(21855,0x395489d463404b5c335908c825de),(21865,0x394488d462403c5c235828c625d2),
(21875,0x394487d461402d5c235748c625c5),(21885,0x394486d462401d5c235658c425b9),(21895,0x393485d461400e5c135578c325ad),(21905,0x393484d4603fff5c035498c225a1),
(21915,0x393483d4613fef5bf353b8c02595)] = true := by
  decide +kernel

private def c7_136 : run g7 7 65536 4096 cl7 21925 [
(21925,0x393482d4603fe05be352d8bf2589),(21935,0x392481d45f3fd15bf351e8bd257d),(21945,0x392480d4603fc15be35108bd2570),(21955,0x39247fd45f3fb25bd35028bc2564),
(21965,0x39147ed45e3fa35bc34f48ba2558),(21975,0x39147dd45e3f945bb34e68b9254c),(21985,0x39147cd45e3f845bb34d88b82540),(21995,0x39147bd45d3f755bb34c98b62534),
(22005,0x39047ad45d3f665ba34bb8b52528)] = true := by
  decide +kernel

private def c7_137 : run g7 7 65536 4096 cl7 22015 [
(22015,0x38f479e45c3f575b934ad8b4251c),(22025,0x38f478e45b3f485b9349f8b32510),(22035,0x38f477e45c3f385b834918b12504),(22045,0x38f476e45b3f295b734838b024f8),
(22055,0x38e475e45b3f1a5b734758af24ec),(22065,0x38e474e45a3f0b5b634678ae24e0),(22075,0x38e473e45a3efc5b534598ac24d4),(22085,0x38e472e45a3eec5b5344b8ab24c8),
(22095,0x38e471e45a3edd5b4343d8aa24bc)] = true := by
  decide +kernel

private def c7_138 : run g7 7 65536 4096 cl7 22105 [
(22105,0x38e470e4593ece5b4342e8a924b0),(22115,0x38c46ff4583ebf5b434208a824a4),(22125,0x38c46ef4583eb05b334128a62498),(22135,0x38c46df4573ea15b234048a5248c),
(22145,0x38c46cf4573e925b233f68a32481),(22155,0x38c46bf4563e835b133e88a22475),(22165,0x38c46af4563e745b133da8a12469),(22175,0x38b46a04563e645b033cc8a0245d),
(22185,0x38b46904563e555ae33bf89e2451),(22195,0x38b46804563e465ae33b189d2445)] = true := by
  decide +kernel

private def c7_139 : run g7 7 65536 4096 cl7 22205 [
(22205,0x38a46704553e375ad33a389c2439),(22215,0x38a46604553e285ad339589a242e),(22225,0x38946514543e195ac33878992422),(22235,0x38946414543e0a5ac33798982416),
(22245,0x38946314533dfb5ab336b897240a),(22255,0x38946214533dec5aa335d89623fe),(22265,0x38846124523ddd5aa334f89423f3),(22275,0x38846024523dce5a9334189323e7),
(22285,0x38845f24523dbf5a9333389223db),(22295,0x38845e24513db05a8332589123cf)] = true := by
  decide +kernel

private def c7_140 : run g7 7 65536 4096 cl7 22305 [
(22305,0x38745d34513da15a7331888f23c4),(22315,0x38745c34513d925a6330a88e23b8),(22325,0x38745b34503d835a632fc88d23ac),(22335,0x38645a44503d745a632ee88c23a0),
(22345,0x386459444f3d655a532e088a2395),(22355,0x386458444f3d565a532d28892389),(22365,0x385457544f3d475a332c5888237d),(22375,0x385456544f3d385a332b78862372),
(22385,0x385455544d3d2a5a232a98852366),(22395,0x384454644d3d1b5a2329b884235a)] = true := by
  decide +kernel

private def c7_141 : run g7 7 65536 4096 cl7 22405 [
(22405,0x384453644d3d0c5a1328e882234f),(22415,0x385452644c3cfd5a032808812343),(22425,0x384451744c3cee5a0327287f2338),(22435,0x384450744c3cdf59f326487e232c),
(22445,0x38344f844b3cd059e325787e2320),(22455,0x38344e844b3cc159e324987c2315),(22465,0x38344d844a3cb359d323b87b2309),(22475,0x38244c944a3ca459d322d87922fe),
(22485,0x38244b944a3c9559c322087822f2),(22495,0x38144aa4493c8659b321287622e7)] = true := by
  decide +kernel

private def c7_142 : run g7 7 65536 4096 cl7 22505 [
(22505,0x382449a4493c7759b320487622db),(22515,0x382448a4483c6959a31f787522cf),(22525,0x381447b4483c5a59931e987322c4),(22535,0x381446b4473c4b59931db87222b8),
(22545,0x380445c4473c3c59831ce87022ad),(22555,0x380444c4473c2d59831c087022a1),(22565,0x380443d4463c1f59731b286e2296),(22575,0x380442d4463c1059631a586c228b),
(22585,0x37f441e4463c01596319786b227f),(22595,0x37f440e4453bf2595318a86a2274)] = true := by
  decide +kernel

private def c7_143 : run g7 7 65536 4096 cl7 22605 [
(22605,0x37f43ff4443be4594317c8692268),(22615,0x37f43ef4443bd5594316e867225d),(22625,0x37e43e04443bc659331618662251),(22635,0x37d43d14433bb859331538652246),
(22645,0x37e43c14433ba95923146863223b),(22655,0x37d43b24433b9a5913138862222f),(22665,0x37d43a24433b8b590312b8612224),(22675,0x37c43934423b7d590311d85f2219),
(22685,0x37d43834423b6e58f311085e220d),(22695,0x37c43744413b6058f310285d2202)] = true := by
  decide +kernel

private def c7_144 : run g7 7 65536 4096 cl7 22705 [
(22705,0x37b43654403b5158e30f585b21f7),(22715,0x37c43554403b4258d30e785b21eb),(22725,0x37b434643f3b3458c30da85921e0),(22735,0x37b433643f3b2558c30cc85721d5),
(22745,0x37a432743f3b1658b30bf85721c9),(22755,0x37a431843e3b0858b30b185521be),(22765,0x37a430843e3af958a30a485421b3),(22775,0x37a42f943d3aeb58a309685221a8),
(22785,0x37942ea43d3adc5893089851219c),(22795,0x37942da43d3acd588307c8502191)] = true := by
  decide +kernel

private def c7_145 : run g7 7 65536 4096 cl7 22805 [
(22805,0x37942cb43c3abf588306e84e2186),(22815,0x37842bc43c3ab0587306184d217b),(22825,0x37842ac43b3aa2587305384c216f),(22835,0x378429d43b3a93586304684b2164),
(22845,0x377428e43b3a8558530398492159),(22855,0x378427e43b3a76585302b848214e),(22865,0x377426f43a3a68584301e8462143),(22875,0x377426043a3a5958330118452138),
(22885,0x37642514393a4b5833003845212c),(22895,0x37642414393a3c5822ff68432121)] = true := by
  decide +kernel

private def c7_146 : run g7 7 65536 4096 cl7 22905 [
(22905,0x37642324383a2e5812fe98422116),(22915,0x37542234383a1f5812fdb840210b),(22925,0x37542144373a115802fce83f2100),(22935,0x37442054373a0257f2fc183d20f5),
(22945,0x37541f543739f457f2fb383c20ea),(22955,0x37441e643639e657e2fa683b20df),(22965,0x37441d743639d757d2f9983920d4),(22975,0x37341c843539c957c2f8c83820c9),
(22985,0x37341b943539ba57c2f7e83620be),(22995,0x37341a943439ac57b2f7183620b2)] = true := by
  decide +kernel

private def c7_147 : run g7 7 65536 4096 cl7 23005 [
(23005,0x373419a435399d57a2f6483520a7),(23015,0x372418b434398f57a2f57833209c),(23025,0x372417c43339815792f4a8322091),(23035,0x372416d43339725792f3c8312086),
(23045,0x371415e43239645782f2f830207b),(23055,0x371414f43239565772f2282d2071),(23065,0x371413f43239475762f1582c2066),(23075,0x371413043139395762f0882b205b),
(23085,0x3704121430392b5762efa8292050),(23095,0x3704112431391c5752eed8282045)] = true := by
  decide +kernel

private def c7_148 : run g7 7 65536 4096 cl7 23105 [
(23105,0x3704103430390e5742ee0827203a),(23115,0x36f40f442f39005732ed3826202f),(23125,0x36f40e542f38f15732ec68242024),(23135,0x36f40d642f38e35722eb98232019),
(23145,0x36e40c742e38d55712eac822200e),(23155,0x36e40b842d38c75702e9f8212003),(23165,0x36d40a942e38b85702e9281f1ff9),(23175,0x36d409a42d38aa56f2e8581d1fee),
(23185,0x36d408b42c389c56f2e7781c1fe3),(23195,0x36c407c42c388e56e2e6a81b1fd8)] = true := by
  decide +kernel

private def c7_149 : run g7 7 65536 4096 cl7 23205 [
(23205,0x36c406d42c387f56e2e5d81a1fcd),(23215,0x36c405e42b387156d2e508191fc2),(23225,0x36c404f42b386356c2e438171fb8),(23235,0x36b404042a385556c2e368161fad),
(23245,0x36b403142a384756b2e298141fa2),(23255,0x36b402242a383856a2e1c8131f97),(23265,0x36a4013429382a56a2e0f8111f8d),(23275,0x36a4004429381c5692e028101f82),
(23285,0x36a3ff5428380e5682df580f1f77),(23295,0x36a3fe642838005682de880e1f6c)] = true := by
  decide +kernel

private def c7_150 : run g7 7 65536 4096 cl7 23305 [
(23305,0x3693fd742737f25672ddb80c1f62),(23315,0x3693fc842737e45662dcf80b1f57),(23325,0x3693fb942737d55652dc280a1f4c),(23335,0x3693faa42637c75642db58081f42),
(23345,0x3693f9b42637b95642da88071f37),(23355,0x3673f8d42537ab5632d9b8061f2c),(23365,0x3673f7e425379d5632d8e8041f22),(23375,0x3673f6f424378f5622d818031f17),
(23385,0x3673f6042437815622d748021f0c),(23395,0x3673f5142337735612d678001f02)] = true := by
  decide +kernel

private def c7_151 : run g7 7 65536 4096 cl7 23405 [
(23405,0x3673f4242337655602d5a7ff1ef7),(23415,0x3663f33422375755f2d4e7fe1eec),(23425,0x3653f25422374955e2d417fc1ee2),(23435,0x3653f16421373b55e2d347fb1ed7),
(23445,0x3653f07421372d55d2d277f91ecd),(23455,0x3653ef8421371f55d2d1a7f81ec2),(23465,0x3653ee9420371155d2d0d7f71eb8),(23475,0x3643edb420370355b2d017f61ead),
(23485,0x3643ecc41f36f555b2cf47f51ea2),(23495,0x3643ebd41f36e755a2ce77f31e98)] = true := by
  decide +kernel

private def c7_152 : run g7 7 65536 4096 cl7 23505 [
(23505,0x3633eae41e36d955a2cda7f21e8d),(23515,0x3633e9f41e36cb5582cce7f01e83),(23525,0x3623e9141e36bd5582cc17ef1e78),(23535,0x3623e8241d36af5572cb47ed1e6e),
(23545,0x3623e7341d36a15572ca77ec1e64),(23555,0x3623e6441d36935562c9b7eb1e59),(23565,0x3613e5641c36855552c8e7e91e4f),(23575,0x3613e4741c36775552c817e81e44),
(23585,0x3613e3841c36695532c757e61e3a),(23595,0x3603e2a41b365b5532c687e61e2f)] = true := by
  decide +kernel

private def c7_153 : run g7 7 65536 4096 cl7 23605 [
(23605,0x3603e1b41b364d5532c5b7e41e25),(23615,0x3603e0c41a36405512c4f7e21e1b),(23625,0x35f3dfe41936325512c427e11e10),(23635,0x35f3def41936245512c357e01e06),
(23645,0x35f3de0419361654f2c297df1dfb),(23655,0x35e3dd2418360854f2c1c7dd1df1),(23665,0x35e3dc341835fa54f2c0f7dc1de7),(23675,0x35e3db441835ec54e2c037db1ddc),
(23685,0x35d3da641735df54d2bf67d91dd2),(23695,0x35d3d9741635d154c2bea7d81dc8)] = true := by
  decide +kernel

private def c7_154 : run g7 7 65536 4096 cl7 23705 [
(23705,0x35d3d8941635c354c2bdd7d71dbd),(23715,0x35d3d7a41635b554b2bd07d51db3),(23725,0x35d3d6b41635a754a2bc47d41da9),(23735,0x35c3d5d415359a54a2bb77d21d9f),
(23745,0x35c3d4e414358c5492bab7d11d94),(23755,0x35b3d40414357e5492b9e7d01d8a),(23765,0x35b3d3141435705472b927ce1d80),(23775,0x35a3d2341335635472b857cc1d76),
(23785,0x35a3d1441335555462b797cc1d6b),(23795,0x35b3d0541235475462b6c7ca1d61)] = true := by
  decide +kernel

private def c7_155 : run g7 7 65536 4096 cl7 23805 [
(23805,0x35a3cf7411353a5452b607c91d57),(23815,0x35a3ce8411352c5442b537c71d4d),(23825,0x3593cda411351e5432b477c71d42),(23835,0x3593ccb41135105432b3a7c51d38),
(23845,0x3583cbd41035035422b2e7c41d2e),(23855,0x3593cae41034f55422b217c21d24),(23865,0x3583ca041034e75412b157c01d1a),(23875,0x3573c9240e34da5412b087bf1d10),
(23885,0x3573c8340e34cc53f2afc7bd1d06),(23895,0x3573c7540e34be53e2af07bd1cfb)] = true := by
  decide +kernel

private def c7_156 : run g7 7 65536 4096 cl7 23905 [
(23905,0x3573c6640d34b153e2ae37bc1cf1),(23915,0x3563c5840d34a353d2ad77ba1ce7),(23925,0x3563c4940c349653d2aca7b91cdd),(23935,0x3563c3b40c348853c2abe7b71cd3),
(23945,0x3563c2c40c347a53b2ab27b61cc9),(23955,0x3553c1e40b346d53b2aa57b41cbf),(23965,0x3543c1040b345f53a2a997b31cb5),(23975,0x3553c0140a34525392a8d7b11cab),
(23985,0x3543bf340a34445392a807b01ca1),(23995,0x3533be540934375382a747af1c97)] = true := by
  decide +kernel

private def c7_157 : run g7 7 65536 4096 cl7 24005 [
(24005,0x3543bd640934295372a687ad1c8d),(24015,0x3533bc8409341b5372a5b7ac1c83),(24025,0x3533bb9408340e5362a4f7ab1c79),(24035,0x3533bab40834005352a437a91c6f),
(24045,0x3523b9d40733f35342a377a81c65),(24055,0x3523b8e40733e55342a2a7a71c5b),(24065,0x3523b8040633d85332a1e7a51c51),(24075,0x3513b7240633ca5322a127a41c47),
(24085,0x3503b6440533bd5312a067a31c3d),(24095,0x3513b5540433b053129f97a11c33)] = true := by
  decide +kernel

private def c7_158 : run g7 7 65536 4096 cl7 24105 [
(24105,0x3503b4740433a253029ed7a01c29),(24115,0x3503b39404339552f29e179e1c20),(24125,0x3503b2a404338752f29d579d1c16),(24135,0x34f3b1c403337a52e29c979b1c0c),
(24145,0x34f3b0e403336c52e29bc79a1c02),(24155,0x34e3b00402335f52d29b07991bf8),(24165,0x34f3af1402335152c29a47981bee),(24175,0x34e3ae3401334452b29987961be4),
(24185,0x34e3ad5401333752a298c7941bdb),(24195,0x34d3ac7401332952a29807931bd1),(24205,0x34d3ab9400331c52a29737921bc7)] = true := by
  decide +kernel

private def c7_159 : run g7 7 65536 4096 cl7 24215 [
(24215,0x34d3aaa3ff330f52929677911bbd),(24225,0x34c3a9c3ff3301528295b78f1bb3),(24235,0x34c3a8e3fe32f4527294f78d1baa),(24245,0x34b3a803fe32e7527294378c1ba0),
(24255,0x34b3a723fe32d9526293778b1b96),(24265,0x34b3a643fd32cc525292b78a1b8c),(24275,0x34b3a553fc32bf524291f7881b83),(24285,0x34b3a473fd32b152429137871b79),
(24295,0x34a3a393fc32a452329077861b6f),(24305,0x34a3a2b3fb329752228fb7841b65),(24315,0x3493a1d3fb328952128ef7821b5c)] = true := by
  decide +kernel

private def c7_160 : run g7 7 65536 4096 cl7 24325 [
(24325,0x3493a0f3fb327c52128e37811b52),(24335,0x3483a013fa326f52028d77801b48),(24345,0x34839f33f9326251f28cb77e1b3f),(24355,0x34839e53fa325451f28bf77d1b35),
(24365,0x34839d63f9324751e28b377c1b2b),(24375,0x34839c83f8323a51d28a777a1b22),(24385,0x34739ba3f8322d51d289b7791b18),(24395,0x34739ac3f7322051c288f7771b0f),
(24405,0x347399e3f7321251b28837761b05),(24415,0x34639903f7320551b28777751afb),(24425,0x34639823f631f851a286b7731af2)] = true := by
  decide +kernel

private def c7_161 : run g7 7 65536 4096 cl7 24435 [
(24435,0x34639743f531eb519285f7721ae8),(24445,0x34539663f531de51928537701adf),(24455,0x34539583f531d0518284776f1ad5),(24465,0x345394a3f431c3518283b76d1acc),
(24475,0x344393c3f431b6516283076c1ac2),(24485,0x344392e3f331a9515282476a1ab9),(24495,0x34439203f3319c515281876a1aaf),(24505,0x34339123f2318f514280c7681aa6),
(24515,0x34339043f2318251428007671a9c),(24525,0x34338f63f1317551327f47651a93),(24535,0x34238e93f0316851227e97641a89)] = true := by
  decide +kernel

private def c7_162 : run g7 7 65536 4096 cl7 24545 [
(24545,0x34138db3f1315a51127dd7621a80),(24555,0x34138cd3f0314d51127d17611a76),(24565,0x34138bf3f0314051027c57601a6d),(24575,0x34138b13ef313351027b975f1a63),
(24585,0x34038a33ef312650e27ae75d1a5a),(24595,0x34038953ee311950e27a275b1a51),(24605,0x34038873ee310c50d279675a1a47),(24615,0x34038793ed30ff50d278a7581a3e),
(24625,0x340386b3ed30f250b277f7581a34),(24635,0x33e385e3ec30e550b27737561a2b),(24645,0x33e38503ec30d850a27677541a22)] = true := by
  decide +kernel

private def c7_163 : run g7 7 65536 4096 cl7 24655 [
(24655,0x33e38423ec30cb50a275b7531a18),(24665,0x33e38343eb30be50927507521a0f),(24675,0x33e38263eb30b150827447501a06),(24685,0x33e38183ea30a4508273874f19fc),
(24695,0x33c380b3ea3097506272d74d19f3),(24705,0x33c37fd3e9308a506272174c19ea),(24715,0x33c37ef3e9307d506271574b19e0),(24725,0x33c37e13e93070504270a74919d7),
(24735,0x33b37d43e7306450426fe74819ce),(24745,0x33b37c63e7305750426f274619c5),(24755,0x33b37b83e7304a50226e774519bb)] = true := by
  decide +kernel

private def c7_164 : run g7 7 65536 4096 cl7 24765 [
(24765,0x33b37aa3e6303d50226db74419b2),(24775,0x33a379d3e6303050126d074219a9),(24785,0x33a378f3e5302350026c474019a0),(24795,0x33937813e530164ff26b97401996),
(24805,0x33937733e530094ff26ad73e198d),(24815,0x33837663e42ffd4fe26a173d1984),(24825,0x33837583e32ff04fd269673b197b),(24835,0x338374a3e32fe34fd268a7391972),
(24845,0x337373d3e32fd64fc267f7391968),(24855,0x337372f3e22fc94fb2673737195f),(24865,0x33737213e22fbc4fa26687361956)] = true := by
  decide +kernel

private def c7_165 : run g7 7 65536 4096 cl7 24875 [
(24875,0x33637143e12fb04fa265c734194d),(24885,0x33637063e12fa34f926517331944),(24895,0x33636f83e02f964f92645731193b),(24905,0x33536eb3e02f894f7263a7301932),
(24915,0x33536dd3df2f7d4f7262e72e1929),(24925,0x33536cf3df2f704f6262372d1920),(24935,0x33436c23de2f634f6261772c1916),(24945,0x33536b43de2f564f5260c72b190d),
(24955,0x33436a73dd2f4a4f326017291904),(24965,0x33436993dd2f3d4f325f572818fb),(24975,0x333368c3dd2f304f225ea72618f2)] = true := by
  decide +kernel

private def c7_166 : run g7 7 65536 4096 cl7 24985 [
(24985,0x333367e3dc2f234f225de72518e9),(24995,0x33336703db2f174f125d372418e0),(25005,0x33236633db2f0a4f125c772218d7),(25015,0x33236553db2efd4f025bc72118ce),
(25025,0x33136483da2ef14ef25b171f18c5),(25035,0x331363a3da2ee44ef25a571e18bc),(25045,0x331362d3da2ed74ee259a71d18b3),(25055,0x331361f3d92ecb4ec258f71b18aa),
(25065,0x33036123d82ebe4ec258371a18a1),(25075,0x33036043d72eb24eb25787171899),(25085,0x32f35f73d72ea54ea256d7161890)] = true := by
  decide +kernel

private def c7_167 : run g7 7 65536 4096 cl7 25095 [
(25095,0x32f35e93d72e984ea25617151887),(25105,0x32f35dc3d62e8c4e92556713187e),(25115,0x32f35ce3d62e7f4e8254b7121875),(25125,0x32e35c13d52e734e72540711186c),
(25135,0x32e35b33d52e664e725347101863),(25145,0x32d35a63d52e594e6252970e185a),(25155,0x32d35993d42e4d4e5251e70d1851),(25165,0x32d358b3d42e404e4251370b1849),
(25175,0x32c357e3d32e344e4250770a1840),(25185,0x32c35703d32e274e324fc7081837),(25195,0x32c35633d22e1b4e224f1707182e)] = true := by
  decide +kernel

private def c7_168 : run g7 7 65536 4096 cl7 25205 [
(25205,0x32b35563d22e0e4e224e67061825),(25215,0x32b35483d12e024e124db705181c),(25225,0x32b353b3d12df54e124cf7021814),(25235,0x32a352e3d02de94e024c4701180b),
(25245,0x32a35203d02ddc4df24b97001802),(25255,0x32935133cf2dd04de24ae6ff17f9),(25265,0x32a35053cf2dc34dd24a36fd17f1),(25275,0x32934f83ce2db74dc24986fc17e8),
(25285,0x32834eb3cd2dab4dc248c6fa17df),(25295,0x32834de3cd2d9e4dc24816f917d6),(25305,0x32834d03cd2d924db24766f717ce)] = true := by
  decide +kernel

private def c7_169 : run g7 7 65536 4096 cl7 25315 [
(25315,0x32734c33cd2d854da246b6f617c5),(25325,0x32734b63cc2d794d924606f517bc),(25335,0x32734a83cc2d6c4d824556f317b4),(25345,0x327349b3cb2d604d7244a6f217ab),
(25355,0x326348e3ca2d544d7243f6f117a2),(25365,0x32534813ca2d474d624346ef179a),(25375,0x32634733c92d3b4d524296ed1791),(25385,0x32534663c92d2f4d4241e6ec1788),
(25395,0x32534593c92d224d424136ea1780),(25405,0x324344c3c82d164d324086e91777),(25415,0x324343e3c72d0a4d223fd6e7176f)] = true := by
  decide +kernel

private def c7_170 : run g7 7 65536 4096 cl7 25425 [
(25425,0x32434313c72cfd4d123f26e61766),(25435,0x32334243c72cf14d123e76e5175d),(25445,0x32334173c62ce54d023dc6e31755),(25455,0x322340a3c62cd84cf23d16e2174c),
(25465,0x32233fd3c52ccc4ce23c66e01744),(25475,0x32233ef3c52cc04ce23bb6df173b),(25485,0x32233e23c42cb44cd23b06dd1733),(25495,0x32133d53c42ca74cc23a56dc172a),
(25505,0x32133c83c32c9b4cc239a6db1722),(25515,0x32033bb3c32c8f4cb238f6da1719),(25525,0x32033ae3c22c834ca23846d81711)] = true := by
  decide +kernel

private def c7_171 : run g7 7 65536 4096 cl7 25535 [
(25535,0x31f33a13c22c764ca23796d71708),(25545,0x32033933c12c6a4c9236e6d51700),(25555,0x32033863c12c5e4c823646d416f7),(25565,0x31f33793c02c524c723596d216ef),
(25575,0x31f336c3bf2c464c6234e6d116e6),(25585,0x31e335f3c02c394c623436cf16de),(25595,0x31e33523bf2c2d4c523386cf16d5),(25605,0x31d33453be2c214c5232d6cd16cd),
(25615,0x31d33383be2c154c323236cb16c5),(25625,0x31d332b3bd2c094c323186ca16bc),(25635,0x31c331e3bd2bfd4c2230d6c816b4)] = true := by
  decide +kernel

private def c7_172 : run g7 7 65536 4096 cl7 25645 [
(25645,0x31c33113bd2bf04c123026c716ab),(25655,0x31b33043bc2be44c122f76c616a3),(25665,0x31b32f73bc2bd84bf22ed6c4169b),(25675,0x31b32ea3bb2bcc4bf22e26c31692),
(25685,0x31a32dd3bb2bc04be22d76c1168a),(25695,0x31a32d03ba2bb44be22cc6c01682),(25705,0x31a32c33b92ba84bc22c26bf1679),(25715,0x31932b63b92b9c4bc22b76bd1671),
(25725,0x31932a93b82b904bb22ac6bb1669),(25735,0x319329c3b82b844bb22a16ba1661),(25745,0x319328f3b72b784ba22976b91658),(25755,0x31832823b72b6c4b9228c6b71650)] = true := by
  decide +kernel

private def c7_173 : run g7 7 65536 4096 cl7 25765 [
(25765,0x31832753b62b604b922816b51648),(25775,0x31832683b62b544b722776b5163f),(25785,0x317325b3b52b484b7226c6b31637),(25795,0x316324f3b52b3c4b622616b1162f),
(25805,0x31632423b42b304b522576b01627),(25815,0x31632353b42b244b5224c6ae161f),(25825,0x31532283b32b184b422416ae1616),(25835,0x315321b3b32b0c4b322376ac160e),
(25845,0x315320e3b32b004b3222c6aa1606),(25855,0x31532013b22af44b122226a915fe),(25865,0x31531f43b22ae84b122176a715f6),(25875,0x31331e83b12adc4b1220c6a715ed)] = true := by
  decide +kernel

private def c7_174 : run g7 7 65536 4096 cl7 25885 [
(25885,0x31331db3b12ad04af22026a515e5),(25895,0x31331ce3b02ac44af21f76a315dd),(25905,0x31331c13b02ab84ae21ed6a215d5),(25915,0x31331b43b02aac4ad21e26a015cd),
(25925,0x31231a83af2aa04ac21d869f15c5),(25935,0x312319b3ae2a954ac21cd69d15bd),(25945,0x311318e3ae2a894ab21c369c15b5),(25955,0x31131813ad2a7d4aa21b869a15ad),
(25965,0x31031753ad2a714a921ae69a15a4),(25975,0x31031683ad2a654a921a3698159c),(25985,0x310315b3ac2a594a821996971594),(25995,0x310314e3ab2a4e4a7218e695158c)] = true := by
  decide +kernel

private def c7_175 : run g7 7 65536 4096 cl7 26005 [
(26005,0x30f31423ab2a424a621846941584),(26015,0x30f31353aa2a364a62179692157c),(26025,0x30f31283aa2a2a4a5216f6911574),(26035,0x30f311b3aa2a1e4a5216468f156c),
(26045,0x30e310f3a82a134a3215a68e1564),(26055,0x30d31023a82a074a2215068d155c),(26065,0x30d30f53a829fb4a2214568b1554),(26075,0x30c30e93a829ef4a1213b68a154c),
(26085,0x30c30dc3a629e44a121306881544),(26095,0x30c30cf3a629d84a02126687153c),(26105,0x30b30c33a629cc49e211c6861534),(26115,0x30b30b63a629c049e2111683152d)] = true := by
  decide +kernel

private def c7_176 : run g7 7 65536 4096 cl7 26125 [
(26125,0x30a30aa3a529b549d21076821525),(26135,0x30a309d3a429a949c20fd681151d),(26145,0x30a30903a4299d49c20f267f1515),(26155,0x30930843a3299249b20e867e150d),
(26165,0x30a30773a3298649a20de67d1505),(26175,0x309306b3a3297a49a20d367b14fd),(26185,0x309305e3a2296f49920c967a14f5),(26195,0x30930513a1296349820bf67914ed),
(26205,0x30830453a1295749820b467614e6),(26215,0x30830383a0294c49720aa67514de),(26225,0x307302c3a0294049620a067414d6),(26235,0x307301f3a02934495209667314ce)] = true := by
  decide +kernel

private def c7_177 : run g7 7 65536 4096 cl7 26245 [
(26245,0x306301339f2929495208b67114c6),(26255,0x306300639f291d494208166f14bf),(26265,0x3052ffa39e2912493207766e14b7),(26275,0x3062fed39e2906492206d66d14af),
(26285,0x3052fe139e28fa491206366c14a7),(26295,0x3052fd439c28ef491205866a149f),(26305,0x3042fc839c28e3490204e6681498),(26315,0x3042fbb39b28d848f20446671490),
(26325,0x3032faf39b28cc48e203a6661488),(26335,0x3042fa239a28c148d20306641481),(26345,0x3032f9639a28b548c20266631479),(26355,0x3022f8a39928aa48c201b6611471)] = true := by
  decide +kernel

private def c7_178 : run g7 7 65536 4096 cl7 26365 [
(26365,0x3022f7d399289e48b20116601469),(26375,0x3012f71398289348a200765e1462),(26385,0x3022f64398288748a1ffd65d145a),(26395,0x3012f58397287c4891ff365c1452),
(26405,0x3002f4c39728704881fe965a144b),(26415,0x3002f3f39628654871fdf6591443),(26425,0x3002f3339628594861fd5658143b),(26435,0x3002f26396284e4851fcb6561434),
(26445,0x2ff2f1a39528434851fc1655142c),(26455,0x2fe2f0e39528374851fb66531425),(26465,0x2ff2f01394282c4841fac652141d),(26475,0x2fe2ef539428204831fa26511415)] = true := by
  decide +kernel

private def c7_179 : run g7 7 65536 4096 cl7 26485 [
(26485,0x2fd2ee939328154821f9864f140e),(26495,0x2fe2edc392280a4821f8e64e1406),(26505,0x2fd2ed039227fe4811f8464c13ff),(26515,0x2fc2ec439127f34801f7a64b13f7),
(26525,0x2fd2eb739127e747f1f7064913f0),(26535,0x2fc2eab39127dc47f1f6664813e8),(26545,0x2fb2e9f39027d147e1f5c64613e1),(26555,0x2fb2e9339027c547c1f5364513d9),
(26565,0x2fb2e8638f27ba47b1f4964313d2),(26575,0x2fb2e7a38e27af47b1f3f64213ca),(26585,0x2fa2e6e38e27a347a1f3564013c3),(26595,0x2f92e6238e27984791f2b63f13bb)] = true := by
  decide +kernel

private def c7_180 : run g7 7 65536 4096 cl7 26605 [
(26605,0x2fa2e5538d278d4791f2163d13b4),(26615,0x2f92e4938c27824781f1763c13ac),(26625,0x2f92e3d38c27764771f0d63a13a5),(26635,0x2f82e3138c276b4771f03639139d),
(26645,0x2f72e2538b27604761ef96381396),(26655,0x2f82e1838a27554751eef637138e),(26665,0x2f72e0c38a27494741ee66351387),(26675,0x2f72e0038a273e4731edc6331380),
(26685,0x2f62df438927334731ed26321378),(26695,0x2f62de838827284721ec86301371),(26705,0x2f52ddc388271c4711ebe6301369),(26715,0x2f52dd038827114711eb462e1362)] = true := by
  decide +kernel

private def c7_181 : run g7 7 65536 4096 cl7 26725 [
(26725,0x2f52dc3387270646f1eab62c135b),(26735,0x2f52db738626fb46f1ea162b1353),(26745,0x2f42dab38626f046e1e97629134c),(26755,0x2f42d9f38526e546e1e8d6281345),
(26765,0x2f32d9338526d946c1e84627133d),(26775,0x2f32d8738526ce46b1e7a6251336),(26785,0x2f22d7b38426c346b1e70623132f),(26795,0x2f22d6f38326b846a1e666231327),
(26805,0x2f22d6338326ad4691e5d6211320),(26815,0x2f12d5738226a24681e5361f1319),(26825,0x2f12d4b38226974681e4961e1312),(26835,0x2f02d3f381268c4681e3f61d130a)] = true := by
  decide +kernel

private def c7_182 : run g7 7 65536 4096 cl7 26845 [
(26845,0x2f02d3338026814661e3661b1303),(26855,0x2f02d2738026764661e2c61a12fc),(26865,0x2ef2d1b380266a4651e2261812f5),(26875,0x2ef2d0f380265f4641e1961712ed),
(26885,0x2ee2d0337f26544631e0f61612e6),(26895,0x2ee2cf737e26494631e0561412df),(26905,0x2ee2ceb37e263e4611dfc61212d8),(26915,0x2ed2cdf37d26334611df261112d1),
(26925,0x2ed2cd337d26284601de961012c9),(26935,0x2ed2cc737c261d45f1ddf60f12c2),(26945,0x2ec2cbb37c261245f1dd560d12bb),(26955,0x2ec2caf37b260745e1dcc60b12b4)] = true := by
  decide +kernel

private def c7_183 : run g7 7 65536 4096 cl7 26965 [
(26965,0x2ec2ca337b25fc45d1dc260a12ad),(26975,0x2ec2c9737a25f145c1db960812a6),(26985,0x2eb2c8b37a25e645c1daf607129f),(26995,0x2eb2c7f37925db45b1da56061297),
(27005,0x2eb2c7337925d045a1d9c6051290),(27015,0x2e92c6837825c645a1d926031289),(27025,0x2e92c5c37725bb4581d896021282),(27035,0x2e92c5037725b04581d7f600127b),
(27045,0x2e92c4437625a54571d765ff1274),(27055,0x2e92c38376259a4561d6c5fd126d),(27065,0x2e82c2c375258f4551d635fc1266),(27075,0x2e82c2037525844551d595fa125f),
(27085,0x2e72c1537525794541d505f91258)] = true := by
  decide +kernel

private def c7_184 : run g7 7 65536 4096 cl7 27095 [
(27095,0x2e72c09374256e4531d465f71251),(27105,0x2e72bfd37325644521d3d5f6124a),(27115,0x2e62bf137325594511d345f41243),(27125,0x2e62be5372254e4511d2a5f3123c),
(27135,0x2e52bda37225434501d215f21235),(27145,0x2e52bce372253844f1d175f0122e),(27155,0x2e52bc2371252d44e1d0e5ef1227),(27165,0x2e52bb6370252344e1d045ed1220),
(27175,0x2e32bab370251844d1cfb5ec1219),(27185,0x2e32b9f36f250d44c1cf25eb1212),(27195,0x2e32b9336f250244b1ce85e9120b),(27205,0x2e32b8736e24f844a1cdf5e81204),
(27215,0x2e22b7c36d24ed4491cd65e711fd)] = true := by
  decide +kernel

private def c7_185 : run g7 7 65536 4096 cl7 27225 [
(27225,0x2e22b7036d24e24491ccc5e511f6),(27235,0x2e22b6436d24d74481cc35e411ef),(27245,0x2e12b5936c24cd4471cba5e211e9),(27255,0x2e12b4d36b24c24471cb05e011e2),
(27265,0x2e12b4136b24b74461ca75df11db),(27275,0x2e02b3636b24ac4451c9e5de11d4),(27285,0x2e02b2a36a24a24451c945dc11cd),(27295,0x2e02b1e36a24974431c8b5db11c6),
(27305,0x2df2b13369248c4421c825da11bf),(27315,0x2df2b0736824824411c795d811b9),(27325,0x2df2afb36824774411c6f5d611b2),(27335,0x2de2af0368246c4401c665d511ab),
(27345,0x2de2ae4367246243f1c5d5d411a4)] = true := by
  decide +kernel

private def c7_186 : run g7 7 65536 4096 cl7 27355 [
(27355,0x2dd2ad9367245743e1c545d3119d),(27365,0x2dd2acd366244c43e1c4a5d11197),(27375,0x2dd2ac1365244243d1c415cf1190),(27385,0x2dc2ab6365243743c1c385ce1189),
(27395,0x2dc2aaa364242d43b1c2f5cd1182),(27405,0x2db2a9f364242243a1c265cb117c),(27415,0x2db2a93364241743a1c1c5ca1175),(27425,0x2da2a88363240d4391c135c9116e),
(27435,0x2da2a7c36324024391c0a5c71167),(27445,0x2d92a7136223f84381c015c51161),(27455,0x2d92a6536123ed4371bf85c4115a),(27465,0x2d82a5a36023e34361bef5c31153),
(27475,0x2d92a4e36023d84361be55c1114d)] = true := by
  decide +kernel

private def c7_187 : run g7 7 65536 4096 cl7 27485 [
(27485,0x2d82a4335f23ce4351bdc5c01146),(27495,0x2d82a3735f23c34341bd35bf113f),(27505,0x2d72a2c35e23b94331bca5bd1139),(27515,0x2d72a2035e23ae4321bc15bc1132),
(27525,0x2d62a1535d23a44311bb85bb112b),(27535,0x2d62a0935d23994311baf5b91125),(27545,0x2d629fe35c238f4301ba65b7111e),(27555,0x2d629f235c238442f1b9d5b61117),
(27565,0x2d529e735b237a42e1b945b41111),(27575,0x2d429dc35b236f42d1b8b5b3110a),(27585,0x2d429d035a236542d1b825b11104),(27595,0x2d429c535a235a42c1b795b010fd),
(27605,0x2d429b9359235042b1b705af10f6)] = true := by
  decide +kernel

private def c7_188 : run g7 7 65536 4096 cl7 27615 [
(27615,0x2d329ae359234642a1b675ad10f0),(27625,0x2d229a3359233b4291b5e5ac10e9),(27635,0x2d3299735823314291b555aa10e3),(27645,0x2d2298c35823264281b4c5aa10dc),
(27655,0x2d12981357231c4271b435a810d6),(27665,0x2d1297535623124261b3a5a710cf),(27675,0x2d1296a35623074261b315a510c9),(27685,0x2d0295f35522fd4251b285a410c2),
(27695,0x2d0295335422f34241b1f5a210bc),(27705,0x2d0294835522e84241b165a110b5),(27715,0x2cf293d35422de4231b0d59f10af),(27725,0x2cf293135322d44221b0459e10a8),
(27735,0x2cf292635322c94211afb59c10a2)] = true := by
  decide +kernel

private def c7_189 : run g7 7 65536 4096 cl7 27745 [
(27745,0x2ce291b35222bf4201af359c109b),(27755,0x2cd291035122b541f1aea59a1095),(27765,0x2ce290435122ab41f1ae1599108e),(27775,0x2cd28f935122a041e1ad85971088),
(27785,0x2cc28ee350229641d1acf5951082),(27795,0x2cc28e334f228c41d1ac6594107b),(27805,0x2cc28d734f228141c1abd5931075),(27815,0x2cc28cc34f227741a1ab5592106e),
(27825,0x2cb28c134e226d41a1aac5901068),(27835,0x2ca28b634d22634191aa358e1062),(27845,0x2ca28ab34c22594191a9a58d105b),(27855,0x2ca289f34d224e4181a9158c1055),
(27865,0x2ca289434c22444171a8958a104f)] = true := by
  decide +kernel

private def c7_190 : run g7 7 65536 4096 cl7 27875 [
(27875,0x2c9288934b223a4161a805891048),(27885,0x2c9287e34b22304151a775871042),(27895,0x2c8287334a22264151a6e586103c),(27905,0x2c72868349221c4131a665851035),
(27915,0x2c7285d34a22114131a5d583102f),(27925,0x2c7285134922074121a545821029),(27935,0x2c7284634821fd4111a4c5811022),(27945,0x2c6283b34821f34101a4357f101c),
(27955,0x2c6283034721e94101a3a57d1016),(27965,0x2c6282534621df40f1a3157c1010),(27975,0x2c5281a34621d540e1a2957b1009),(27985,0x2c5280f34521cb40e1a205791003),
(27995,0x2c4280434521c040d1a175780ffd)] = true := by
  decide +kernel

private def c7_191 : run g7 7 65536 4096 cl7 28005 [
(28005,0x2c427f934521b640c1a0f5760ff7),(28015,0x2c327ee34421ac40b1a065760ff0),(28025,0x2c327e334421a240a19fe5740fea),(28035,0x2c227d8343219840919f55720fe4),
(28045,0x2c227cd342218e40919ec5710fde),(28055,0x2c227c2342218440819e456f0fd8),(28065,0x2c127b7341217a40719db56f0fd1),(28075,0x2c127ac341217040619d356d0fcb),
(28085,0x2c027a1340216640519ca56b0fc5),(28095,0x2c02796340215c40519c156a0fbf),(28105,0x2c0278b33f215240419b95680fb9),(28115,0x2bf278033f214840319b05670fb3),
(28125,0x2bf277533e213e40219a85660fac),(28135,0x2bf276a33e2134402199f5650fa6)] = true := by
  decide +kernel

private def c7_192 : run g7 7 65536 4096 cl7 28145 [
(28145,0x2be275f33d212a40019975630fa0),(28155,0x2be275433d2120400198e5620f9a),(28165,0x2be274933c21163ff19865600f94),(28175,0x2bd273e33b210d3ff197d55f0f8e),
(28185,0x2bd273333a21033fd197555d0f88),(28195,0x2bd272833a20f93fd196c55c0f82),(28205,0x2bc271e33a20ef3fc196455a0f7c),(28215,0x2bb271333920e53fc195b5590f76),
(28225,0x2bb270833920db3fa19535580f70),(28235,0x2bb26fd33820d13fa194a5560f6a),(28245,0x2bb26f233820c73f919425550f64),(28255,0x2ba26e733820bd3f919395540f5d),
(28265,0x2ba26dc33620b43f719315530f57),(28275,0x2b926d233620aa3f619295510f51)] = true := by
  decide +kernel

private def c7_193 : run g7 7 65536 4096 cl7 28285 [
(28285,0x2b926c733520a03f619205500f4b),(28295,0x2b826bc33520963f5191854f0f45),(28305,0x2b826b1335208c3f5190f54d0f3f),(28315,0x2b826a633420823f3190754b0f3a),
(28325,0x2b7269c33320793f218ff54a0f34),(28335,0x2b72691333206f3f218f65480f2e),(28345,0x2b7268633220653f118ee5470f28),(28355,0x2b6267b332205b3f018e65460f22),
(28365,0x2b5267133120523f018dd5440f1c),(28375,0x2b5266633120483ef18d55430f16),(28385,0x2b5265b330203e3ee18cd5420f10),(28395,0x2b5265033020343ed18c45400f0a),
(28405,0x2b4264632f202b3ec18bc53f0f04),(28415,0x2b4263b32f20213eb18b453e0efe)] = true := by
  decide +kernel

private def c7_194 : run g7 7 65536 4096 cl7 28425 [
(28425,0x2b4263032e20173ea18ac53d0ef8),(28435,0x2b3262532d200e3ea18a353b0ef2),(28445,0x2b2261b32d20043e9189b5390eed),(28455,0x2b2261032d1ffa3e818935380ee7),
(28465,0x2b2260532c1ff03e8188a5370ee1),(28475,0x2b125fb32b1fe73e718825350edb),(28485,0x2b125f032b1fdd3e6187a5340ed5),(28495,0x2b025e632a1fd43e518725330ecf),
(28505,0x2b025db32a1fca3e4186a5310eca),(28515,0x2b025d03291fc03e418615300ec4),(28525,0x2af25c63281fb73e3185952e0ebe),(28535,0x2af25bb3281fad3e2185152d0eb8),
(28545,0x2af25b03281fa33e1184952c0eb2),(28555,0x2ae25a63271f9a3e0184152a0ead)] = true := by
  decide +kernel

private def c7_195 : run g7 7 65536 4096 cl7 28565 [
(28565,0x2ae259b3271f903df18395290ea7),(28575,0x2ad25913261f873df18305280ea1),(28585,0x2ad25863261f7d3de18285260e9b),(28595,0x2ac257c3251f733dd18205240e96),
(28605,0x2ac25713241f6a3dc18185230e90),(28615,0x2ac25663241f603dc18105220e8a),(28625,0x2ab255c3231f573db18085210e84),(28635,0x2ab25513231f4d3da180051f0e7f),
(28645,0x2aa25473221f443d917f851e0e79),(28655,0x2ab253c3221f3a3d917ef51d0e73),(28665,0x2aa25323211f313d817e751b0e6e),(28675,0x2aa25273211f273d717df51a0e68),
(28685,0x2a9251d3201f1e3d617d75190e62),(28695,0x2a925123201f143d617cf5170e5d)] = true := by
  decide +kernel

private def c7_196 : run g7 7 65536 4096 cl7 28705 [
(28705,0x2a8250831f1f0b3d517c75160e57),(28715,0x2a724fe31f1f013d417bf5150e51),(28725,0x2a724f331e1ef83d317b75130e4c),(28735,0x2a724e931e1eee3d217af5120e46),
(28745,0x2a724de31d1ee53d217a75110e40),(28755,0x2a624d431c1edc3d1179f50f0e3b),(28765,0x2a624c931c1ed23d0179750e0e35),(28775,0x2a524bf31b1ec93cf178f50d0e2f),
(28785,0x2a524b531b1ebf3cf178750b0e2a),(28795,0x2a524aa31a1eb63ce177f50a0e24),(28805,0x2a424a03191ead3cd17775080e1f),(28815,0x2a424953191ea33cc176f5070e19),
(28825,0x2a3248b3181e9a3cc17675050e14),(28835,0x2a324813181e913cb175f5040e0e)] = true := by
  decide +kernel

private def c7_197 : run g7 7 65536 4096 cl7 28845 [
(28845,0x2a324763181e873c917585030e08),(28855,0x2a2246c3171e7e3c817505010e03),(28865,0x2a124623161e753c817485000dfd),(28875,0x2a224573161e6b3c717404fe0df8),
(28885,0x2a1244d3151e623c617384fd0df2),(28895,0x2a024433141e593c617304fc0ded),(28905,0x2a124383151e4f3c517284fb0de7),(28915,0x2a0242e3141e463c417204f90de2),
(28925,0x29f24243131e3d3c317194f80ddc),(28935,0x29f241a3131e333c217114f60dd7),(28945,0x29f240f3121e2a3c217094f50dd1),(28955,0x29e24053111e213c117014f40dcc),
(28965,0x29e23fb3111e183c016f94f20dc7),(28975,0x29d23f13111e0e3c016f14f10dc1),(28985,0x29d23e63101e053be16ea4ef0dbc)] = true := by
  decide +kernel

private def c7_198 : run g7 7 65536 4096 cl7 28995 [
(28995,0x29d23dc30f1dfc3be16e24ee0db6),(29005,0x29c23d230f1df33bd16da4ed0db1),(29015,0x29b23c830e1dea3bc16d24ec0dab),(29025,0x29c23bd30e1de03bb16cb4ea0da6),
(29035,0x29b23b330d1dd73ba16c34e80da1),(29045,0x29b23a930d1dce3ba16bb4e80d9b),(29055,0x29a239f30c1dc53b916b34e60d96),(29065,0x299239530b1dbc3b816ac4e50d90),
(29075,0x299238b30c1db23b716a44e30d8b),(29085,0x299238030b1da93b7169c4e20d86),(29095,0x299237630a1da03b616944e10d80),(29105,0x298236c30a1d973b5168d4df0d7b),
(29115,0x29823623091d8e3b416854de0d76),(29125,0x29723583081d853b4167d4dd0d70),(29135,0x297234e3081d7c3b216764db0d6b)] = true := by
  decide +kernel

private def c7_199 : run g7 7 65536 4096 cl7 29145 [
(29145,0x29623443071d733b2166e4da0d66),(29155,0x296233a3061d6a3b116664d90d60),(29165,0x29523303071d603b0165f4d70d5b),(29175,0x29623253061d573b016574d60d56),
(29185,0x295231b3051d4e3af164f4d50d50),(29195,0x29523113051d453ae16484d30d4b),(29205,0x29423073041d3c3ad16404d20d46),(29215,0x29422fd3041d333ac16394d00d41),
(29225,0x29322f33031d2a3ac16314d00d3b),(29235,0x29322e93031d213ab16294ce0d36),(29245,0x29322df3021d183aa16224cc0d31),(29255,0x29222d53021d0f3aa161a4cb0d2c),
(29265,0x29222cb3011d063a816134ca0d26),(29275,0x29122c13001cfd3a8160b4c90d21),(29285,0x29122b73001cf43a716044c70d1c)] = true := by
  decide +kernel

private def c7_200 : run g7 7 65536 4096 cl7 29295 [
(29295,0x29122ad2ff1ceb3a615fc4c60d17),(29305,0x29022a32ff1ce23a515f54c40d12),(29315,0x29022992fe1cd93a515ed4c40d0c),(29325,0x290228f2fe1cd03a315e64c20d07),
(29335,0x28f22852fd1cc73a315de4c10d02),(29345,0x28f227b2fc1cbf3a215d74bf0cfd),(29355,0x28d22722fc1cb63a115cf4be0cf8),(29365,0x28d22682fb1cad3a015c84bc0cf3),
(29375,0x28d225e2fb1ca43a015c04bc0ced),(29385,0x28d22542fa1c9b39f15b94ba0ce8),(29395,0x28c224a2fa1c9239e15b14b90ce3),(29405,0x28c22402f91c8939d15aa4b70cde),
(29415,0x28c22362f91c8039d15a24b60cd9),(29425,0x28b222c2f91c7739c159b4b40cd4),(29435,0x28b22222f71c6f39b15944b30ccf)] = true := by
  decide +kernel

private def c7_201 : run g7 7 65536 4096 cl7 29445 [
(29445,0x28a22192f71c6639a158c4b20cca),(29455,0x28a220f2f61c5d39915854b00cc5),(29465,0x28922052f61c54399157d4b00cbf),(29475,0x28921fb2f61c4b39815764ae0cba),
(29485,0x28921f12f51c42397156f4ad0cb5),(29495,0x28921e72f41c3a39715674ac0cb0),(29505,0x28721de2f41c3139515604aa0cab),(29515,0x28721d42f31c2839515584a90ca6),
(29525,0x28721ca2f31c1f39415514a80ca1),(29535,0x28721c02f21c17393154a4a60c9c),(29545,0x28621b72f11c0e39315424a50c97),(29555,0x28621ad2f11c05392153b4a40c92),
(29565,0x28521a32f11bfc39115344a20c8d),(29575,0x28521992f01bf4390152d4a10c88),(29585,0x28421902ef1beb38f15254a00c83)] = true := by
  decide +kernel

private def c7_202 : run g7 7 65536 4096 cl7 29595 [
(29595,0x28421862ef1be238e151e49e0c7e),(29605,0x284217c2ef1bd938d151749d0c79),(29615,0x28421722ee1bd138d150f49c0c74),(29625,0x28321692ed1bc838c150849b0c6f),
(29635,0x282215f2ed1bbf38b15014990c6a),(29645,0x28221552ec1bb738a14fa4980c65),(29655,0x281214c2ec1bae38a14f24970c60),(29665,0x28121422eb1ba538914eb4960c5b),
(29675,0x28121382ea1b9d38814e44930c57),(29685,0x280212f2ea1b9438714dd4920c52),(29695,0x28021252ea1b8b38614d64910c4d),(29705,0x280211b2e91b8338614ce4900c48),
(29715,0x27f21122e91b7a38514c748e0c43),(29725,0x27f21082e71b7238414c048d0c3e),(29735,0x27f20fe2e71b6938314b948c0c39)] = true := by
  decide +kernel

private def c7_203 : run g7 7 65536 4096 cl7 29745 [
(29745,0x27e20f52e71b6038214b248b0c34),(29755,0x27e20eb2e61b5838114ab48a0c2f),(29765,0x27d20e22e61b4f38114a34880c2b),(29775,0x27d20d82e51b47381149c4860c26),
(29785,0x27c20cf2e51b3e38014954850c21),(29795,0x27c20c52e41b3637f148e4840c1c),(29805,0x27c20bb2e31b2d37e14874830c17),(29815,0x27b20b22e21b2537d14804820c12),
(29825,0x27b20a82e21b1c37c14794800c0e),(29835,0x27a209f2e21b1337b147247f0c09),(29845,0x27a20952e11b0b37a146b47e0c04),(29855,0x279208c2e11b0237b146347d0bff),
(29865,0x27920822e01afa37a145c47b0bfa),(29875,0x27820792e01af137914554790bf6),(29885,0x279206f2df1ae9378144e4780bf1),(29895,0x27820662de1ae137714474770bec)] = true := by
  decide +kernel

private def c7_204 : run g7 7 65536 4096 cl7 29905 [
(29905,0x278205c2de1ad837614404760be7),(29915,0x27720532dd1ad037614394740be3),(29925,0x27720492dd1ac737514324730bde),(29935,0x27620402dc1abf374142b4720bd9),
(29945,0x27520372dc1ab637314244710bd4),(29955,0x275202d2db1aae372141d46f0bd0),(29965,0x27520242da1aa6372141646e0bcb),(29975,0x275201a2da1a9d371140f46d0bc6),
(29985,0x27420112d91a95370140846c0bc1),(29995,0x27420072d91a8c36f140146a0bbd),(30005,0x2731ffe2d91a8436f13fa4690bb8),(30015,0x2731ff52d81a7c36e13f34680bb3),
(30025,0x2731feb2d81a7336d13ec4660baf),(30035,0x2721fe22d71a6b36c13e64650baa),(30045,0x2711fd92d61a6336b13df4640ba5),(30055,0x2721fcf2d61a5a36a13d84620ba1)] = true := by
  decide +kernel

private def c7_205 : run g7 7 65536 4096 cl7 30065 [
(30065,0x2711fc62d51a5236913d14610b9c),(30075,0x2701fbd2d41a4a36913ca4610b97),(30085,0x2701fb32d41a4136813c345f0b93),(30095,0x2701faa2d41a3936713bc45e0b8e),
(30105,0x26f1fa12d31a3136713b545c0b8a),(30115,0x26f1f972d31a2836613ae45b0b85),(30125,0x26e1f8e2d21a2036513a845a0b80),(30135,0x26e1f852d11a1836413a14580b7c),
(30145,0x26e1f7b2d01a10363139a4570b77),(30155,0x26d1f722d11a0736313934550b73),(30165,0x26d1f692d019ff362138c4550b6e),(30175,0x26c1f602cf19f736213854540b69),
(30185,0x26c1f562ce19ef360137f4520b65),(30195,0x26c1f4d2cf19e635f13784510b60),(30205,0x26b1f442ce19de35f137144f0b5c),(30215,0x26a1f3b2cd19d635e136a44e0b57)] = true := by
  decide +kernel

private def c7_206 : run g7 7 65536 4096 cl7 30225 [
(30225,0x26a1f322cc19ce35e136344d0b53),(30235,0x26a1f282cc19c635c135d44c0b4e),(30245,0x26a1f1f2cc19bd35c135644a0b4a),(30255,0x2691f162cb19b535b134f4490b45),
(30265,0x2681f0d2ca19ad35b13484480b41),(30275,0x2681f042ca19a535913424470b3c),(30285,0x2681efa2c9199d359133b4450b38),(30295,0x2681ef12c8199535813344440b33),
(30305,0x2671ee82c8198d357132e4430b2f),(30315,0x2671edf2c8198435613274420b2a),(30325,0x2661ed62c7197c35613204400b26),(30335,0x2651ecd2c71974355131943f0b21),
(30345,0x2651ec42c6196c354131343e0b1d),(30355,0x2641ebb2c51964353130c43d0b18),(30365,0x2651eb12c5195c353130543b0b14),(30375,0x2641ea82c4195435112ff43b0b0f)] = true := by
  decide +kernel

private def c7_207 : run g7 7 65536 4096 cl7 30385 [
(30385,0x2641e9f2c4194c35112f84390b0b),(30395,0x2631e962c3194435012f24370b07),(30405,0x2631e8d2c2193c34f12eb4360b02),(30415,0x2621e842c2193434f12e44350afe),
(30425,0x2621e7b2c1192c34d12de4340af9),(30435,0x2621e722c1192434d12d74330af5),(30445,0x2611e692c0191c34d12d04310af1),(30455,0x2611e602c0191434b12ca4300aec),
(30465,0x2601e572bf190c34b12c342f0ae8),(30475,0x2601e4e2bf190434a12bd42e0ae3),(30485,0x25f1e452be18fc34912b642c0adf),(30495,0x25f1e3c2bd18f434812b042b0adb),
(30505,0x25f1e332bd18ec34812a942a0ad6),(30515,0x25e1e2a2bc18e434712a24290ad2),(30525,0x25e1e212bc18dc346129c4270ace),(30535,0x25d1e182bb18d434612954260ac9),
(30545,0x25d1e0f2bb18cc344128f4250ac5)] = true := by
  decide +kernel

private def c7_208 : run g7 7 65536 4096 cl7 30555 [
(30555,0x25d1e062bb18c434412884230ac1),(30565,0x25c1dfd2ba18bc34312824230abc),(30575,0x25c1df42ba18b4343127b4210ab8),(30585,0x25c1deb2b918ac34112754200ab4),
(30595,0x25b1de22b918a4341126e41e0ab0),(30605,0x25a1dda2b8189c340126841e0aab),(30615,0x25a1dd12b71895340126141c0aa7),(30625,0x2591dc82b6188d33e125b41b0aa3),
(30635,0x2591dbf2b6188533d125541a0a9e),(30645,0x2591db62b6187d33d124e4190a9a),(30655,0x2591dad2b5187533c12484170a96),(30665,0x2581da42b5186d33b12414160a92),
(30675,0x2581d9b2b4186633a123b4150a8d),(30685,0x2571d932b3185e33a12344140a89),(30695,0x2571d8a2b31856339122e4120a85),(30705,0x2561d812b2184e33812284110a81),
(30715,0x2561d782b21846338122140f0a7d)] = true := by
  decide +kernel

private def c7_209 : run g7 7 65536 4096 cl7 30725 [
(30725,0x2561d6f2b2183e336121b40f0a78),(30735,0x2551d672b01837335121540e0a74),(30745,0x2541d5e2b0182f335120e40c0a70),(30755,0x2541d552b01827334120840b0a6c),
(30765,0x2541d4c2b0181f33412014090a68),(30775,0x2541d432ae181833311fb4090a63),(30785,0x2531d3b2ae181033211f54080a5f),(30795,0x2531d322ae180833211ee4060a5b),
(30805,0x2521d292ad180033111e84050a57),(30815,0x2521d202ac17f932f11e24040a53),(30825,0x2511d182ac17f132f11db4020a4f),(30835,0x2511d0f2ac17e932e11d54020a4a),
(30845,0x2511d062aa17e232d11cf4000a46),(30855,0x2501cfe2aa17da32c11c93ff0a42),(30865,0x2501cf52aa17d232c11c23fe0a3e),(30875,0x2501cec2a917cb32b11bc3fc0a3a),
(30885,0x24e1ce42a917c332a11b63fb0a36)] = true := by
  decide +kernel

private def c7_210 : run g7 7 65536 4096 cl7 30895 [
(30895,0x24e1cdb2a817bb32911b03fa0a32),(30905,0x24e1cd22a717b432911a93f90a2e),(30915,0x24d1cca2a717ac32811a33f70a2a),(30925,0x24d1cc12a717a4327119d3f60a26),
(30935,0x24d1cb82a6179d32611973f60a21),(30945,0x24c1cb02a5179532611903f40a1d),(30955,0x24c1ca72a4178e325118a3f30a19),(30965,0x24c1c9e2a4178632411843f20a15),
(30975,0x24b1c962a4177e323117e3f10a11),(30985,0x24b1c8d2a3177732211783ef0a0d),(30995,0x24a1c852a3176f32111723ee0a09),(31005,0x24a1c7c2a21768322116b3ed0a05),
(31015,0x2491c742a2176032111653ec0a01),(31025,0x2491c6b2a11759320115f3ea09fd),(31035,0x2491c622a0175131f11593e909f9),(31045,0x2481c5a29f174a31e11533e809f5),
(31055,0x2481c5129f174231d114d3e709f1)] = true := by
  decide +kernel

private def c7_211 : run g7 7 65536 4096 cl7 31065 [
(31065,0x2471c4929f173a31d11463e609ed),(31075,0x2471c4029e173331c11403e509e9),(31085,0x2461c3829e172b31b113a3e309e5),(31095,0x2461c2f29d172431b11343e209e1),
(31105,0x2451c2729d171c31a112e3e109dd),(31115,0x2461c1e29c171531911283e009d9),(31125,0x2451c1629b170e31811223df09d5),(31135,0x2451c0d29b1706317111c3de09d1),
(31145,0x2441c0529a16ff31611163dc09cd),(31155,0x2441bfc29a16f731611103db09c9),(31165,0x2431bf429916f0315110a3da09c5),(31175,0x2431beb29916e831411043d809c2),
(31185,0x2421be329816e131310fe3d709be),(31195,0x2421bdb29816d931210f83d609ba),(31205,0x2421bd229716d231210f23d509b6),(31215,0x2411bca29616cb31110ec3d409b2),
(31225,0x2411bc129616c331010e63d309ae),(31235,0x2401bb929516bc30f10e03d209aa)] = true := by
  decide +kernel

private def c7_212 : run g7 7 65536 4096 cl7 31245 [
(31245,0x23f1bb129516b530f10da3d109a6),(31255,0x2401ba829516ad30e10d43cf09a2),(31265,0x23f1ba029416a630d10ce3ce099e),(31275,0x23f1b97294169e30c10c83cc099b),
(31285,0x23e1b8f293169730c10c23cb0997),(31295,0x23e1b87292169030b10bc3ca0993),(31305,0x23e1b7e292168830a10b63c9098f),(31315,0x23d1b76291168130a10b03c8098b),
(31325,0x23c1b6e290167a30910aa3c70987),(31335,0x23d1b65291167230810a43c50984),(31345,0x23c1b5d290166b308109e3c40980),(31355,0x23b1b5528f166430710983c3097c),
(31365,0x23b1b4c28e165d30610923c20978),(31375,0x23b1b4428e1655306108c3c10974),(31385,0x23a1b3c28d164e30410873c00970),(31395,0x2391b3428d164730310813be096d),
(31405,0x23a1b2b28c1640303107b3be0969),(31415,0x2391b2328c163830210753bd0965)] = true := by
  decide +kernel

private def c7_213 : run g7 7 65536 4096 cl7 31425 [
(31425,0x2381b1b28b1631302106f3bc0961),(31435,0x2381b1328b162a30110693ba095e),(31445,0x2381b0a28a162330010633b9095a),(31455,0x2371b0228a161b2ff105e3b80956),
(31465,0x2371afa28916142fe10583b70952),(31475,0x2361af2289160d2fe10523b5094f),(31485,0x2351aea28816062fd104c3b4094b),(31495,0x2361ae128715ff2fd10463b30947),
(31505,0x2351ad928615f82fb10413b20943),(31515,0x2351ad128715f02fa103b3b10940),(31525,0x2341ac928615e92fa10353b0093c),(31535,0x2331ac128515e22f9102f3af0938),
(31545,0x2331ab928515db2f910293ae0934),(31555,0x2331ab028415d42f710243ac0931),(31565,0x2331aa828315cd2f7101e3ab092d),(31575,0x2321aa028315c62f610183aa0929),
(31585,0x2321a9828315be2f610123a90926),(31595,0x2311a9028215b72f4100d3a80922)] = true := by
  decide +kernel

private def c7_214 : run g7 7 65536 4096 cl7 31605 [
(31605,0x2311a8828215b02f410073a7091e),(31615,0x2301a8028115a92f410013a5091b),(31625,0x2301a7828015a22f20ffc3a40917),(31635,0x22f1a70280159b2f20ff63a40913),
(31645,0x2301a6727f15942f10ff03a20910),(31655,0x22f1a5f27f158d2f00feb3a1090c),(31665,0x22f1a5727e15862ef0fe53a00908),(31675,0x22e1a4f27e157f2ef0fdf39e0905),
(31685,0x22e1a4727d15782ef0fd939e0901),(31695,0x22d1a3f27c15712ed0fd439c08fe),(31705,0x22d1a3727c156a2ed0fce39b08fa),(31715,0x22c1a2f27b15632eb0fc939a08f6),
(31725,0x22c1a2727b155c2eb0fc339908f3),(31735,0x22c1a1f27a15552eb0fbd39808ef),(31745,0x22b1a1727a154e2e90fb839608ec),(31755,0x22b1a0f27915472e90fb239608e8),
(31765,0x22a1a0727915402e90fac39508e4),(31775,0x22a19ff27815392e70fa739308e1)] = true := by
  decide +kernel

private def c7_215 : run g7 7 65536 4096 cl7 31785 [
(31785,0x22a19f727815322e70fa139208dd),(31795,0x22919ef277152b2e60f9c39108da),(31805,0x22919e727715242e50f9639008d6),(31815,0x22819df276151d2e40f9138e08d3),
(31825,0x22819d727615162e40f8b38e08cf),(31835,0x22819cf275150f2e30f8538d08cb),(31845,0x22619c827515082e20f8038b08c8),(31855,0x22619c027415012e20f7a38b08c4),
(31865,0x22619b827414fa2e00f7538908c1),(31875,0x22619b027314f42e00f6f38808bd),(31885,0x22519a827214ed2df0f6a38708ba),(31895,0x22519a027214e62df0f6438608b6),
(31905,0x225199827114df2dd0f5f38508b3),(31915,0x224199027114d82dd0f5938408af),(31925,0x223198927114d12dc0f5438208ac),(31935,0x223198127014ca2dc0f4e38208a8),
(31945,0x223197926f14c42db0f4938008a5),(31955,0x222197126e14bd2da0f4338008a1),(31965,0x222196926e14b62d90f3e37e089e)] = true := by
  decide +kernel

private def c7_216 : run g7 7 65536 4096 cl7 31975 [
(31975,0x222196126e14af2d90f3837d089a),(31985,0x221195a26d14a82d80f3337c0897),(31995,0x220195226d14a12d80f2d37a0894),(32005,0x220194a26c149b2d60f2837a0890),
(32015,0x220194226b14942d50f23378088d),(32025,0x220193a26b148d2d50f1d3780889),(32035,0x21f193326b14862d40f183760886),(32045,0x21e192b26914802d40f123760882),
(32055,0x21e192326914792d30f0d374087f),(32065,0x21e191b26914722d20f08373087c),(32075,0x21d1914269146b2d10f023720878),(32085,0x21d190c26714652d00efd3710875),
(32095,0x21d1904267145e2d00ef73700871),(32105,0x21c18fc26714572cf0ef236f086e),(32115,0x21b18f526614512ce0eed36d086b),(32125,0x21b18ed265144a2ce0ee736d0867),
(32135,0x21b18e526514432cd0ee236b0864),(32145,0x21a18de265143c2cc0edd36b0860),(32155,0x21a18d626414362cc0ed7369085d)] = true := by
  decide +kernel

private def c7_217 : run g7 7 65536 4096 cl7 32165 [
(32165,0x21a18ce264142f2cb0ed2368085a),(32175,0x21918c726314282ca0ecd3670856),(32185,0x21918bf26214222ca0ec73660853),(32195,0x21918b7262141b2c90ec23640850),
(32205,0x21818b026214142c80ebd364084c),(32215,0x21818a8261140e2c80eb73630849),(32225,0x21718a026014072c70eb23610846),(32235,0x216189925f14012c60ead3610842),
(32245,0x216189125f13fa2c50ea835f083f),(32255,0x215188a25f13f32c50ea235e083c),(32265,0x215188225e13ed2c40e9d35e0838),(32275,0x215187a25e13e62c30e9835c0835),
(32285,0x214187325d13e02c20e9335b0832),(32295,0x214186b25d13d92c20e8d35b082e),(32305,0x213186425c13d22c10e88359082b),(32315,0x213185c25b13cc2c00e833580828),
(32325,0x212185525b13c52bf0e7e3560825),(32335,0x213184d25a13bf2bf0e783560821),(32345,0x213184525a13b82be0e73355081e)] = true := by
  decide +kernel

private def c7_218 : run g7 7 65536 4096 cl7 32355 [
(32355,0x212183e25913b22bd0e6e353081b),(32365,0x212183625913ab2bc0e693520818),(32375,0x211182f25813a52bb0e643520814),(32385,0x2111827258139e2ba0e5f3500811),
(32395,0x210182025713982bb0e5934f080e),(32405,0x210181825713912ba0e5434e080b),(32415,0x20f1811256138b2b90e4f34e0807),(32425,0x20f180925613842b80e4a34c0804),
(32435,0x20e1802255137e2b70e4534b0801),(32445,0x20e17fb25513772b60e4034a07fe),(32455,0x20e17f325413712b60e3a34807fb),(32465,0x20d17ec254136a2b50e3534807f7),
(32475,0x20d17e425313642b50e3034707f4),(32485,0x20c17dd252135e2b40e2b34607f1),(32495,0x20c17d525213572b30e2634407ee),(32505,0x20b17ce25113512b20e2134307eb),
(32515,0x20b17c7251134a2b10e1c34307e7),(32525,0x20b17bf25013442b10e1734207e4),(32535,0x20a17b824f133e2b00e1234107e1),(32545,0x20a17b024f13372af0e0d33f07de)] = true := by
  decide +kernel

private def c7_219 : run g7 7 65536 4096 cl7 32555 [
(32555,0x20917a924e13312ae0e0833e07db),(32565,0x20917a224f132a2ae0e0333d07d8),(32575,0x209179a24e13242ae0dfd33d07d4),(32585,0x208179324d131e2ad0df833c07d1),
(32595,0x207178c24d13172ac0df333a07ce),(32605,0x208178424c13112ac0dee33907cb),(32615,0x207177d24b130b2ab0de933807c8),(32625,0x206177624b13042aa0de433707c5),
(32635,0x206176e24a12fe2a90ddf33607c2),(32645,0x206176724a12f82a90dda33607be),(32655,0x205176024a12f12a80dd533407bb),(32665,0x205175824912eb2a70dd033307b8),
(32675,0x205175124812e52a70dcb33207b5),(32685,0x204174a24812de2a60dc633107b2),(32695,0x203174324812d82a50dc133007af),(32705,0x203173b24712d22a50dbc32f07ac),
(32715,0x203173424612cc2a30db832e07a9),(32725,0x202172d24612c52a20db332d07a6),(32735,0x201172624512bf2a20dae32b07a3),(32745,0x202171e24512b92a10da932a07a0)] = true := by
  decide +kernel

private def c7_220 : run g7 7 65536 4096 cl7 32755 [
(32755,0x201171724412b32a00da4329079d),(32765,0x201171024412ac2a00d9f328079a),(32775,0x200170924312a629f0d9a3280796),(32785,0x200170124312a029e0d953270793),
(32795,0x20016fa242129a29e0d903260790),(32805,0x1ff16f3241129429d0d8b325078d),(32815,0x1ff16ec241128d29d0d86324078a),(32825,0x1fe16e5241128729c0d813230787),
(32835,0x1fd16de240128129a0d7d3220784),(32845,0x1fe16d623f127b29a0d783210781),(32855,0x1fd16cf23f12752990d73320077e),(32865,0x1fd16c823f126e2990d6e31f077b),
(32875,0x1fc16c123e12682980d6931e0778),(32885,0x1fc16ba23e12622980d6431d0775),(32895,0x1fb16b323d125c2970d5f31c0772),(32905,0x1fb16ac23c12562960d5b31b076f),
(32915,0x1fb16a423c12502950d5631a076c),(32925,0x1fa169d23b124a2950d513190769),(32935,0x1fa169623a12442940d4c3180766),(32945,0x1f9168f23b123d2940d473170763),
(32955,0x1f9168823a12372920d433160760)] = true := by
  decide +kernel

private def c7_221 : run g7 7 65536 4096 cl7 32965 [
(32965,0x1f9168123a12312920d3e315075d),(32975,0x1f8167a239122b2910d39313075b),(32985,0x1f8167323812252910d343120758),(32995,0x1f7166c238121f2900d2f3110755),
(33005,0x1f71665237121928f0d2b3100752),(33015,0x1f6165e237121328e0d2630f074f),(33025,0x1f61657236120d28e0d2130e074c),(33035,0x1f51650235120728d0d1c30d0749),
(33045,0x1f51649235120128c0d1830c0746),(33055,0x1f5164223411fb28b0d1330b0743),(33065,0x1f4163b23411f528b0d0e30a0740),(33075,0x1f4163423311ef28b0d09309073d),
(33085,0x1f3162d23311e92890d05309073a),(33095,0x1f3162623211e32890d003080737),(33105,0x1f3161f23211dd2880cfb3060735),(33115,0x1f2161823111d72870cf73050732),
(33125,0x1f2161123111d12870cf2304072f),(33135,0x1f1160a23011cb2860ced303072c),(33145,0x1f1160323011c52850ce93020729),(33155,0x1f115fc22f11bf2850ce43010726),
(33165,0x1f015f522f11b92840cdf3010723)] = true := by
  decide +kernel

private def c7_222 : run g7 7 65536 4096 cl7 33175 [
(33175,0x1f015ee22e11b32830cdb3000720),(33185,0x1f015e722e11ad2830cd62fe071e),(33195,0x1f015e022e11a72820cd12fd071b),(33205,0x1ee15da22d11a12810ccd2fc0718),
(33215,0x1ee15d322d119b2810cc82fb0715),(33225,0x1ee15cc22b11962800cc32fb0712),(33235,0x1ed15c522b119027f0cbf2fa070f),(33245,0x1ed15be22a118a27f0cba2f8070d),
(33255,0x1ed15b722a118427d0cb62f7070a),(33265,0x1ed15b022a117e27d0cb12f60707),(33275,0x1eb15aa229117827d0cac2f60704),(33285,0x1eb15a3229117227b0ca82f50701),
(33295,0x1eb159c228116c27b0ca32f306ff),(33305,0x1eb1595227116727a0c9f2f206fc),(33315,0x1ea158e227116127a0c9a2f206f9),(33325,0x1ea1587226115b2790c952f106f6),
(33335,0x1e9158122611552780c912f006f3),(33345,0x1e9157a226114f2780c8c2ee06f1),(33355,0x1e9157322511492770c882ee06ee),(33365,0x1e8156c22411442770c832ed06eb),
(33375,0x1e71566224113e2750c7f2ec06e8)] = true := by
  decide +kernel

private def c7_223 : run g7 7 65536 4096 cl7 33385 [
(33385,0x1e7155f22311382750c7a2eb06e5),(33395,0x1e7155822311322740c762ea06e3),(33405,0x1e71551223112c2740c712e906e0),(33415,0x1e6154b22211272730c6d2e806dd),
(33425,0x1e5154422111212720c682e706da),(33435,0x1e5153d221111b2710c642e606d8),(33445,0x1e5153622111152710c5f2e506d5),(33455,0x1e4153022011102700c5b2e406d2),
(33465,0x1e4152921f110a2700c562e306d0),(33475,0x1e4152221f110426f0c522e206cd),(33485,0x1e3151c21f10fe26e0c4d2e106ca),(33495,0x1e3151521e10f926d0c492e106c7),
(33505,0x1e3150e21d10f326d0c442df06c5),(33515,0x1e1150821d10ed26c0c402de06c2),(33525,0x1e1150121c10e826c0c3b2de06bf),(33535,0x1e114fa21c10e226b0c372dc06bd),
(33545,0x1e014f421c10dc26a0c332db06ba),(33555,0x1e014ed21a10d726a0c2e2db06b7),(33565,0x1e014e621a10d12680c2a2d906b5),(33575,0x1df14e021a10cb2680c252d806b2),
(33585,0x1df14d921910c62670c212d806af),(33595,0x1df14d221910c02670c1c2d706ac)] = true := by
  decide +kernel

private def c7_224 : run g7 7 65536 4096 cl7 33605 [
(33605,0x1de14cc21810ba2660c182d606aa),(33615,0x1de14c521710b52650c142d506a7),(33625,0x1dd14bf21710af2650c0f2d306a5),(33635,0x1dd14b821710a92640c0b2d306a2),
(33645,0x1dd14b121610a42630c072d2069f),(33655,0x1dc14ab216109e2630c022d1069d),(33665,0x1dc14a421510992620bfe2d0069a),(33675,0x1db149e21510932620bf92d00697),
(33685,0x1db1497215108d2610bf52ce0695),(33695,0x1da149121310882600bf12cd0692),(33705,0x1da148a21310822600bec2cd068f),(33715,0x1d91484212107d25f0be82cb068d),
(33725,0x1da147d212107725e0be42cb068a),(33735,0x1d91477211107225e0bdf2c90688),(33745,0x1d91470211106c25d0bdb2c90685),(33755,0x1d8146a211106625c0bd72c80682),
(33765,0x1d81463210106125b0bd32c70680),(33775,0x1d7145d210105b25b0bce2c6067d),(33785,0x1d7145620f105625a0bca2c5067b),(33795,0x1d6145020f10502590bc62c40678),
(33805,0x1d6144920e104b2590bc12c40675),(33815,0x1d6144320e10452580bbd2c20673)] = true := by
  decide +kernel

private def c7_225 : run g7 7 65536 4096 cl7 33825 [
(33825,0x1d6143c20d10402570bb92c20670),(33835,0x1d5143620d103a2570bb52c0066e),(33845,0x1d5142f20c10352570bb02c0066b),(33855,0x1d4142920c102f2560bac2be0669),
(33865,0x1d3142320b102a2550ba82be0666),(33875,0x1d4141c20b10242540ba42bd0663),(33885,0x1d3141620a101f2540b9f2bc0661),(33895,0x1d3140f209101a2530b9b2bb065e),
(33905,0x1d2140920910142520b972ba065c),(33915,0x1d11403208100f2510b932b90659),(33925,0x1d213fc20810092510b8f2b80657),(33935,0x1d113f620710042510b8a2b80654),
(33945,0x1d113ef2070ffe2500b862b60652),(33955,0x1d013e92070ff924f0b822b6064f),(33965,0x1cf13e32060ff424e0b7e2b4064d),(33975,0x1d013dc2060fee24d0b7a2b4064a),
(33985,0x1cf13d62050fe924e0b752b20648),(33995,0x1ce13d02050fe324d0b712b20645),(34005,0x1cf13c92040fde24c0b6d2b10643),(34015,0x1ce13c32030fd924b0b692b00640),
(34025,0x1cd13bd2030fd324a0b652af063e),(34035,0x1cd13b62020fce2490b612ae063b),(34045,0x1cd13b02020fc92490b5d2ad0639)] = true := by
  decide +kernel

private def c7_226 : run g7 7 65536 4096 cl7 34055 [
(34055,0x1cc13aa2020fc32490b582ad0636),(34065,0x1cb13a42010fbe2480b542ab0634),(34075,0x1cc139d2000fb92470b502ab0631),(34085,0x1cb13972000fb32470b4c2aa062f),
(34095,0x1ca13911ff0fae2460b482a9062c),(34105,0x1ca138b1ff0fa92450b442a8062a),(34115,0x1ca13841ff0fa32440b402a80627),(34125,0x1c9137e1fe0f9e2440b3c2a60625),
(34135,0x1c913781fd0f992430b382a50623),(34145,0x1c813721fe0f932420b342a50620),(34155,0x1c9136b1fd0f8e2420b2f2a3061e),(34165,0x1c813651fc0f892420b2b2a3061b),
(34175,0x1c7135f1fb0f842410b272a20619),(34185,0x1c713591fb0f7e2400b232a10616),(34195,0x1c613531fb0f792400b1f2a00614),(34205,0x1c7134c1fa0f7423f0b1b29f0612),
(34215,0x1c613461f90f6f23e0b1729e060f),(34225,0x1c513401f90f6923e0b1329d060d),(34235,0x1c5133a1f90f6423d0b0f29d060a),(34245,0x1c413341f80f5f23c0b0b29b0608),
(34255,0x1c4132e1f70f5a23c0b0729a0606),(34265,0x1c413271f70f5523b0b0329a0603),(34275,0x1c413211f70f4f23a0aff2990601)] = true := by
  decide +kernel

private def c7_227 : run g7 7 65536 4096 cl7 34285 [
(34285,0x1c3131b1f60f4a23a0afb29805fe),(34295,0x1c313151f60f452390af729705fc),(34305,0x1c2130f1f50f402380af329605fa),(34315,0x1c213091f40f3b2380aef29605f7),
(34325,0x1c113031f50f352370aeb29405f5),(34335,0x1c112fd1f40f302370ae729305f3),(34345,0x1c012f71f30f2b2360ae329305f0),(34355,0x1c112f01f30f262350adf29205ee),
(34365,0x1c012ea1f20f212350adb29205eb),(34375,0x1c012e41f10f1c2340ad729005e9),(34385,0x1bf12de1f10f172340ad328f05e7),(34395,0x1bf12d81f10f112330acf28f05e4),
(34405,0x1be12d21f10f0c2330acb28e05e2),(34415,0x1be12cc1f00f072320ac728c05e0),(34425,0x1bd12c61ef0f022300ac428c05dd),(34435,0x1bd12c01ef0efd2300ac028b05db),
(34445,0x1bd12ba1ee0ef822f0abc28a05d9),(34455,0x1bc12b41ee0ef322f0ab828a05d6),(34465,0x1bc12ae1ed0eee22e0ab428905d4),(34475,0x1bb12a81ec0ee922e0ab028705d2),
(34485,0x1bb12a21ec0ee422d0aac28705cf),(34495,0x1bb129c1ec0ede22d0aa828605cd),(34505,0x1ba12961ec0ed922c0aa428505cb),(34515,0x1ba12901eb0ed422b0aa128405c9)] = true := by
  decide +kernel

private def c7_228 : run g7 7 65536 4096 cl7 34525 [
(34525,0x1ba128a1eb0ecf22a0a9d28405c6),(34535,0x1b912841ea0eca22a0a9928205c4),(34545,0x1b9127e1ea0ec52290a9528105c2),(34555,0x1b812781e90ec02290a9128105bf),
(34565,0x1b812721e90ebb2280a8d28005bd),(34575,0x1b8126c1e80eb62280a8927f05bb),(34585,0x1b712661e80eb12260a8627e05b9),(34595,0x1b612611e70eac2260a8227e05b6),
(34605,0x1b6125b1e70ea72250a7e27d05b4),(34615,0x1b612551e60ea22250a7a27c05b2),(34625,0x1b5124f1e60e9d2250a7627a05b0),(34635,0x1b512491e50e982240a7227a05ad),
(34645,0x1b512431e50e932230a6f27905ab),(34655,0x1b4123d1e40e8e2220a6b27805a9),(34665,0x1b412371e40e892220a6727705a7),(34675,0x1b412311e40e842220a6327705a4),
(34685,0x1b3122c1e20e802210a5f27605a2),(34695,0x1b212261e20e7b2200a5c27505a0),(34705,0x1b212201e10e7621f0a58274059e),(34715,0x1b2121a1e10e7121f0a54274059b),
(34725,0x1b212141e00e6c21f0a502730599),(34735,0x1b1120e1e00e6721d0a4d2720597),(34745,0x1b012091e00e6221d0a492710595),(34755,0x1b012031df0e5d21c0a452700593)] = true := by
  decide +kernel

private def c7_229 : run g7 7 65536 4096 cl7 34765 [
(34765,0x1b011fd1df0e5821c0a412700590),(34775,0x1b011f71df0e5321b0a3e26f058e),(34785,0x1af11f11de0e4e21a0a3a26e058c),(34795,0x1ae11ec1dd0e4a21a0a3626c058a),
(34805,0x1ae11e61dd0e452190a3326b0588),(34815,0x1ae11e01dc0e402180a2f26b0585),(34825,0x1ae11da1dc0e3b2180a2b26a0583),(34835,0x1ae11d41db0e362180a272690581),
(34845,0x1ad11cf1db0e312170a24268057f),(34855,0x1ac11c91db0e2c2160a20267057d),(34865,0x1ac11c31da0e282160a1c267057a),(34875,0x1ac11bd1d90e232150a192670578),
(34885,0x1ab11b81d90e1e2140a152660576),(34895,0x1ab11b21d90e192140a112650574),(34905,0x1ab11ac1d80e142130a0e2640572),(34915,0x1aa11a71d70e102130a0a2630570),
(34925,0x1aa11a11d70e0b2120a06262056e),(34935,0x1aa119b1d70e062110a03262056b),(34945,0x1a911951d60e0121109ff2610569),(34955,0x1a811901d60dfc21109fb2600567),
(34965,0x1a8118a1d50df820f09f825f0565),(34975,0x1a811841d50df320f09f425e0563),(34985,0x1a7117f1d40dee20f09f025d0561),(34995,0x1a711791d40de920e09ed25c055f),
(35005,0x1a711731d30de520d09e925b055d)] = true := by
  decide +kernel

private def c7_230 : run g7 7 65536 4096 cl7 35015 [
(35015,0x1a6116e1d30de020c09e625b055a),(35025,0x1a611681d20ddb20c09e225a0558),(35035,0x1a511631d20dd620c09de2590556),(35045,0x1a5115d1d10dd220b09db2580554),
(35055,0x1a511571d10dcd20a09d72580552),(35065,0x1a411521d10dc820909d42570550),(35075,0x1a4114c1d00dc320909d0256054e),(35085,0x1a311471cf0dbf20809cd255054c),
(35095,0x1a311411cf0dba20809c9254054a),(35105,0x1a3113b1cf0db520809c52540547),(35115,0x1a211361ce0db120609c22530545),(35125,0x1a211301ce0dac20609be2520543),
(35135,0x1a1112b1ce0da720509bb2520541),(35145,0x1a111251cc0da320509b7251053f),(35155,0x1a011201cc0d9e20409b4250053d),(35165,0x1a0111a1cc0d9920409b024f053b),
(35175,0x1a111141cb0d9520309ad24e0539),(35185,0x1a0110f1cb0d9020209a924d0537),(35195,0x1a011091cb0d8b20109a624c0535),(35205,0x19f11041ca0d8720109a224c0533),
(35215,0x19f10fe1ca0d82200099f24b0531),(35225,0x19e10f91c90d7e200099b24a052f),(35235,0x19e10f31c80d791ff0998249052d),(35245,0x19d10ee1c80d741ff0994248052b),
(35255,0x19d10e81c70d701fe09912470529),(35265,0x19c10e31c70d6b1fe098d2470527)] = true := by
  decide +kernel

private def c7_231 : run g7 7 65536 4096 cl7 35275 [
(35275,0x19d10dd1c60d671fd098a2460525),(35285,0x19c10d81c60d621fd09862450523),(35295,0x19c10d21c60d5d1fc09832440521),(35305,0x19b10cd1c50d591fb097f243051f),
(35315,0x19a10c81c50d541fa097c244051c),(35325,0x19a10c21c40d501fa0978243051a),(35335,0x19a10bd1c40d4b1f909752420518),(35345,0x19a10b71c30d471f909712410516),
(35355,0x19910b21c30d421f8096e2410514),(35365,0x19910ac1c20d3e1f7096b2400512),(35375,0x19810a71c20d391f7096723f0510),(35385,0x19810a21c10d351f6096423e050e),
(35395,0x198109c1c10d301f6096023d050d),(35405,0x19710971c00d2c1f5095d23c050b),(35415,0x19710911c00d271f5095923b0509),(35425,0x197108c1bf0d231f4095623a0507),
(35435,0x19610871bf0d1e1f3095323a0505),(35445,0x19610811be0d1a1f3094f2390503),(35455,0x195107c1be0d151f2094c2380501),(35465,0x19510771bd0d111f2094823704ff),
(35475,0x19510711bd0d0c1f1094523704fd),(35485,0x194106c1bc0d081f1094223604fb),(35495,0x19310671bd0d031f1093e23504f9),(35505,0x19410611bc0cff1f0093b23504f7),
(35515,0x193105c1bc0cfa1ef093823404f5),(35525,0x19210571bb0cf61ef093423304f3)] = true := by
  decide +kernel

private def c7_232 : run g7 7 65536 4096 cl7 35535 [
(35535,0x19310511bb0cf11ee093123204f1),(35545,0x192104c1ba0ced1ed092e23204ef),(35555,0x19110471b90ce91ed092a23104ed),(35565,0x19210411b90ce41ec092723004eb),
(35575,0x191103c1b80ce01eb092423004e9),(35585,0x19010371b90cdb1eb092022f04e7),(35595,0x19010321b80cd71ea091d22e04e5),(35605,0x190102c1b80cd21e9091a22d04e4),
(35615,0x18f10271b70cce1ea091622c04e2),(35625,0x18f10221b60cca1e9091322b04e0),(35635,0x18f101c1b60cc51e8091022b04de),(35645,0x18e10171b50cc11e8090c22a04dc),
(35655,0x18e10121b50cbd1e7090922904da),(35665,0x18d100d1b50cb81e6090622904d8),(35675,0x18d10081b40cb41e6090222804d6),(35685,0x18d10021b30cb01e608ff22704d4),
(35695,0x18c0ffd1b30cab1e508fc22704d2),(35705,0x18c0ff81b30ca71e408f922604d0),(35715,0x18b0ff31b30ca21e408f522504cf),(35725,0x18b0fee1b20c9e1e308f222404cd),
(35735,0x18b0fe81b10c9a1e208ef22304cb),(35745,0x18b0fe31b10c961e208ec22304c9),(35755,0x18a0fde1b10c911e208e822204c7),(35765,0x1890fd91b00c8d1e108e522204c5),
(35775,0x1890fd41af0c891e008e222104c3),(35785,0x1890fce1af0c841df08df22004c1),(35795,0x1890fc91af0c801e008db21f04c0)] = true := by
  decide +kernel

private def c7_233 : run g7 7 65536 4096 cl7 35805 [
(35805,0x1880fc41ae0c7c1df08d821e04be),(35815,0x1880fbf1ae0c771de08d521e04bc),(35825,0x1870fba1ae0c731dd08d221d04ba),(35835,0x1870fb51ad0c6f1dd08cf21c04b8),
(35845,0x1860fb01ac0c6b1dd08cb21c04b6),(35855,0x1860fab1ac0c661dc08c821a04b5),(35865,0x1860fa51ac0c621db08c521a04b3),(35875,0x1860fa01ab0c5e1da08c221904b1),
(35885,0x1850f9b1aa0c5a1da08bf21904af),(35895,0x1850f961ab0c551da08bb21804ad),(35905,0x1840f911aa0c511d908b821704ab),(35915,0x1840f8c1a90c4d1d908b521604aa),
(35925,0x1840f871a90c491d808b221504a8),(35935,0x1830f821a80c451d708af21504a6),(35945,0x1830f7d1a80c401d608ac21404a4),(35955,0x1820f781a80c3c1d708a821404a2),
(35965,0x1820f731a70c381d608a521304a0),(35975,0x1810f6e1a60c341d508a2212049f),(35985,0x1810f691a60c301d5089f211049d),(35995,0x1810f641a60c2b1d4089c211049b),
(36005,0x1800f5f1a60c271d308992100499),(36015,0x1800f5a1a50c231d308962100497),(36025,0x1800f551a40c1f1d2089320e0496),(36035,0x17f0f501a40c1b1d2088f20e0494),
(36045,0x17f0f4b1a30c171d2088c20d0492),(36055,0x17e0f461a40c121d1088920d0490),(36065,0x17e0f411a30c0e1d0088620b048f),(36075,0x17e0f3c1a20c0a1d0088320b048d)] = true := by
  decide +kernel

private def c7_234 : run g7 7 65536 4096 cl7 36085 [
(36085,0x17d0f371a20c061cf088020a048b),(36095,0x17d0f321a10c021ce087d20a0489),(36105,0x17d0f2d1a10bfe1ce087a2090487),(36115,0x17c0f281a00bfa1cd08772080486),
(36125,0x17c0f231a00bf61cc08742070484),(36135,0x17c0f1e1a00bf11cd08702070482),(36145,0x17b0f1919f0bed1cc086d2070480),(36155,0x17b0f1419f0be91cc086a205047f),
(36165,0x17b0f0f19e0be51cb0867205047d),(36175,0x17b0f0a19e0be11ca0864204047b),(36185,0x17a0f0519d0bdd1ca08612040479),(36195,0x17a0f0019d0bd91c9085e2020478),
(36205,0x17a0efb19c0bd51c9085b2020476),(36215,0x1790ef619c0bd11c808582010474),(36225,0x1780ef219b0bcd1c808552010472),(36235,0x1780eed19b0bc91c708522000471),
(36245,0x1780ee819a0bc51c6084f1ff046f),(36255,0x1770ee319a0bc11c6084c1ff046d),(36265,0x1770ede1990bbd1c508491fd046c),(36275,0x1770ed91990bb91c508461fd046a),
(36285,0x1770ed41990bb51c408431fd0468),(36295,0x1770ecf1990bb01c408401fc0466),(36305,0x1750ecb1990bac1c3083d1fb0465),(36315,0x1750ec61980ba81c3083a1fa0463),
(36325,0x1750ec11980ba41c208371fa0461),(36335,0x1750ebc1970ba01c208341f90460),(36345,0x1750eb71970b9c1c108311f8045e),(36355,0x1740eb21960b981c1082e1f8045c),
(36365,0x1730eae1950b951c0082b1f7045a)] = true := by
  decide +kernel

private def c7_235 : run g7 7 65536 4096 cl7 36375 [
(36375,0x1730ea91950b911c008281f60459),(36385,0x1730ea41940b8d1bf08251f60457),(36395,0x1730e9f1940b891bf08221f50455),(36405,0x1730e9a1930b851be081f1f40454),
(36415,0x1710e961930b811be081c1f40452),(36425,0x1710e911930b7d1bd08191f30450),(36435,0x1710e8c1920b791bd08161f2044f),(36445,0x1710e871920b751bc08131f2044d),
(36455,0x1700e831920b711bb08111f1044b),(36465,0x1700e7e1910b6d1ba080e1f0044a),(36475,0x1700e791910b691ba080b1f00448),(36485,0x1700e741900b651b908081ef0446),
(36495,0x16e0e701900b611b908051ee0445),(36505,0x16e0e6b1900b5d1b808021ee0443),(36515,0x16e0e6618f0b591b807ff1ed0441),(36525,0x16e0e6118e0b561b807fc1ec0440),
(36535,0x16d0e5d18e0b521b707f91ec043e),(36545,0x16d0e5818d0b4e1b707f61eb043c),(36555,0x16d0e5318d0b4a1b607f31ea043b),(36565,0x16c0e4f18d0b461b507f11ea0439),
(36575,0x16c0e4a18d0b421b507ee1e80438),(36585,0x16c0e4518c0b3e1b407eb1e80436),(36595,0x16b0e4118c0b3a1b407e81e80434),(36605,0x16b0e3c18b0b371b307e51e70433),
(36615,0x16b0e3718a0b331b307e21e60431),(36625,0x16a0e3318a0b2f1b307df1e6042f),(36635,0x16a0e2e18a0b2b1b207dc1e5042e),(36645,0x16a0e2918a0b271b107da1e5042c),
(36655,0x1690e251890b231b107d71e3042b),(36665,0x1690e201890b1f1b007d41e30429)] = true := by
  decide +kernel

private def c7_236 : run g7 7 65536 4096 cl7 36675 [
(36675,0x1690e1b1880b1c1b007d11e30427),(36685,0x1680e171880b181af07ce1e10426),(36695,0x1680e121870b141af07cb1e10424),(36705,0x1670e0e1870b101ae07c91e00423),
(36715,0x1670e091870b0c1ad07c61e00421),(36725,0x1670e041860b091ad07c31df041f),(36735,0x1660e001860b051ad07c01de041e),(36745,0x1660dfb1850b011ac07bd1de041c),
(36755,0x1650df71850afd1ab07bb1dd041b),(36765,0x1650df21850af91ab07b81dd0419),(36775,0x1650ded1840af61ab07b51dc0417),(36785,0x1640de91840af21aa07b21db0416),
(36795,0x1640de41830aee1aa07af1db0414),(36805,0x1630de01830aea1a907ad1da0413),(36815,0x1640ddb1820ae71a807aa1d90411),(36825,0x1630dd71820ae31a807a71d80410),
(36835,0x1630dd21820adf1a807a41d8040e),(36845,0x1620dce1820adb1a707a11d8040c),(36855,0x1620dc91800ad81a6079f1d7040b),(36865,0x1620dc41800ad41a6079c1d60409),
(36875,0x1610dc01800ad01a607991d50408),(36885,0x1610dbb17f0acd1a507961d50406),(36895,0x1610db717f0ac91a407941d40405),(36905,0x1610db217f0ac51a407911d40403),
(36915,0x1600dae17f0ac11a4078e1d20402),(36925,0x1600da917e0abe1a3078b1d20400),(36935,0x15f0da517d0aba1a207891d203fe),(36945,0x15f0da017d0ab61a207861d103fd),
(36955,0x15e0d9c17c0ab31a207831d103fb),(36965,0x15f0d9717c0aaf1a107811d003fa)] = true := by
  decide +kernel

private def c7_237 : run g7 7 65536 4096 cl7 36975 [
(36975,0x15e0d9317c0aab1a0077e1cf03f8),(36985,0x15d0d8f17b0aa81a0077b1ce03f7),(36995,0x15d0d8a17b0aa41a007781ce03f5),(37005,0x15c0d8617b0aa019f07761cd03f4),
(37015,0x15d0d8117a0a9d19e07731cd03f2),(37025,0x15c0d7d17a0a9919e07701cc03f1),(37035,0x15c0d7817a0a9519d076e1cc03ef),(37045,0x15b0d741790a9219d076b1ca03ee),
(37055,0x15b0d701790a8e19d07681ca03ec),(37065,0x15b0d6b1770a8b19c07661c903eb),(37075,0x15a0d671770a8719b07631c903e9),(37085,0x15a0d621770a8319b07601c803e8),
(37095,0x1590d5e1760a8019a075e1c803e6),(37105,0x15a0d591760a7c19a075b1c703e5),(37115,0x1590d551760a7819a07581c703e3),(37125,0x1580d511750a7519907561c603e2),
(37135,0x1590d4c1750a7119807531c503e0),(37145,0x1580d481740a6e19807501c403df),(37155,0x1570d441740a6a197074e1c403dd),(37165,0x1570d3f1730a67197074b1c303dc),
(37175,0x1570d3b1730a6319707481c303da),(37185,0x1560d371730a5f19607461c203d9),(37195,0x1560d321720a5c19607431c203d7),(37205,0x1560d2e1720a5819607401c103d6),
(37215,0x1550d2a1720a55194073e1c103d4),(37225,0x1550d251720a51194073b1c003d3),(37235,0x1550d211710a4e19307391c003d1),(37245,0x1540d1d1710a4a19307361be03d0),
(37255,0x1540d181700a4719307331be03ce),(37265,0x1540d141700a4319207311bd03cd),(37275,0x1530d101700a3f192072e1bd03cb)] = true := by
  decide +kernel

private def c7_238 : run g7 7 65536 4096 cl7 37285 [
(37285,0x1530d0b16f0a3c191072c1bc03ca),(37295,0x1530d0716f0a3819107291bb03c9),(37305,0x1520d0316e0a3519107261bb03c7),(37315,0x1530cfe16e0a3119007241ba03c6),
(37325,0x1520cfa16d0a2e18f07211ba03c4),(37335,0x1510cf616d0a2a18e071f1b903c3),(37345,0x1510cf216d0a2718e071c1b903c1),(37355,0x1510ced16d0a2318d071a1b803c0),
(37365,0x1500ce916c0a2018d07171b803be),(37375,0x1500ce516c0a1c18d07141b703bd),(37385,0x14f0ce116b0a1918c07121b603bc),(37395,0x1500cdc16a0a1618c070f1b603ba),
(37405,0x14f0cd816a0a1218b070d1b503b9),(37415,0x14f0cd41690a0f18b070a1b503b7),(37425,0x14e0cd016a0a0b18a07081b403b6),(37435,0x14d0ccc1690a0818a07051b403b4),
(37445,0x14e0cc71690a0418907031b303b3),(37455,0x14d0cc31680a0118907001b203b2),(37465,0x14d0cbf16809fd18806fe1b203b0),(37475,0x14c0cbb16709fa18806fb1b103af),
(37485,0x14c0cb716709f718806f81b103ad),(37495,0x14c0cb216709f318706f61b003ac),(37505,0x14c0cae16609f018706f31af03ab),(37515,0x14b0caa16609ec18606f11af03a9),
(37525,0x14b0ca616509e918606ee1ae03a8),(37535,0x14a0ca216509e518506ec1ae03a6),(37545,0x14b0c9d16509e218506e91ad03a5),(37555,0x14a0c9916409df18406e71ac03a4),
(37565,0x14a0c9516409db18406e41ac03a2),(37575,0x1490c9116309d818306e21ab03a1),(37585,0x1490c8d16409d418306df1ab039f),(37595,0x1480c8916309d118206dd1aa039e)] = true := by
  decide +kernel

private def c7_239 : run g7 7 65536 4096 cl7 37605 [
(37605,0x1480c8516209ce18106db1a9039d),(37615,0x1470c8116209ca18206d81a9039b),(37625,0x1480c7c16109c718106d61a8039a),(37635,0x1470c7816109c418106d31a70399),
(37645,0x1470c7416109c018006d11a70397),(37655,0x1470c7016009bd18006ce1a60396),(37665,0x1460c6c16009ba17f06cc1a60394),(37675,0x1460c6816009b617f06c91a50393),
(37685,0x1450c6415f09b317e06c71a50392),(37695,0x1450c6015e09b017e06c41a50390),(37705,0x1450c5c15f09ac17d06c21a4038f),(37715,0x1440c5815e09a917c06c01a3038e),
(37725,0x1440c5415d09a617c06bd1a3038c),(37735,0x1440c4f15d09a217c06bb1a2038b),(37745,0x1440c4b15d099f17c06b81a1038a),(37755,0x1440c4715c099c17b06b61a10388),
(37765,0x1430c4315c099817b06b31a00387),(37775,0x1430c3f15c099517a06b119f0386),(37785,0x1420c3b15b099217906af19f0384),(37795,0x1420c3715a098f17906ac19e0383),
(37805,0x1420c3315b098b17806aa19e0382),(37815,0x1410c2f15a098817906a719e0380),(37825,0x1410c2b159098517806a519d037f),(37835,0x1410c2715a098117706a319c037e),
(37845,0x1400c23159097e17706a019c037c),(37855,0x1400c1f158097b176069e19b037b),(37865,0x1400c1b1580978176069b19a037a),(37875,0x13f0c171580974176069919a0378),
(37885,0x13f0c13158097117506971990377),(37895,0x13f0c0f157096e17506941990376),(37905,0x13e0c0b156096b17406921990374),(37915,0x13e0c07157096717306901980373),
(37925,0x13e0c031560964173068d1970372)] = true := by
  decide +kernel

private def c7_240 : run g7 7 65536 4096 cl7 37935 [
(37935,0x13e0bff1550961173068b1970370),(37945,0x13d0bfb155095e1720689196036f),(37955,0x13d0bf7154095b1720686195036e),(37965,0x13d0bf315509571710684196036c),
(37975,0x13b0bf015409541710681195036b),(37985,0x13b0bec1540951171067f194036a),(37995,0x13b0be8153094e170067d1930369),(38005,0x13b0be4152094b170067a1930367),
(38015,0x13a0be0153094716f06781920366),(38025,0x13a0bdc152094416e06761920365),(38035,0x13a0bd8152094116f06731920363),(38045,0x13a0bd4151093e16e06711910362),
(38055,0x13a0bd0151093b16d066f1900361),(38065,0x1390bcc151093716c066d18f0360),(38075,0x1390bc8150093416d066a18f035e),(38085,0x1380bc5150093116c066818f035d),
(38095,0x1380bc114f092e16b066618e035c),(38105,0x1370bbd14f092b16b066318e035a),(38115,0x1370bb914e092816b066118d0359),(38125,0x1370bb514e092516a065f18c0358),
(38135,0x1370bb114e092116a065c18c0357),(38145,0x1370bad14e091e169065a18c0355),(38155,0x1370ba914d091b169065818b0354),(38165,0x1350ba614d0918168065618a0353),
(38175,0x1350ba214c091516806531890352),(38185,0x1350b9e14c0912168065118a0350),(38195,0x1350b9a14b090f167064f189034f),(38205,0x1350b9614b090c166064d188034e),
(38215,0x1350b9214b0908167064a187034d),(38225,0x1340b8f14b09051660648187034b),(38235,0x1330b8b14a09021650646187034a),(38245,0x1330b8714a08ff16406441860349),
(38255,0x1330b8314a08fc16506411850348),(38265,0x1330b7f14908f9164063f1850346),(38275,0x1320b7c14908f6163063d1850345)] = true := by
  decide +kernel

private def c7_241 : run g7 7 65536 4096 cl7 38285 [
(38285,0x1320b7814808f3163063b1840344),(38295,0x1320b7414808f016306381830343),(38305,0x1320b7014708ed16206361830341),(38315,0x1310b6d14708ea16206341830340),
(38325,0x1300b6914608e71610632182033f),(38335,0x1300b6514608e4161062f181033e),(38345,0x1300b6114708e0161062d180033d),(38355,0x1300b5d14608dd160062b181033b),
(38365,0x12f0b5a14608da15f0629180033a),(38375,0x12f0b5614508d715f062717f0339),(38385,0x12f0b5214508d415f062417e0338),(38395,0x12e0b4f14508d115f062217f0336),
(38405,0x12e0b4b14408ce15e062017e0335),(38415,0x12e0b4714408cb15d061e17d0334),(38425,0x12e0b4314308c815d061c17d0333),(38435,0x12d0b4014308c515d061917c0332),
(38445,0x12d0b3c14308c215c061717c0330),(38455,0x12d0b3814208bf15c061517b032f),(38465,0x12c0b3514208bc15b061317b032e),(38475,0x12c0b3114208b915b061117a032d),
(38485,0x12c0b2d14108b615a060f179032c),(38495,0x12c0b2914108b315a060c17a032a),(38505,0x12b0b2614108b015a060a1790329),(38515,0x12b0b2214008ad15906081780328),
(38525,0x12b0b1e14008aa15906061770327),(38535,0x12a0b1b14008a715806041770326),(38545,0x12a0b1713f08a415806021760325),(38555,0x12a0b1313f08a115805ff1760323),
(38565,0x1290b1013f089e15705fd1760322),(38575,0x1290b0c13d089c15705fb1750321),(38585,0x1290b0813d089915605f91740320),(38595,0x1280b0513d089615605f7174031f),
(38605,0x1280b0113c089315505f5174031d),(38615,0x1270afe13c089015505f3173031c),(38625,0x1270afa13c088d15505f0173031b),(38635,0x1270af613c088a15505ee172031a)] = true := by
  decide +kernel

private def c7_242 : run g7 7 65536 4096 cl7 38645 [
(38645,0x1260af313b088715405ec1710319),(38655,0x1260aef13b088415305ea1710318),(38665,0x1250aec13b088115305e81710316),(38675,0x1260ae813a087e15205e61700315),
(38685,0x1260ae413a087b15205e41700314),(38695,0x1250ae113a087815105e216f0313),(38705,0x1250add13a087515105e016e0312),(38715,0x1240ada138087315105dd16e0311),
(38725,0x1240ad6138087015105db16d0310),(38735,0x1240ad2138086d15005d916d030e),(38745,0x1230acf138086a15005d716d030d),(38755,0x1230acb137086714f05d516c030c),
(38765,0x1230ac8137086414f05d316c030b),(38775,0x1230ac4137086114e05d116b030a),(38785,0x1220ac1137085e14e05cf16a0309),(38795,0x1220abd135085c14d05cd16a0308),
(38805,0x1220ab9135085914d05cb16a0306),(38815,0x1210ab6135085614c05c91690305),(38825,0x1210ab2135085314c05c71690304),(38835,0x1210aaf135085014c05c41680303),
(38845,0x1210aab134084d14c05c21680302),(38855,0x1200aa8134084a14b05c01670301),(38865,0x1200aa4133084814b05be1660300),(38875,0x11f0aa1133084514b05bc16602ff),
(38885,0x1200a9d133084214a05ba16602fd),(38895,0x11f0a9a133083f14a05b816602fc),(38905,0x11f0a96132083c14905b616502fb),(38915,0x11e0a93132083914905b416402fa),
(38925,0x11e0a8f131083714805b216402f9),(38935,0x11e0a8c131083414805b016302f8),(38945,0x11e0a88131083114705ae16302f7),(38955,0x11d0a85131082e14705ac16202f6),
(38965,0x11d0a81130082b14705aa16102f5),(38975,0x11c0a7e12f082914605a816202f3),(38985,0x11c0a7b12f082614605a616102f2),(38995,0x11c0a7712f082314505a416102f1),
(39005,0x11b0a7412f082014505a216002f0)] = true := by
  decide +kernel

private def c7_243 : run g7 7 65536 4096 cl7 39015 [
(39015,0x11b0a7012e081e14505a015f02ef),(39025,0x11b0a6d12e081b144059e15f02ee),(39035,0x11b0a6912e0818144059c15e02ed),(39045,0x11a0a6612d0815143059a15e02ec),
(39055,0x11a0a6212d0812143059815d02eb),(39065,0x11a0a5f12c0810143059615d02ea),(39075,0x1190a5c12c080d142059415d02e8),(39085,0x1190a5812c080a142059215d02e7),
(39095,0x1190a5512c0807141059015c02e6),(39105,0x1190a5112b0805141058e15b02e5),(39115,0x1180a4e12b0802141058c15b02e4),(39125,0x1180a4b12b07ff140058a15a02e3),
(39135,0x1180a4712b07fc140058815a02e2),(39145,0x1170a4412a07fa140058615902e1),(39155,0x1170a4012907f713f058415902e0),(39165,0x1170a3d12907f413f058215802df),
(39175,0x1160a3a12807f213e058015802de),(39185,0x1160a3612807ef13e057e15702dd),(39195,0x1160a3312807ec13e057c15702dc),(39205,0x1150a3012807e913d057a15602db),
(39215,0x1150a2c12707e713d057815702d9),(39225,0x1150a2912707e413d057615602d8),(39235,0x1150a2512707e113b057515602d7),(39245,0x1150a2212607df13b057315502d6),
(39255,0x1140a1f12607dc13b057115502d5),(39265,0x1140a1b12607d913a056f15402d4),(39275,0x1140a1812507d713a056d15302d3),(39285,0x1130a1512507d413a056b15302d2),
(39295,0x1130a1112507d113a056915202d1),(39305,0x1130a0e12407cf139056715202d0),(39315,0x1120a0b12407cc139056515102cf),(39325,0x1120a0812407c9139056315102ce),
(39335,0x1120a0412307c7138056115002cd),(39345,0x1110a0112307c4138055f15002cc),(39355,0x11109fe12307c1138055d14f02cb),(39365,0x11109fa12207bf136055c14f02ca),
(39375,0x11109f712207bc136055a14f02c9),(39385,0x11009f412207b9136055814e02c8),(39395,0x11009f012107b7136055614e02c7)] = true := by
  decide +kernel

private def c7_244 : run g7 7 65536 4096 cl7 39405 [
(39405,0x11009ed12107b4135055414d02c6),(39415,0x10f09ea12107b1135055214d02c5),(39425,0x10f09e712007af135055014c02c4),(39435,0x10f09e312007ac134054e14c02c3),
(39445,0x10f09e011f07aa134054c14c02c1),(39455,0x10e09dd11f07a7133054b14c02c0),(39465,0x10e09da11f07a4133054914b02bf),(39475,0x10e09d611e07a2132054714b02be),
(39485,0x10d09d311f079f132054514a02bd),(39495,0x10d09d011e079d132054314a02bc),(39505,0x10c09cd11e079a132054114902bb),(39515,0x10d09c911e0797131053f14902ba),
(39525,0x10c09c611d0795131053d14902b9),(39535,0x10c09c311d0792130053c14802b8),(39545,0x10b09c011c0790130053a14802b7),(39555,0x10b09bd11c078d130053814702b6),
(39565,0x10b09b911c078a12f053614702b5),(39575,0x10b09b611b078812f053414602b4),(39585,0x10a09b311b078512f053214602b3),(39595,0x10a09b011b078312e053114502b2),
(39605,0x10909ad11b078012d052f14502b1),(39615,0x10a09a911a077e12d052d14502b0),(39625,0x10a09a611a077b12d052b14402af),(39635,0x10909a3119077912d052914402ae),
(39645,0x10909a0119077612d052714302ad),(39655,0x108099d119077312b052614302ac),(39665,0x1090999118077112b052414202ab),(39675,0x1080996119076e12b052214202aa),
(39685,0x1080993118076c12b052014202a9),(39695,0x1070990118076912b051e14102a8),(39705,0x107098d117076712b051c14102a7),(39715,0x106098a1170764129051b13f02a7),
(39725,0x10609871160762129051913f02a6),(39735,0x1070983117075f129051713f02a5),(39745,0x1060980116075d129051513e02a4),(39755,0x106097d116075a129051313e02a3),
(39765,0x105097a1150758128051213d02a2),(39775,0x10509771150755127051013d02a1),(39785,0x10509741140753127050e13d02a0),(39795,0x10409711150750127050c13c029f)] = true := by
  decide +kernel

private def c7_245 : run g7 7 65536 4096 cl7 39805 [
(39805,0x104096e114074e126050b13c029e),(39815,0x104096a114074b126050913b029d),(39825,0x10409671130749126050713b029c),(39835,0x10409641130746125050513b029b),
(39845,0x10309611130744125050313a029a),(39855,0x103095e1130741124050213a0299),(39865,0x103095b112073f12405001390298),(39875,0x1020958112073c12404fe1390297),
(39885,0x1020955111073a12404fc1390296),(39895,0x1010952112073712304fb1380295),(39905,0x101094f111073512304f91380294),(39915,0x101094c110073312204f71380293),
(39925,0x1000949110073012204f51370292),(39935,0x1000946110072e12104f41370291),(39945,0x1000943110072b12104f21370290),(39955,0x100093f10f072912104f0136028f),
(39965,0x100093c10f072612104ee135028f),(39975,0x100093910f072412004ed134028e),(39985,0xff093610e072212004eb134028d),(39995,0xff093310e071f12004e9134028c)] = true := by
  decide +kernel

private theorem q7_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 11205 ≤ d) (hd : d < 12045) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 11625 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 11415 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 11275 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11205 + 10 * k := ⟨(d - 11205) / 10, by omega, by omega⟩
        exact run_sound _ 11205 k c7_0 hk
      · rcases Nat.lt_or_ge d 11345 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11275 + 10 * k := ⟨(d - 11275) / 10, by omega, by omega⟩
          exact run_sound _ 11275 k c7_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11345 + 10 * k := ⟨(d - 11345) / 10, by omega, by omega⟩
          exact run_sound _ 11345 k c7_2 hk
    · rcases Nat.lt_or_ge d 11485 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11415 + 10 * k := ⟨(d - 11415) / 10, by omega, by omega⟩
        exact run_sound _ 11415 k c7_3 hk
      · rcases Nat.lt_or_ge d 11555 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11485 + 10 * k := ⟨(d - 11485) / 10, by omega, by omega⟩
          exact run_sound _ 11485 k c7_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11555 + 10 * k := ⟨(d - 11555) / 10, by omega, by omega⟩
          exact run_sound _ 11555 k c7_5 hk
  · rcases Nat.lt_or_ge d 11835 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 11695 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11625 + 10 * k := ⟨(d - 11625) / 10, by omega, by omega⟩
        exact run_sound _ 11625 k c7_6 hk
      · rcases Nat.lt_or_ge d 11765 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11695 + 10 * k := ⟨(d - 11695) / 10, by omega, by omega⟩
          exact run_sound _ 11695 k c7_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11765 + 10 * k := ⟨(d - 11765) / 10, by omega, by omega⟩
          exact run_sound _ 11765 k c7_8 hk
    · rcases Nat.lt_or_ge d 11905 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11835 + 10 * k := ⟨(d - 11835) / 10, by omega, by omega⟩
        exact run_sound _ 11835 k c7_9 hk
      · rcases Nat.lt_or_ge d 11975 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11905 + 10 * k := ⟨(d - 11905) / 10, by omega, by omega⟩
          exact run_sound _ 11905 k c7_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 11975 + 10 * k := ⟨(d - 11975) / 10, by omega, by omega⟩
          exact run_sound _ 11975 k c7_11 hk

private theorem q7_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 12045 ≤ d) (hd : d < 12885) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 12465 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 12255 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 12115 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12045 + 10 * k := ⟨(d - 12045) / 10, by omega, by omega⟩
        exact run_sound _ 12045 k c7_12 hk
      · rcases Nat.lt_or_ge d 12185 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12115 + 10 * k := ⟨(d - 12115) / 10, by omega, by omega⟩
          exact run_sound _ 12115 k c7_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12185 + 10 * k := ⟨(d - 12185) / 10, by omega, by omega⟩
          exact run_sound _ 12185 k c7_14 hk
    · rcases Nat.lt_or_ge d 12325 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12255 + 10 * k := ⟨(d - 12255) / 10, by omega, by omega⟩
        exact run_sound _ 12255 k c7_15 hk
      · rcases Nat.lt_or_ge d 12395 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12325 + 10 * k := ⟨(d - 12325) / 10, by omega, by omega⟩
          exact run_sound _ 12325 k c7_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12395 + 10 * k := ⟨(d - 12395) / 10, by omega, by omega⟩
          exact run_sound _ 12395 k c7_17 hk
  · rcases Nat.lt_or_ge d 12675 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 12535 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12465 + 10 * k := ⟨(d - 12465) / 10, by omega, by omega⟩
        exact run_sound _ 12465 k c7_18 hk
      · rcases Nat.lt_or_ge d 12605 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12535 + 10 * k := ⟨(d - 12535) / 10, by omega, by omega⟩
          exact run_sound _ 12535 k c7_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12605 + 10 * k := ⟨(d - 12605) / 10, by omega, by omega⟩
          exact run_sound _ 12605 k c7_20 hk
    · rcases Nat.lt_or_ge d 12745 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12675 + 10 * k := ⟨(d - 12675) / 10, by omega, by omega⟩
        exact run_sound _ 12675 k c7_21 hk
      · rcases Nat.lt_or_ge d 12815 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12745 + 10 * k := ⟨(d - 12745) / 10, by omega, by omega⟩
          exact run_sound _ 12745 k c7_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12815 + 10 * k := ⟨(d - 12815) / 10, by omega, by omega⟩
          exact run_sound _ 12815 k c7_23 hk

private theorem q7_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 12885 ≤ d) (hd : d < 13725) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 13305 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 13095 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 12955 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12885 + 10 * k := ⟨(d - 12885) / 10, by omega, by omega⟩
        exact run_sound _ 12885 k c7_24 hk
      · rcases Nat.lt_or_ge d 13025 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 12955 + 10 * k := ⟨(d - 12955) / 10, by omega, by omega⟩
          exact run_sound _ 12955 k c7_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13025 + 10 * k := ⟨(d - 13025) / 10, by omega, by omega⟩
          exact run_sound _ 13025 k c7_26 hk
    · rcases Nat.lt_or_ge d 13165 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13095 + 10 * k := ⟨(d - 13095) / 10, by omega, by omega⟩
        exact run_sound _ 13095 k c7_27 hk
      · rcases Nat.lt_or_ge d 13235 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13165 + 10 * k := ⟨(d - 13165) / 10, by omega, by omega⟩
          exact run_sound _ 13165 k c7_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13235 + 10 * k := ⟨(d - 13235) / 10, by omega, by omega⟩
          exact run_sound _ 13235 k c7_29 hk
  · rcases Nat.lt_or_ge d 13515 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 13375 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13305 + 10 * k := ⟨(d - 13305) / 10, by omega, by omega⟩
        exact run_sound _ 13305 k c7_30 hk
      · rcases Nat.lt_or_ge d 13445 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13375 + 10 * k := ⟨(d - 13375) / 10, by omega, by omega⟩
          exact run_sound _ 13375 k c7_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13445 + 10 * k := ⟨(d - 13445) / 10, by omega, by omega⟩
          exact run_sound _ 13445 k c7_32 hk
    · rcases Nat.lt_or_ge d 13585 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13515 + 10 * k := ⟨(d - 13515) / 10, by omega, by omega⟩
        exact run_sound _ 13515 k c7_33 hk
      · rcases Nat.lt_or_ge d 13655 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13585 + 10 * k := ⟨(d - 13585) / 10, by omega, by omega⟩
          exact run_sound _ 13585 k c7_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13655 + 10 * k := ⟨(d - 13655) / 10, by omega, by omega⟩
          exact run_sound _ 13655 k c7_35 hk

private theorem q7_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 13725 ≤ d) (hd : d < 14585) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 14145 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 13935 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 13795 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13725 + 10 * k := ⟨(d - 13725) / 10, by omega, by omega⟩
        exact run_sound _ 13725 k c7_36 hk
      · rcases Nat.lt_or_ge d 13865 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13795 + 10 * k := ⟨(d - 13795) / 10, by omega, by omega⟩
          exact run_sound _ 13795 k c7_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13865 + 10 * k := ⟨(d - 13865) / 10, by omega, by omega⟩
          exact run_sound _ 13865 k c7_38 hk
    · rcases Nat.lt_or_ge d 14005 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 13935 + 10 * k := ⟨(d - 13935) / 10, by omega, by omega⟩
        exact run_sound _ 13935 k c7_39 hk
      · rcases Nat.lt_or_ge d 14075 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14005 + 10 * k := ⟨(d - 14005) / 10, by omega, by omega⟩
          exact run_sound _ 14005 k c7_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14075 + 10 * k := ⟨(d - 14075) / 10, by omega, by omega⟩
          exact run_sound _ 14075 k c7_41 hk
  · rcases Nat.lt_or_ge d 14355 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 14215 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14145 + 10 * k := ⟨(d - 14145) / 10, by omega, by omega⟩
        exact run_sound _ 14145 k c7_42 hk
      · rcases Nat.lt_or_ge d 14285 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14215 + 10 * k := ⟨(d - 14215) / 10, by omega, by omega⟩
          exact run_sound _ 14215 k c7_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14285 + 10 * k := ⟨(d - 14285) / 10, by omega, by omega⟩
          exact run_sound _ 14285 k c7_44 hk
    · rcases Nat.lt_or_ge d 14425 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 14355 + 10 * k := ⟨(d - 14355) / 10, by omega, by omega⟩
        exact run_sound _ 14355 k c7_45 hk
      · rcases Nat.lt_or_ge d 14505 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14425 + 10 * k := ⟨(d - 14425) / 10, by omega, by omega⟩
          exact run_sound _ 14425 k c7_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14505 + 10 * k := ⟨(d - 14505) / 10, by omega, by omega⟩
          exact run_sound _ 14505 k c7_47 hk

private theorem q7_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 14585 ≤ d) (hd : d < 15545) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 15065 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 14825 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 14665 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14585 + 10 * k := ⟨(d - 14585) / 10, by omega, by omega⟩
        exact run_sound _ 14585 k c7_48 hk
      · rcases Nat.lt_or_ge d 14745 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14665 + 10 * k := ⟨(d - 14665) / 10, by omega, by omega⟩
          exact run_sound _ 14665 k c7_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14745 + 10 * k := ⟨(d - 14745) / 10, by omega, by omega⟩
          exact run_sound _ 14745 k c7_50 hk
    · rcases Nat.lt_or_ge d 14905 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14825 + 10 * k := ⟨(d - 14825) / 10, by omega, by omega⟩
        exact run_sound _ 14825 k c7_51 hk
      · rcases Nat.lt_or_ge d 14985 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14905 + 10 * k := ⟨(d - 14905) / 10, by omega, by omega⟩
          exact run_sound _ 14905 k c7_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 14985 + 10 * k := ⟨(d - 14985) / 10, by omega, by omega⟩
          exact run_sound _ 14985 k c7_53 hk
  · rcases Nat.lt_or_ge d 15305 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 15145 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15065 + 10 * k := ⟨(d - 15065) / 10, by omega, by omega⟩
        exact run_sound _ 15065 k c7_54 hk
      · rcases Nat.lt_or_ge d 15225 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15145 + 10 * k := ⟨(d - 15145) / 10, by omega, by omega⟩
          exact run_sound _ 15145 k c7_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15225 + 10 * k := ⟨(d - 15225) / 10, by omega, by omega⟩
          exact run_sound _ 15225 k c7_56 hk
    · rcases Nat.lt_or_ge d 15385 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15305 + 10 * k := ⟨(d - 15305) / 10, by omega, by omega⟩
        exact run_sound _ 15305 k c7_57 hk
      · rcases Nat.lt_or_ge d 15465 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15385 + 10 * k := ⟨(d - 15385) / 10, by omega, by omega⟩
          exact run_sound _ 15385 k c7_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15465 + 10 * k := ⟨(d - 15465) / 10, by omega, by omega⟩
          exact run_sound _ 15465 k c7_59 hk

private theorem q7_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 15545 ≤ d) (hd : d < 16505) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 16025 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 15785 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 15625 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15545 + 10 * k := ⟨(d - 15545) / 10, by omega, by omega⟩
        exact run_sound _ 15545 k c7_60 hk
      · rcases Nat.lt_or_ge d 15705 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15625 + 10 * k := ⟨(d - 15625) / 10, by omega, by omega⟩
          exact run_sound _ 15625 k c7_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15705 + 10 * k := ⟨(d - 15705) / 10, by omega, by omega⟩
          exact run_sound _ 15705 k c7_62 hk
    · rcases Nat.lt_or_ge d 15865 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15785 + 10 * k := ⟨(d - 15785) / 10, by omega, by omega⟩
        exact run_sound _ 15785 k c7_63 hk
      · rcases Nat.lt_or_ge d 15945 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15865 + 10 * k := ⟨(d - 15865) / 10, by omega, by omega⟩
          exact run_sound _ 15865 k c7_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 15945 + 10 * k := ⟨(d - 15945) / 10, by omega, by omega⟩
          exact run_sound _ 15945 k c7_65 hk
  · rcases Nat.lt_or_ge d 16265 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 16105 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16025 + 10 * k := ⟨(d - 16025) / 10, by omega, by omega⟩
        exact run_sound _ 16025 k c7_66 hk
      · rcases Nat.lt_or_ge d 16185 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16105 + 10 * k := ⟨(d - 16105) / 10, by omega, by omega⟩
          exact run_sound _ 16105 k c7_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16185 + 10 * k := ⟨(d - 16185) / 10, by omega, by omega⟩
          exact run_sound _ 16185 k c7_68 hk
    · rcases Nat.lt_or_ge d 16345 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16265 + 10 * k := ⟨(d - 16265) / 10, by omega, by omega⟩
        exact run_sound _ 16265 k c7_69 hk
      · rcases Nat.lt_or_ge d 16425 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16345 + 10 * k := ⟨(d - 16345) / 10, by omega, by omega⟩
          exact run_sound _ 16345 k c7_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16425 + 10 * k := ⟨(d - 16425) / 10, by omega, by omega⟩
          exact run_sound _ 16425 k c7_71 hk

private theorem q7_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 16505 ≤ d) (hd : d < 17465) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 16985 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 16745 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 16585 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16505 + 10 * k := ⟨(d - 16505) / 10, by omega, by omega⟩
        exact run_sound _ 16505 k c7_72 hk
      · rcases Nat.lt_or_ge d 16665 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16585 + 10 * k := ⟨(d - 16585) / 10, by omega, by omega⟩
          exact run_sound _ 16585 k c7_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16665 + 10 * k := ⟨(d - 16665) / 10, by omega, by omega⟩
          exact run_sound _ 16665 k c7_74 hk
    · rcases Nat.lt_or_ge d 16825 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16745 + 10 * k := ⟨(d - 16745) / 10, by omega, by omega⟩
        exact run_sound _ 16745 k c7_75 hk
      · rcases Nat.lt_or_ge d 16905 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16825 + 10 * k := ⟨(d - 16825) / 10, by omega, by omega⟩
          exact run_sound _ 16825 k c7_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16905 + 10 * k := ⟨(d - 16905) / 10, by omega, by omega⟩
          exact run_sound _ 16905 k c7_77 hk
  · rcases Nat.lt_or_ge d 17225 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 17065 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 16985 + 10 * k := ⟨(d - 16985) / 10, by omega, by omega⟩
        exact run_sound _ 16985 k c7_78 hk
      · rcases Nat.lt_or_ge d 17145 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17065 + 10 * k := ⟨(d - 17065) / 10, by omega, by omega⟩
          exact run_sound _ 17065 k c7_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17145 + 10 * k := ⟨(d - 17145) / 10, by omega, by omega⟩
          exact run_sound _ 17145 k c7_80 hk
    · rcases Nat.lt_or_ge d 17305 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17225 + 10 * k := ⟨(d - 17225) / 10, by omega, by omega⟩
        exact run_sound _ 17225 k c7_81 hk
      · rcases Nat.lt_or_ge d 17385 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17305 + 10 * k := ⟨(d - 17305) / 10, by omega, by omega⟩
          exact run_sound _ 17305 k c7_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17385 + 10 * k := ⟨(d - 17385) / 10, by omega, by omega⟩
          exact run_sound _ 17385 k c7_83 hk

private theorem q7_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 17465 ≤ d) (hd : d < 18425) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 17945 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 17705 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 17545 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17465 + 10 * k := ⟨(d - 17465) / 10, by omega, by omega⟩
        exact run_sound _ 17465 k c7_84 hk
      · rcases Nat.lt_or_ge d 17625 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17545 + 10 * k := ⟨(d - 17545) / 10, by omega, by omega⟩
          exact run_sound _ 17545 k c7_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17625 + 10 * k := ⟨(d - 17625) / 10, by omega, by omega⟩
          exact run_sound _ 17625 k c7_86 hk
    · rcases Nat.lt_or_ge d 17785 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17705 + 10 * k := ⟨(d - 17705) / 10, by omega, by omega⟩
        exact run_sound _ 17705 k c7_87 hk
      · rcases Nat.lt_or_ge d 17865 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17785 + 10 * k := ⟨(d - 17785) / 10, by omega, by omega⟩
          exact run_sound _ 17785 k c7_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17865 + 10 * k := ⟨(d - 17865) / 10, by omega, by omega⟩
          exact run_sound _ 17865 k c7_89 hk
  · rcases Nat.lt_or_ge d 18185 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 18025 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 17945 + 10 * k := ⟨(d - 17945) / 10, by omega, by omega⟩
        exact run_sound _ 17945 k c7_90 hk
      · rcases Nat.lt_or_ge d 18105 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18025 + 10 * k := ⟨(d - 18025) / 10, by omega, by omega⟩
          exact run_sound _ 18025 k c7_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18105 + 10 * k := ⟨(d - 18105) / 10, by omega, by omega⟩
          exact run_sound _ 18105 k c7_92 hk
    · rcases Nat.lt_or_ge d 18265 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18185 + 10 * k := ⟨(d - 18185) / 10, by omega, by omega⟩
        exact run_sound _ 18185 k c7_93 hk
      · rcases Nat.lt_or_ge d 18345 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18265 + 10 * k := ⟨(d - 18265) / 10, by omega, by omega⟩
          exact run_sound _ 18265 k c7_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18345 + 10 * k := ⟨(d - 18345) / 10, by omega, by omega⟩
          exact run_sound _ 18345 k c7_95 hk

private theorem q7_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 18425 ≤ d) (hd : d < 19405) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 18905 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 18665 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 18505 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18425 + 10 * k := ⟨(d - 18425) / 10, by omega, by omega⟩
        exact run_sound _ 18425 k c7_96 hk
      · rcases Nat.lt_or_ge d 18585 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18505 + 10 * k := ⟨(d - 18505) / 10, by omega, by omega⟩
          exact run_sound _ 18505 k c7_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18585 + 10 * k := ⟨(d - 18585) / 10, by omega, by omega⟩
          exact run_sound _ 18585 k c7_98 hk
    · rcases Nat.lt_or_ge d 18745 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18665 + 10 * k := ⟨(d - 18665) / 10, by omega, by omega⟩
        exact run_sound _ 18665 k c7_99 hk
      · rcases Nat.lt_or_ge d 18825 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18745 + 10 * k := ⟨(d - 18745) / 10, by omega, by omega⟩
          exact run_sound _ 18745 k c7_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18825 + 10 * k := ⟨(d - 18825) / 10, by omega, by omega⟩
          exact run_sound _ 18825 k c7_101 hk
  · rcases Nat.lt_or_ge d 19145 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 18985 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18905 + 10 * k := ⟨(d - 18905) / 10, by omega, by omega⟩
        exact run_sound _ 18905 k c7_102 hk
      · rcases Nat.lt_or_ge d 19065 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 18985 + 10 * k := ⟨(d - 18985) / 10, by omega, by omega⟩
          exact run_sound _ 18985 k c7_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 19065 + 10 * k := ⟨(d - 19065) / 10, by omega, by omega⟩
          exact run_sound _ 19065 k c7_104 hk
    · rcases Nat.lt_or_ge d 19225 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 19145 + 10 * k := ⟨(d - 19145) / 10, by omega, by omega⟩
        exact run_sound _ 19145 k c7_105 hk
      · rcases Nat.lt_or_ge d 19315 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19225 + 10 * k := ⟨(d - 19225) / 10, by omega, by omega⟩
          exact run_sound _ 19225 k c7_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19315 + 10 * k := ⟨(d - 19315) / 10, by omega, by omega⟩
          exact run_sound _ 19315 k c7_107 hk

private theorem q7_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 19405 ≤ d) (hd : d < 20485) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 19945 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 19675 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 19495 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19405 + 10 * k := ⟨(d - 19405) / 10, by omega, by omega⟩
        exact run_sound _ 19405 k c7_108 hk
      · rcases Nat.lt_or_ge d 19585 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19495 + 10 * k := ⟨(d - 19495) / 10, by omega, by omega⟩
          exact run_sound _ 19495 k c7_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19585 + 10 * k := ⟨(d - 19585) / 10, by omega, by omega⟩
          exact run_sound _ 19585 k c7_110 hk
    · rcases Nat.lt_or_ge d 19765 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19675 + 10 * k := ⟨(d - 19675) / 10, by omega, by omega⟩
        exact run_sound _ 19675 k c7_111 hk
      · rcases Nat.lt_or_ge d 19855 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19765 + 10 * k := ⟨(d - 19765) / 10, by omega, by omega⟩
          exact run_sound _ 19765 k c7_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19855 + 10 * k := ⟨(d - 19855) / 10, by omega, by omega⟩
          exact run_sound _ 19855 k c7_113 hk
  · rcases Nat.lt_or_ge d 20215 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 20035 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 19945 + 10 * k := ⟨(d - 19945) / 10, by omega, by omega⟩
        exact run_sound _ 19945 k c7_114 hk
      · rcases Nat.lt_or_ge d 20125 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20035 + 10 * k := ⟨(d - 20035) / 10, by omega, by omega⟩
          exact run_sound _ 20035 k c7_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20125 + 10 * k := ⟨(d - 20125) / 10, by omega, by omega⟩
          exact run_sound _ 20125 k c7_116 hk
    · rcases Nat.lt_or_ge d 20305 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20215 + 10 * k := ⟨(d - 20215) / 10, by omega, by omega⟩
        exact run_sound _ 20215 k c7_117 hk
      · rcases Nat.lt_or_ge d 20395 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20305 + 10 * k := ⟨(d - 20305) / 10, by omega, by omega⟩
          exact run_sound _ 20305 k c7_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20395 + 10 * k := ⟨(d - 20395) / 10, by omega, by omega⟩
          exact run_sound _ 20395 k c7_119 hk

private theorem q7_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 20485 ≤ d) (hd : d < 21565) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 21025 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 20755 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 20575 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20485 + 10 * k := ⟨(d - 20485) / 10, by omega, by omega⟩
        exact run_sound _ 20485 k c7_120 hk
      · rcases Nat.lt_or_ge d 20665 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20575 + 10 * k := ⟨(d - 20575) / 10, by omega, by omega⟩
          exact run_sound _ 20575 k c7_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20665 + 10 * k := ⟨(d - 20665) / 10, by omega, by omega⟩
          exact run_sound _ 20665 k c7_122 hk
    · rcases Nat.lt_or_ge d 20845 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20755 + 10 * k := ⟨(d - 20755) / 10, by omega, by omega⟩
        exact run_sound _ 20755 k c7_123 hk
      · rcases Nat.lt_or_ge d 20935 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20845 + 10 * k := ⟨(d - 20845) / 10, by omega, by omega⟩
          exact run_sound _ 20845 k c7_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 20935 + 10 * k := ⟨(d - 20935) / 10, by omega, by omega⟩
          exact run_sound _ 20935 k c7_125 hk
  · rcases Nat.lt_or_ge d 21295 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 21115 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21025 + 10 * k := ⟨(d - 21025) / 10, by omega, by omega⟩
        exact run_sound _ 21025 k c7_126 hk
      · rcases Nat.lt_or_ge d 21205 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21115 + 10 * k := ⟨(d - 21115) / 10, by omega, by omega⟩
          exact run_sound _ 21115 k c7_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21205 + 10 * k := ⟨(d - 21205) / 10, by omega, by omega⟩
          exact run_sound _ 21205 k c7_128 hk
    · rcases Nat.lt_or_ge d 21385 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21295 + 10 * k := ⟨(d - 21295) / 10, by omega, by omega⟩
        exact run_sound _ 21295 k c7_129 hk
      · rcases Nat.lt_or_ge d 21475 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21385 + 10 * k := ⟨(d - 21385) / 10, by omega, by omega⟩
          exact run_sound _ 21385 k c7_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21475 + 10 * k := ⟨(d - 21475) / 10, by omega, by omega⟩
          exact run_sound _ 21475 k c7_131 hk

private theorem q7_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 21565 ≤ d) (hd : d < 22705) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 22105 with hx132_144 | hx132_144
  · rcases Nat.lt_or_ge d 21835 with hx132_138 | hx132_138
    · rcases Nat.lt_or_ge d 21655 with hx132_135 | hx132_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21565 + 10 * k := ⟨(d - 21565) / 10, by omega, by omega⟩
        exact run_sound _ 21565 k c7_132 hk
      · rcases Nat.lt_or_ge d 21745 with hx133_135 | hx133_135
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21655 + 10 * k := ⟨(d - 21655) / 10, by omega, by omega⟩
          exact run_sound _ 21655 k c7_133 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21745 + 10 * k := ⟨(d - 21745) / 10, by omega, by omega⟩
          exact run_sound _ 21745 k c7_134 hk
    · rcases Nat.lt_or_ge d 21925 with hx135_138 | hx135_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21835 + 10 * k := ⟨(d - 21835) / 10, by omega, by omega⟩
        exact run_sound _ 21835 k c7_135 hk
      · rcases Nat.lt_or_ge d 22015 with hx136_138 | hx136_138
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 21925 + 10 * k := ⟨(d - 21925) / 10, by omega, by omega⟩
          exact run_sound _ 21925 k c7_136 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 22015 + 10 * k := ⟨(d - 22015) / 10, by omega, by omega⟩
          exact run_sound _ 22015 k c7_137 hk
  · rcases Nat.lt_or_ge d 22405 with hx138_144 | hx138_144
    · rcases Nat.lt_or_ge d 22205 with hx138_141 | hx138_141
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22105 + 10 * k := ⟨(d - 22105) / 10, by omega, by omega⟩
        exact run_sound _ 22105 k c7_138 hk
      · rcases Nat.lt_or_ge d 22305 with hx139_141 | hx139_141
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22205 + 10 * k := ⟨(d - 22205) / 10, by omega, by omega⟩
          exact run_sound _ 22205 k c7_139 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22305 + 10 * k := ⟨(d - 22305) / 10, by omega, by omega⟩
          exact run_sound _ 22305 k c7_140 hk
    · rcases Nat.lt_or_ge d 22505 with hx141_144 | hx141_144
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22405 + 10 * k := ⟨(d - 22405) / 10, by omega, by omega⟩
        exact run_sound _ 22405 k c7_141 hk
      · rcases Nat.lt_or_ge d 22605 with hx142_144 | hx142_144
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22505 + 10 * k := ⟨(d - 22505) / 10, by omega, by omega⟩
          exact run_sound _ 22505 k c7_142 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22605 + 10 * k := ⟨(d - 22605) / 10, by omega, by omega⟩
          exact run_sound _ 22605 k c7_143 hk

private theorem q7_12 {d : ℕ} (hd10 : d % 10 = 5) (hl : 22705 ≤ d) (hd : d < 23905) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 23305 with hx144_156 | hx144_156
  · rcases Nat.lt_or_ge d 23005 with hx144_150 | hx144_150
    · rcases Nat.lt_or_ge d 22805 with hx144_147 | hx144_147
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22705 + 10 * k := ⟨(d - 22705) / 10, by omega, by omega⟩
        exact run_sound _ 22705 k c7_144 hk
      · rcases Nat.lt_or_ge d 22905 with hx145_147 | hx145_147
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22805 + 10 * k := ⟨(d - 22805) / 10, by omega, by omega⟩
          exact run_sound _ 22805 k c7_145 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 22905 + 10 * k := ⟨(d - 22905) / 10, by omega, by omega⟩
          exact run_sound _ 22905 k c7_146 hk
    · rcases Nat.lt_or_ge d 23105 with hx147_150 | hx147_150
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23005 + 10 * k := ⟨(d - 23005) / 10, by omega, by omega⟩
        exact run_sound _ 23005 k c7_147 hk
      · rcases Nat.lt_or_ge d 23205 with hx148_150 | hx148_150
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23105 + 10 * k := ⟨(d - 23105) / 10, by omega, by omega⟩
          exact run_sound _ 23105 k c7_148 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23205 + 10 * k := ⟨(d - 23205) / 10, by omega, by omega⟩
          exact run_sound _ 23205 k c7_149 hk
  · rcases Nat.lt_or_ge d 23605 with hx150_156 | hx150_156
    · rcases Nat.lt_or_ge d 23405 with hx150_153 | hx150_153
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23305 + 10 * k := ⟨(d - 23305) / 10, by omega, by omega⟩
        exact run_sound _ 23305 k c7_150 hk
      · rcases Nat.lt_or_ge d 23505 with hx151_153 | hx151_153
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23405 + 10 * k := ⟨(d - 23405) / 10, by omega, by omega⟩
          exact run_sound _ 23405 k c7_151 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23505 + 10 * k := ⟨(d - 23505) / 10, by omega, by omega⟩
          exact run_sound _ 23505 k c7_152 hk
    · rcases Nat.lt_or_ge d 23705 with hx153_156 | hx153_156
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23605 + 10 * k := ⟨(d - 23605) / 10, by omega, by omega⟩
        exact run_sound _ 23605 k c7_153 hk
      · rcases Nat.lt_or_ge d 23805 with hx154_156 | hx154_156
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23705 + 10 * k := ⟨(d - 23705) / 10, by omega, by omega⟩
          exact run_sound _ 23705 k c7_154 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23805 + 10 * k := ⟨(d - 23805) / 10, by omega, by omega⟩
          exact run_sound _ 23805 k c7_155 hk

private theorem q7_13 {d : ℕ} (hd10 : d % 10 = 5) (hl : 23905 ≤ d) (hd : d < 25205) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 24545 with hx156_168 | hx156_168
  · rcases Nat.lt_or_ge d 24215 with hx156_162 | hx156_162
    · rcases Nat.lt_or_ge d 24005 with hx156_159 | hx156_159
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 23905 + 10 * k := ⟨(d - 23905) / 10, by omega, by omega⟩
        exact run_sound _ 23905 k c7_156 hk
      · rcases Nat.lt_or_ge d 24105 with hx157_159 | hx157_159
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10 ∧ d = 24005 + 10 * k := ⟨(d - 24005) / 10, by omega, by omega⟩
          exact run_sound _ 24005 k c7_157 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24105 + 10 * k := ⟨(d - 24105) / 10, by omega, by omega⟩
          exact run_sound _ 24105 k c7_158 hk
    · rcases Nat.lt_or_ge d 24325 with hx159_162 | hx159_162
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24215 + 10 * k := ⟨(d - 24215) / 10, by omega, by omega⟩
        exact run_sound _ 24215 k c7_159 hk
      · rcases Nat.lt_or_ge d 24435 with hx160_162 | hx160_162
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24325 + 10 * k := ⟨(d - 24325) / 10, by omega, by omega⟩
          exact run_sound _ 24325 k c7_160 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24435 + 10 * k := ⟨(d - 24435) / 10, by omega, by omega⟩
          exact run_sound _ 24435 k c7_161 hk
  · rcases Nat.lt_or_ge d 24875 with hx162_168 | hx162_168
    · rcases Nat.lt_or_ge d 24655 with hx162_165 | hx162_165
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24545 + 10 * k := ⟨(d - 24545) / 10, by omega, by omega⟩
        exact run_sound _ 24545 k c7_162 hk
      · rcases Nat.lt_or_ge d 24765 with hx163_165 | hx163_165
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24655 + 10 * k := ⟨(d - 24655) / 10, by omega, by omega⟩
          exact run_sound _ 24655 k c7_163 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24765 + 10 * k := ⟨(d - 24765) / 10, by omega, by omega⟩
          exact run_sound _ 24765 k c7_164 hk
    · rcases Nat.lt_or_ge d 24985 with hx165_168 | hx165_168
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24875 + 10 * k := ⟨(d - 24875) / 10, by omega, by omega⟩
        exact run_sound _ 24875 k c7_165 hk
      · rcases Nat.lt_or_ge d 25095 with hx166_168 | hx166_168
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 24985 + 10 * k := ⟨(d - 24985) / 10, by omega, by omega⟩
          exact run_sound _ 24985 k c7_166 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 25095 + 10 * k := ⟨(d - 25095) / 10, by omega, by omega⟩
          exact run_sound _ 25095 k c7_167 hk

private theorem q7_14 {d : ℕ} (hd10 : d % 10 = 5) (hl : 25205 ≤ d) (hd : d < 26605) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 25885 with hx168_180 | hx168_180
  · rcases Nat.lt_or_ge d 25535 with hx168_174 | hx168_174
    · rcases Nat.lt_or_ge d 25315 with hx168_171 | hx168_171
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 25205 + 10 * k := ⟨(d - 25205) / 10, by omega, by omega⟩
        exact run_sound _ 25205 k c7_168 hk
      · rcases Nat.lt_or_ge d 25425 with hx169_171 | hx169_171
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 25315 + 10 * k := ⟨(d - 25315) / 10, by omega, by omega⟩
          exact run_sound _ 25315 k c7_169 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 25425 + 10 * k := ⟨(d - 25425) / 10, by omega, by omega⟩
          exact run_sound _ 25425 k c7_170 hk
    · rcases Nat.lt_or_ge d 25645 with hx171_174 | hx171_174
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 11 ∧ d = 25535 + 10 * k := ⟨(d - 25535) / 10, by omega, by omega⟩
        exact run_sound _ 25535 k c7_171 hk
      · rcases Nat.lt_or_ge d 25765 with hx172_174 | hx172_174
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 25645 + 10 * k := ⟨(d - 25645) / 10, by omega, by omega⟩
          exact run_sound _ 25645 k c7_172 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 25765 + 10 * k := ⟨(d - 25765) / 10, by omega, by omega⟩
          exact run_sound _ 25765 k c7_173 hk
  · rcases Nat.lt_or_ge d 26245 with hx174_180 | hx174_180
    · rcases Nat.lt_or_ge d 26005 with hx174_177 | hx174_177
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 25885 + 10 * k := ⟨(d - 25885) / 10, by omega, by omega⟩
        exact run_sound _ 25885 k c7_174 hk
      · rcases Nat.lt_or_ge d 26125 with hx175_177 | hx175_177
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26005 + 10 * k := ⟨(d - 26005) / 10, by omega, by omega⟩
          exact run_sound _ 26005 k c7_175 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26125 + 10 * k := ⟨(d - 26125) / 10, by omega, by omega⟩
          exact run_sound _ 26125 k c7_176 hk
    · rcases Nat.lt_or_ge d 26365 with hx177_180 | hx177_180
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26245 + 10 * k := ⟨(d - 26245) / 10, by omega, by omega⟩
        exact run_sound _ 26245 k c7_177 hk
      · rcases Nat.lt_or_ge d 26485 with hx178_180 | hx178_180
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26365 + 10 * k := ⟨(d - 26365) / 10, by omega, by omega⟩
          exact run_sound _ 26365 k c7_178 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26485 + 10 * k := ⟨(d - 26485) / 10, by omega, by omega⟩
          exact run_sound _ 26485 k c7_179 hk

private theorem q7_15 {d : ℕ} (hd10 : d % 10 = 5) (hl : 26605 ≤ d) (hd : d < 28145) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 27355 with hx180_192 | hx180_192
  · rcases Nat.lt_or_ge d 26965 with hx180_186 | hx180_186
    · rcases Nat.lt_or_ge d 26725 with hx180_183 | hx180_183
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26605 + 10 * k := ⟨(d - 26605) / 10, by omega, by omega⟩
        exact run_sound _ 26605 k c7_180 hk
      · rcases Nat.lt_or_ge d 26845 with hx181_183 | hx181_183
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26725 + 10 * k := ⟨(d - 26725) / 10, by omega, by omega⟩
          exact run_sound _ 26725 k c7_181 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 26845 + 10 * k := ⟨(d - 26845) / 10, by omega, by omega⟩
          exact run_sound _ 26845 k c7_182 hk
    · rcases Nat.lt_or_ge d 27095 with hx183_186 | hx183_186
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 26965 + 10 * k := ⟨(d - 26965) / 10, by omega, by omega⟩
        exact run_sound _ 26965 k c7_183 hk
      · rcases Nat.lt_or_ge d 27225 with hx184_186 | hx184_186
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27095 + 10 * k := ⟨(d - 27095) / 10, by omega, by omega⟩
          exact run_sound _ 27095 k c7_184 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27225 + 10 * k := ⟨(d - 27225) / 10, by omega, by omega⟩
          exact run_sound _ 27225 k c7_185 hk
  · rcases Nat.lt_or_ge d 27745 with hx186_192 | hx186_192
    · rcases Nat.lt_or_ge d 27485 with hx186_189 | hx186_189
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27355 + 10 * k := ⟨(d - 27355) / 10, by omega, by omega⟩
        exact run_sound _ 27355 k c7_186 hk
      · rcases Nat.lt_or_ge d 27615 with hx187_189 | hx187_189
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27485 + 10 * k := ⟨(d - 27485) / 10, by omega, by omega⟩
          exact run_sound _ 27485 k c7_187 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27615 + 10 * k := ⟨(d - 27615) / 10, by omega, by omega⟩
          exact run_sound _ 27615 k c7_188 hk
    · rcases Nat.lt_or_ge d 27875 with hx189_192 | hx189_192
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27745 + 10 * k := ⟨(d - 27745) / 10, by omega, by omega⟩
        exact run_sound _ 27745 k c7_189 hk
      · rcases Nat.lt_or_ge d 28005 with hx190_192 | hx190_192
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 27875 + 10 * k := ⟨(d - 27875) / 10, by omega, by omega⟩
          exact run_sound _ 27875 k c7_190 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28005 + 10 * k := ⟨(d - 28005) / 10, by omega, by omega⟩
          exact run_sound _ 28005 k c7_191 hk

private theorem q7_16 {d : ℕ} (hd10 : d % 10 = 5) (hl : 28145 ≤ d) (hd : d < 29905) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 28995 with hx192_204 | hx192_204
  · rcases Nat.lt_or_ge d 28565 with hx192_198 | hx192_198
    · rcases Nat.lt_or_ge d 28285 with hx192_195 | hx192_195
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28145 + 10 * k := ⟨(d - 28145) / 10, by omega, by omega⟩
        exact run_sound _ 28145 k c7_192 hk
      · rcases Nat.lt_or_ge d 28425 with hx193_195 | hx193_195
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28285 + 10 * k := ⟨(d - 28285) / 10, by omega, by omega⟩
          exact run_sound _ 28285 k c7_193 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28425 + 10 * k := ⟨(d - 28425) / 10, by omega, by omega⟩
          exact run_sound _ 28425 k c7_194 hk
    · rcases Nat.lt_or_ge d 28705 with hx195_198 | hx195_198
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28565 + 10 * k := ⟨(d - 28565) / 10, by omega, by omega⟩
        exact run_sound _ 28565 k c7_195 hk
      · rcases Nat.lt_or_ge d 28845 with hx196_198 | hx196_198
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 28705 + 10 * k := ⟨(d - 28705) / 10, by omega, by omega⟩
          exact run_sound _ 28705 k c7_196 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 28845 + 10 * k := ⟨(d - 28845) / 10, by omega, by omega⟩
          exact run_sound _ 28845 k c7_197 hk
  · rcases Nat.lt_or_ge d 29445 with hx198_204 | hx198_204
    · rcases Nat.lt_or_ge d 29145 with hx198_201 | hx198_201
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 28995 + 10 * k := ⟨(d - 28995) / 10, by omega, by omega⟩
        exact run_sound _ 28995 k c7_198 hk
      · rcases Nat.lt_or_ge d 29295 with hx199_201 | hx199_201
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 29145 + 10 * k := ⟨(d - 29145) / 10, by omega, by omega⟩
          exact run_sound _ 29145 k c7_199 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 29295 + 10 * k := ⟨(d - 29295) / 10, by omega, by omega⟩
          exact run_sound _ 29295 k c7_200 hk
    · rcases Nat.lt_or_ge d 29595 with hx201_204 | hx201_204
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 29445 + 10 * k := ⟨(d - 29445) / 10, by omega, by omega⟩
        exact run_sound _ 29445 k c7_201 hk
      · rcases Nat.lt_or_ge d 29745 with hx202_204 | hx202_204
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 29595 + 10 * k := ⟨(d - 29595) / 10, by omega, by omega⟩
          exact run_sound _ 29595 k c7_202 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 29745 + 10 * k := ⟨(d - 29745) / 10, by omega, by omega⟩
          exact run_sound _ 29745 k c7_203 hk

private theorem q7_17 {d : ℕ} (hd10 : d % 10 = 5) (hl : 29905 ≤ d) (hd : d < 31975) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 30895 with hx204_216 | hx204_216
  · rcases Nat.lt_or_ge d 30385 with hx204_210 | hx204_210
    · rcases Nat.lt_or_ge d 30065 with hx204_207 | hx204_207
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 29905 + 10 * k := ⟨(d - 29905) / 10, by omega, by omega⟩
        exact run_sound _ 29905 k c7_204 hk
      · rcases Nat.lt_or_ge d 30225 with hx205_207 | hx205_207
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 30065 + 10 * k := ⟨(d - 30065) / 10, by omega, by omega⟩
          exact run_sound _ 30065 k c7_205 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 30225 + 10 * k := ⟨(d - 30225) / 10, by omega, by omega⟩
          exact run_sound _ 30225 k c7_206 hk
    · rcases Nat.lt_or_ge d 30555 with hx207_210 | hx207_210
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 30385 + 10 * k := ⟨(d - 30385) / 10, by omega, by omega⟩
        exact run_sound _ 30385 k c7_207 hk
      · rcases Nat.lt_or_ge d 30725 with hx208_210 | hx208_210
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 30555 + 10 * k := ⟨(d - 30555) / 10, by omega, by omega⟩
          exact run_sound _ 30555 k c7_208 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 30725 + 10 * k := ⟨(d - 30725) / 10, by omega, by omega⟩
          exact run_sound _ 30725 k c7_209 hk
  · rcases Nat.lt_or_ge d 31425 with hx210_216 | hx210_216
    · rcases Nat.lt_or_ge d 31065 with hx210_213 | hx210_213
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 30895 + 10 * k := ⟨(d - 30895) / 10, by omega, by omega⟩
        exact run_sound _ 30895 k c7_210 hk
      · rcases Nat.lt_or_ge d 31245 with hx211_213 | hx211_213
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 31065 + 10 * k := ⟨(d - 31065) / 10, by omega, by omega⟩
          exact run_sound _ 31065 k c7_211 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 31245 + 10 * k := ⟨(d - 31245) / 10, by omega, by omega⟩
          exact run_sound _ 31245 k c7_212 hk
    · rcases Nat.lt_or_ge d 31605 with hx213_216 | hx213_216
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 31425 + 10 * k := ⟨(d - 31425) / 10, by omega, by omega⟩
        exact run_sound _ 31425 k c7_213 hk
      · rcases Nat.lt_or_ge d 31785 with hx214_216 | hx214_216
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 31605 + 10 * k := ⟨(d - 31605) / 10, by omega, by omega⟩
          exact run_sound _ 31605 k c7_214 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 31785 + 10 * k := ⟨(d - 31785) / 10, by omega, by omega⟩
          exact run_sound _ 31785 k c7_215 hk

private theorem q7_18 {d : ℕ} (hd10 : d % 10 = 5) (hl : 31975 ≤ d) (hd : d < 34525) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 33175 with hx216_228 | hx216_228
  · rcases Nat.lt_or_ge d 32555 with hx216_222 | hx216_222
    · rcases Nat.lt_or_ge d 32165 with hx216_219 | hx216_219
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 31975 + 10 * k := ⟨(d - 31975) / 10, by omega, by omega⟩
        exact run_sound _ 31975 k c7_216 hk
      · rcases Nat.lt_or_ge d 32355 with hx217_219 | hx217_219
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 32165 + 10 * k := ⟨(d - 32165) / 10, by omega, by omega⟩
          exact run_sound _ 32165 k c7_217 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 32355 + 10 * k := ⟨(d - 32355) / 10, by omega, by omega⟩
          exact run_sound _ 32355 k c7_218 hk
    · rcases Nat.lt_or_ge d 32755 with hx219_222 | hx219_222
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 32555 + 10 * k := ⟨(d - 32555) / 10, by omega, by omega⟩
        exact run_sound _ 32555 k c7_219 hk
      · rcases Nat.lt_or_ge d 32965 with hx220_222 | hx220_222
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 32755 + 10 * k := ⟨(d - 32755) / 10, by omega, by omega⟩
          exact run_sound _ 32755 k c7_220 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 32965 + 10 * k := ⟨(d - 32965) / 10, by omega, by omega⟩
          exact run_sound _ 32965 k c7_221 hk
  · rcases Nat.lt_or_ge d 33825 with hx222_228 | hx222_228
    · rcases Nat.lt_or_ge d 33385 with hx222_225 | hx222_225
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 33175 + 10 * k := ⟨(d - 33175) / 10, by omega, by omega⟩
        exact run_sound _ 33175 k c7_222 hk
      · rcases Nat.lt_or_ge d 33605 with hx223_225 | hx223_225
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 33385 + 10 * k := ⟨(d - 33385) / 10, by omega, by omega⟩
          exact run_sound _ 33385 k c7_223 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 33605 + 10 * k := ⟨(d - 33605) / 10, by omega, by omega⟩
          exact run_sound _ 33605 k c7_224 hk
    · rcases Nat.lt_or_ge d 34055 with hx225_228 | hx225_228
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 33825 + 10 * k := ⟨(d - 33825) / 10, by omega, by omega⟩
        exact run_sound _ 33825 k c7_225 hk
      · rcases Nat.lt_or_ge d 34285 with hx226_228 | hx226_228
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 34055 + 10 * k := ⟨(d - 34055) / 10, by omega, by omega⟩
          exact run_sound _ 34055 k c7_226 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 34285 + 10 * k := ⟨(d - 34285) / 10, by omega, by omega⟩
          exact run_sound _ 34285 k c7_227 hk

private theorem q7_19 {d : ℕ} (hd10 : d % 10 = 5) (hl : 34525 ≤ d) (hd : d < 37935) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 36085 with hx228_240 | hx228_240
  · rcases Nat.lt_or_ge d 35275 with hx228_234 | hx228_234
    · rcases Nat.lt_or_ge d 34765 with hx228_231 | hx228_231
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 34525 + 10 * k := ⟨(d - 34525) / 10, by omega, by omega⟩
        exact run_sound _ 34525 k c7_228 hk
      · rcases Nat.lt_or_ge d 35015 with hx229_231 | hx229_231
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 34765 + 10 * k := ⟨(d - 34765) / 10, by omega, by omega⟩
          exact run_sound _ 34765 k c7_229 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 35015 + 10 * k := ⟨(d - 35015) / 10, by omega, by omega⟩
          exact run_sound _ 35015 k c7_230 hk
    · rcases Nat.lt_or_ge d 35535 with hx231_234 | hx231_234
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 35275 + 10 * k := ⟨(d - 35275) / 10, by omega, by omega⟩
        exact run_sound _ 35275 k c7_231 hk
      · rcases Nat.lt_or_ge d 35805 with hx232_234 | hx232_234
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 27 ∧ d = 35535 + 10 * k := ⟨(d - 35535) / 10, by omega, by omega⟩
          exact run_sound _ 35535 k c7_232 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 28 ∧ d = 35805 + 10 * k := ⟨(d - 35805) / 10, by omega, by omega⟩
          exact run_sound _ 35805 k c7_233 hk
  · rcases Nat.lt_or_ge d 36975 with hx234_240 | hx234_240
    · rcases Nat.lt_or_ge d 36375 with hx234_237 | hx234_237
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 29 ∧ d = 36085 + 10 * k := ⟨(d - 36085) / 10, by omega, by omega⟩
        exact run_sound _ 36085 k c7_234 hk
      · rcases Nat.lt_or_ge d 36675 with hx235_237 | hx235_237
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 36375 + 10 * k := ⟨(d - 36375) / 10, by omega, by omega⟩
          exact run_sound _ 36375 k c7_235 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 36675 + 10 * k := ⟨(d - 36675) / 10, by omega, by omega⟩
          exact run_sound _ 36675 k c7_236 hk
    · rcases Nat.lt_or_ge d 37285 with hx237_240 | hx237_240
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 31 ∧ d = 36975 + 10 * k := ⟨(d - 36975) / 10, by omega, by omega⟩
        exact run_sound _ 36975 k c7_237 hk
      · rcases Nat.lt_or_ge d 37605 with hx238_240 | hx238_240
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 32 ∧ d = 37285 + 10 * k := ⟨(d - 37285) / 10, by omega, by omega⟩
          exact run_sound _ 37285 k c7_238 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 33 ∧ d = 37605 + 10 * k := ⟨(d - 37605) / 10, by omega, by omega⟩
          exact run_sound _ 37605 k c7_239 hk

private theorem q7_20 {d : ℕ} (hd10 : d % 10 = 5) (hl : 37935 ≤ d) (hd : d < 40005) :
    ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
  rcases Nat.lt_or_ge d 39015 with hx240_246 | hx240_246
  · rcases Nat.lt_or_ge d 38285 with hx240_243 | hx240_243
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 35 ∧ d = 37935 + 10 * k := ⟨(d - 37935) / 10, by omega, by omega⟩
      exact run_sound _ 37935 k c7_240 hk
    · rcases Nat.lt_or_ge d 38645 with hx241_243 | hx241_243
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 36 ∧ d = 38285 + 10 * k := ⟨(d - 38285) / 10, by omega, by omega⟩
        exact run_sound _ 38285 k c7_241 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 37 ∧ d = 38645 + 10 * k := ⟨(d - 38645) / 10, by omega, by omega⟩
        exact run_sound _ 38645 k c7_242 hk
  · rcases Nat.lt_or_ge d 39405 with hx243_246 | hx243_246
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 39 ∧ d = 39015 + 10 * k := ⟨(d - 39015) / 10, by omega, by omega⟩
      exact run_sound _ 39015 k c7_243 hk
    · rcases Nat.lt_or_ge d 39805 with hx244_246 | hx244_246
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 40 ∧ d = 39405 + 10 * k := ⟨(d - 39405) / 10, by omega, by omega⟩
        exact run_sound _ 39405 k c7_244 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 39805 + 10 * k := ⟨(d - 39805) / 10, by omega, by omega⟩
        exact run_sound _ 39805 k c7_245 hk

theorem r7 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((7 - 1) * d - 1) ^ 2) (h1 : 10 ^ 33 ≤ pr 7 a d) (h2 : pr 7 a d < 10 ^ 34) (hdl : 11205 ≤ d) (hd : d < 40005) :
    ¬ IsPalindrome (pr 7 a d) := by
  have key : ∃ S T w, rowb (g7 d) 7 S T d cl7 w = true := by
    rcases Nat.lt_or_ge d 20485 with hx0_21 | hx0_21
    · rcases Nat.lt_or_ge d 15545 with hx0_10 | hx0_10
      · rcases Nat.lt_or_ge d 12885 with hx0_5 | hx0_5
        · rcases Nat.lt_or_ge d 12045 with hx0_2 | hx0_2
          · exact q7_0 hd10 (by omega) (by omega)
          · exact q7_1 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 13725 with hx2_5 | hx2_5
          · exact q7_2 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 14585 with hx3_5 | hx3_5
            · exact q7_3 hd10 (by omega) (by omega)
            · exact q7_4 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 17465 with hx5_10 | hx5_10
        · rcases Nat.lt_or_ge d 16505 with hx5_7 | hx5_7
          · exact q7_5 hd10 (by omega) (by omega)
          · exact q7_6 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 18425 with hx7_10 | hx7_10
          · exact q7_7 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 19405 with hx8_10 | hx8_10
            · exact q7_8 hd10 (by omega) (by omega)
            · exact q7_9 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 26605 with hx10_21 | hx10_21
      · rcases Nat.lt_or_ge d 22705 with hx10_15 | hx10_15
        · rcases Nat.lt_or_ge d 21565 with hx10_12 | hx10_12
          · exact q7_10 hd10 (by omega) (by omega)
          · exact q7_11 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 23905 with hx12_15 | hx12_15
          · exact q7_12 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 25205 with hx13_15 | hx13_15
            · exact q7_13 hd10 (by omega) (by omega)
            · exact q7_14 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 31975 with hx15_21 | hx15_21
        · rcases Nat.lt_or_ge d 28145 with hx15_18 | hx15_18
          · exact q7_15 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 29905 with hx16_18 | hx16_18
            · exact q7_16 hd10 (by omega) (by omega)
            · exact q7_17 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 34525 with hx18_21 | hx18_21
          · exact q7_18 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 37935 with hx19_21 | hx19_21
            · exact q7_19 hd10 (by omega) (by omega)
            · exact q7_20 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e7 cov7 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a d ha hd10 ha5 hw hl hs P h1 h2 hpal
  change 10 ^ 33 ≤ ∏ i ∈ range 7, (a + i * d) at h1
  change ∏ i ∈ range 7, (a + i * d) < 10 ^ 34 at h2
  change IsPalindrome (∏ i ∈ range 7, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r7 ha hd10 ha5 hw h1 h2 hl hs hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.result
