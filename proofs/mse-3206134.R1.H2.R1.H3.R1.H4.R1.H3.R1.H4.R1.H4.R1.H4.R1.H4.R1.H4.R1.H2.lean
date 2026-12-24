import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

def g8 (d a : ℕ) : ℕ := (((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))

theorem e8 (d a : ℕ) : g8 d a = pr 8 a d := by
  change _ = ((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl8 : List (ℕ × ℕ) := [(37, 6)]

theorem cov8 : Cov 8 36 1 cl8 := by
  unfold Cov cl8
  decide +kernel

private def c8_0 : run g8 8 4096 256 cl8 5 [
(5,0x121),(15,0xa90)] = true := by
  decide +kernel

private def c8_1 : run g8 8 65536 4096 cl8 25 [
(25,0x1d91),(35,0x3a24),(45,0x6049),(55,0x9000),
(65,0x30299a5),(75,0x3019983),(85,0x3019960),(95,0x301993d),
(105,0x302991a),(115,0x30298f7),(125,0x30298d4),(135,0x30298b1),
(145,0x301988f),(155,0x301986c),(165,0x3029849),(175,0x3029826),
(185,0x3029803),(195,0x30197e1),(205,0x30297be),(215,0x302979b),
(225,0x3019779),(235,0x3019756)] = true := by
  decide +kernel

private def c8_2 : run g8 8 65536 4096 cl8 245 [
(245,0x3029733),(255,0x3029710),(265,0x30196ee),(275,0x30296cb),
(285,0x30196a9),(295,0x3029686),(305,0x3029663),(315,0x3019641),
(325,0x302961e),(335,0x30195fc),(345,0x30295d9),(355,0x30195b7),
(365,0x3029594),(375,0x3029571),(385,0x301954f),(395,0x301952d),
(405,0x302950a),(415,0x30194e8),(425,0x30294c5)] = true := by
  decide +kernel

private def c8_3 : run g8 8 65536 4096 cl8 435 [
(435,0x30194a3),(445,0x3029480),(455,0x301945e),(465,0x302943b),
(475,0x3029419),(485,0x30193f7),(495,0x30293d4),(505,0x30193b2),
(515,0x3019390),(525,0x302936d),(535,0x301934b),(545,0x3019329),
(555,0x3019307),(565,0x30292e4),(575,0x30192c2),(585,0x30192a0),
(595,0x301927e),(605,0x302925b),(615,0x3019239)] = true := by
  decide +kernel

private def c8_4 : run g8 8 65536 4096 cl8 625 [
(625,0x3019217),(635,0x30191f5),(645,0x30191d3),(655,0x30191b1),
(665,0x302918e),(675,0x301916c),(685,0x301914a),(695,0x3019128),
(705,0x3019106),(715,0x30190e4),(725,0x30190c2),(735,0x30190a0),
(745,0x301907e),(755,0x301905c),(765,0x301903a),(775,0x3019018),
(785,0x3018ff6),(795,0x3018fd4),(805,0x3018fb2)] = true := by
  decide +kernel

private def c8_5 : run g8 8 65536 4096 cl8 815 [
(815,0x3018f90),(825,0x3018f6e),(835,0x3018f4c),(845,0x3008f2b),
(855,0x3008f09),(865,0x3018ee7),(875,0x3018ec5),(885,0x3018ea3),
(895,0x3018e81),(905,0x3008e60),(915,0x3008e3e),(925,0x3018e1c),
(935,0x3018dfa),(945,0x3018dd8),(955,0x3008db7),(965,0x3008d95),
(975,0x3018d73),(985,0x3008d52),(995,0x3008d30)] = true := by
  decide +kernel

private def c8_6 : run g8 8 65536 4096 cl8 1005 [
(1005,0x3018d0e),(1015,0x3008ced),(1025,0x3008ccb),(1035,0x3018ca9),
(1045,0x3008c88),(1055,0x3008c66),(1065,0x3018c44),(1075,0x3008c23),
(1085,0x3008c01),(1095,0x3008be0),(1105,0x3008bbe),(1115,0x3008b9d),
(1125,0x3008b7b),(1135,0x3008b5a),(1145,0x3008b38),(1155,0x3008b17),
(1165,0x3008af5),(1175,0x3008ad4),(1185,0x3008ab2)] = true := by
  decide +kernel

private def c8_7 : run g8 8 65536 4096 cl8 1195 [
(1195,0x3008a91),(1205,0x2ff8a70),(1215,0x3008a4e),(1225,0x3008a2d),
(1235,0x3008a0b),(1245,0x30089ea),(1255,0x2ff89c9),(1265,0x30089a7),
(1275,0x3008986),(1285,0x2ff8965),(1295,0x2ff8944),(1305,0x3008922),
(1315,0x2ff8901),(1325,0x2ff88e0),(1335,0x30088be),(1345,0x300889d),
(1355,0x2ff887c),(1365,0x2ff885b),(1375,0x2ff883a)] = true := by
  decide +kernel

private def c8_8 : run g8 8 65536 4096 cl8 1385 [
(1385,0x2ff8819),(1395,0x30087f7),(1405,0x2ff87d6),(1415,0x2ff87b5),
(1425,0x2ff8794),(1435,0x2ff8773),(1445,0x2ff8752),(1455,0x2ff8731),
(1465,0x2ff8710),(1475,0x2ff86ef),(1485,0x2ff86ce),(1495,0x2fe86ad),
(1505,0x2fe868c),(1515,0x2fe866b),(1525,0x2fe864a),(1535,0x2fe8629),
(1545,0x2fe8608),(1555,0x2fe85e7),(1565,0x2fe85c6)] = true := by
  decide +kernel

private def c8_9 : run g8 8 65536 4096 cl8 1575 [
(1575,0x2fe85a5),(1585,0x2ff8584),(1595,0x2ff8563),(1605,0x2ff8542),
(1615,0x2ff8521),(1625,0x2fe8501),(1635,0x2fe84e0),(1645,0x2fe84bf),
(1655,0x2fe849e),(1665,0x2fe847d),(1675,0x2fe845d),(1685,0x2fe843c),
(1695,0x2fe841b),(1705,0x2fe83fa),(1715,0x2fe83da),(1725,0x2fe83b9),
(1735,0x2fe8398),(1745,0x2fe8377),(1755,0x2fe8357)] = true := by
  decide +kernel

private def c8_10 : run g8 8 65536 4096 cl8 1765 [
(1765,0x2fe8336),(1775,0x2fe8315),(1785,0x2fd82f5),(1795,0x2fe82d4),
(1805,0x2fd82b4),(1815,0x2fe8293),(1825,0x2fe8272),(1835,0x2fd8252),
(1845,0x2fe8231),(1855,0x2fd8211),(1865,0x2fe81f0),(1875,0x2fd81d0),
(1885,0x2fd81af),(1895,0x2fd818f),(1905,0x2fd816e),(1915,0x2fd814e),
(1925,0x2fd812d),(1935,0x2fd810d),(1945,0x2fc80ed)] = true := by
  decide +kernel

private def c8_11 : run g8 8 65536 4096 cl8 1955 [
(1955,0x2fd80cc),(1965,0x2fd80ac),(1975,0x2fd808b),(1985,0x2fd806b),
(1995,0x2fc804b),(2005,0x2fd802a),(2015,0x2fd800a),(2025,0x2fc7fea),
(2035,0x2fd7fc9),(2045,0x2fd7fa9),(2055,0x2fc7f89),(2065,0x2fc7f69),
(2075,0x2fd7f48),(2085,0x2fc7f28),(2095,0x2fc7f08),(2105,0x2fc7ee8),
(2115,0x2fc7ec8),(2125,0x2fc7ea7),(2135,0x2fc7e87)] = true := by
  decide +kernel

private def c8_12 : run g8 8 65536 4096 cl8 2145 [
(2145,0x2fc7e67),(2155,0x2fc7e47),(2165,0x2fc7e27),(2175,0x2fb7e07),
(2185,0x2fb7de7),(2195,0x2fb7dc7),(2205,0x2fc7da6),(2215,0x2fc7d86),
(2225,0x2fc7d66),(2235,0x2fc7d46),(2245,0x2fc7d26),(2255,0x2fc7d06),
(2265,0x2fb7ce6),(2275,0x2fb7cc6),(2285,0x2fb7ca6),(2295,0x2fb7c86),
(2305,0x2fa7c67),(2315,0x2fa7c47),(2325,0x2fa7c27)] = true := by
  decide +kernel

private def c8_13 : run g8 8 65536 4096 cl8 2335 [
(2335,0x2fb7c07),(2345,0x2fb7be7),(2355,0x2fb7bc7),(2365,0x2fb7ba7),
(2375,0x2fb7b87),(2385,0x2fa7b68),(2395,0x2fa7b48),(2405,0x2fa7b28),
(2415,0x2fa7b08),(2425,0x2fb7ae8),(2435,0x2fa7ac9),(2445,0x2fa7aa9),
(2455,0x2fa7a89),(2465,0x2fa7a69),(2475,0x2fa7a4a),(2485,0x2fa7a2a),
(2495,0x2fa7a0a),(2505,0x2f979eb),(2515,0x2fa79cb)] = true := by
  decide +kernel

private def c8_14 : run g8 8 65536 4096 cl8 2525 [
(2525,0x2fa79ab),(2535,0x2f9798c),(2545,0x2fa796c),(2555,0x2f9794d),
(2565,0x2f9792d),(2575,0x2fa790d),(2585,0x2f978ee),(2595,0x2f978ce),
(2605,0x2f978af),(2615,0x2f9788f),(2625,0x2f97870),(2635,0x2f97850),
(2645,0x2f97831),(2655,0x2f97811),(2665,0x2f877f2),(2675,0x2f977d2),
(2685,0x2f977b3),(2695,0x2f87794),(2705,0x2f97774)] = true := by
  decide +kernel

private def c8_15 : run g8 8 65536 4096 cl8 2715 [
(2715,0x2f87755),(2725,0x2f97735),(2735,0x2f87716),(2745,0x2f876f7),
(2755,0x2f876d7),(2765,0x2f876b8),(2775,0x2f87699),(2785,0x2f7767a),
(2795,0x2f8765a),(2805,0x2f8763b),(2815,0x2f7761c),(2825,0x2f775fd),
(2835,0x2f875dd),(2845,0x2f775be),(2855,0x2f7759f),(2865,0x2f77580),
(2875,0x2f77561),(2885,0x2f77541),(2895,0x2f77522)] = true := by
  decide +kernel

private def c8_16 : run g8 8 65536 4096 cl8 2905 [
(2905,0x2f77503),(2915,0x2f774e4),(2925,0x2f774c5),(2935,0x2f774a6),
(2945,0x2f67487),(2955,0x2f67468),(2965,0x2f67449),(2975,0x2f6742a),
(2985,0x2f6740b),(2995,0x2f673ec),(3005,0x2f673cd),(3015,0x2f673ae),
(3025,0x2f6738f),(3035,0x2f67370),(3045,0x2f67351),(3055,0x2f67332),
(3065,0x2f67313),(3075,0x2f672f4),(3085,0x2f672d5)] = true := by
  decide +kernel

private def c8_17 : run g8 8 65536 4096 cl8 3095 [
(3095,0x2f672b6),(3105,0x2f57298),(3115,0x2f57279),(3125,0x2f5725a),
(3135,0x2f5723b),(3145,0x2f5721c),(3155,0x2f471fe),(3165,0x2f571df),
(3175,0x2f571c0),(3185,0x2f571a1),(3195,0x2f47183),(3205,0x2f47164),
(3215,0x2f57145),(3225,0x2f57126),(3235,0x2f47108),(3245,0x2f470e9),
(3255,0x2f570ca),(3265,0x2f470ac),(3275,0x2f4708d)] = true := by
  decide +kernel

private def c8_18 : run g8 8 65536 4096 cl8 3285 [
(3285,0x2f3706f),(3295,0x2f47050),(3305,0x2f47031),(3315,0x2f37013),
(3325,0x2f46ff4),(3335,0x2f36fd6),(3345,0x2f46fb7),(3355,0x2f36f99),
(3365,0x2f36f7a),(3375,0x2f36f5c),(3385,0x2f36f3d),(3395,0x2f36f1f),
(3405,0x2f36f00),(3415,0x2f36ee2),(3425,0x2f26ec4),(3435,0x2f36ea5),
(3445,0x2f26e87),(3455,0x2f36e68),(3465,0x2f26e4a)] = true := by
  decide +kernel

private def c8_19 : run g8 8 65536 4096 cl8 3475 [
(3475,0x2f26e2c),(3485,0x2f26e0d),(3495,0x2f26def),(3505,0x2f26dd1),
(3515,0x2f26db2),(3525,0x2f26d94),(3535,0x2f26d76),(3545,0x2f16d58),
(3555,0x2f26d39),(3565,0x2f26d1b),(3575,0x2f16cfd),(3585,0x2f16cdf),
(3595,0x2f16cc1),(3605,0x2f16ca2),(3615,0x2f16c84),(3625,0x2f16c66),
(3635,0x2f16c48),(3645,0x2f16c2a),(3655,0x2f06c0c)] = true := by
  decide +kernel

private def c8_20 : run g8 8 65536 4096 cl8 3665 [
(3665,0x2f06bee),(3675,0x2f06bd0),(3685,0x2f06bb2),(3695,0x2f06b94),
(3705,0x2f06b76),(3715,0x2ef6b58),(3725,0x2ef6b3a),(3735,0x2ef6b1c),
(3745,0x2ef6afe),(3755,0x2ef6ae0),(3765,0x2ef6ac2),(3775,0x2ef6aa4),
(3785,0x2ef6a86),(3795,0x2ef6a68),(3805,0x2ef6a4a),(3815,0x2ef6a2c),
(3825,0x2ef6a0e),(3835,0x2ef69f0),(3845,0x2ee69d3)] = true := by
  decide +kernel

private def c8_21 : run g8 8 65536 4096 cl8 3855 [
(3855,0x2ee69b5),(3865,0x2ee6997),(3875,0x2ee6979),(3885,0x2ef695b),
(3895,0x2ee693e),(3905,0x2ee6920),(3915,0x2ee6902),(3925,0x2ee68e4),
(3935,0x2ed68c7),(3945,0x2ee68a9),(3955,0x2ee688b),(3965,0x2ed686e),
(3975,0x2ed6850),(3985,0x2ed6832),(3995,0x2ed6815),(4005,0x2ed67f7),
(4015,0x2ed67d9),(4025,0x2ed67bc),(4035,0x2ed679e)] = true := by
  decide +kernel

private def c8_22 : run g8 8 65536 4096 cl8 4045 [
(4045,0x2ec6781),(4055,0x2ed6763),(4065,0x2ec6746),(4075,0x2ec6728),
(4085,0x2ec670b),(4095,0x2ec66ed),(4105,0x2ec66d0),(4115,0x2ec66b2),
(4125,0x2eb6695),(4135,0x2ec6677),(4145,0x2eb665a),(4155,0x2eb663d),
(4165,0x2eb661f),(4175,0x2eb6602),(4185,0x2eb65e4),(4195,0x2eb65c7),
(4205,0x2ea65aa),(4215,0x2eb658c),(4225,0x2eb656f)] = true := by
  decide +kernel

private def c8_23 : run g8 8 65536 4096 cl8 4235 [
(4235,0x2ea6552),(4245,0x2eb6534),(4255,0x2ea6517),(4265,0x2ea64fa),
(4275,0x2ea64dd),(4285,0x2e964c0),(4295,0x2ea64a2),(4305,0x2ea6485),
(4315,0x2e96468),(4325,0x2e9644b),(4335,0x2e9642e),(4345,0x2ea6410),
(4355,0x2e963f3),(4365,0x2e963d6),(4375,0x2e963b9),(4385,0x2e9639c),
(4395,0x2e9637f),(4405,0x2e86362),(4415,0x2e86345)] = true := by
  decide +kernel

private def c8_24 : run g8 8 65536 4096 cl8 4425 [
(4425,0x2e86328),(4435,0x2e8630b),(4445,0x2e862ee),(4455,0x2e862d1),
(4465,0x2e862b4),(4475,0x2e86297),(4485,0x2e7627a),(4495,0x2e7625d),
(4505,0x2e76240),(4515,0x2e76223),(4525,0x2e76206),(4535,0x2e761e9),
(4545,0x2e661cd),(4555,0x2e661b0),(4565,0x2e66193),(4575,0x2e66176),
(4585,0x2e76159),(4595,0x2e7613c),(4605,0x2e66120)] = true := by
  decide +kernel

private def c8_25 : run g8 8 65536 4096 cl8 4615 [
(4615,0x2e66103),(4625,0x2e660e6),(4635,0x2e660c9),(4645,0x2e560ad),
(4655,0x2e56090),(4665,0x2e66073),(4675,0x2e56057),(4685,0x2e5603a),
(4695,0x2e5601d),(4705,0x2e46001),(4715,0x2e55fe4),(4725,0x2e55fc7),
(4735,0x2e45fab),(4745,0x2e55f8e),(4755,0x2e45f72),(4765,0x2e45f55),
(4775,0x2e45f39),(4785,0x2e45f1c),(4795,0x2e35f00)] = true := by
  decide +kernel

private def c8_26 : run g8 8 65536 4096 cl8 4805 [
(4805,0x2e45ee3),(4815,0x2e35ec7),(4825,0x2e35eaa),(4835,0x2e35e8e),
(4845,0x2e35e71),(4855,0x2e35e55),(4865,0x2e35e38),(4875,0x2e35e1c),
(4885,0x2e25e00),(4895,0x2e35de3),(4905,0x2e25dc7),(4915,0x2e25dab),
(4925,0x2e25d8e),(4935,0x2e25d72),(4945,0x2e15d56),(4955,0x2e25d39),
(4965,0x2e15d1d),(4975,0x2e15d01),(4985,0x2e15ce5)] = true := by
  decide +kernel

private def c8_27 : run g8 8 65536 4096 cl8 4995 [
(4995,0x2e15cc8),(5005,0x2e15cac),(5015,0x2e15c90),(5025,0x2e05c74),
(5035,0x2e05c58),(5045,0x2e15c3b),(5055,0x2e05c1f),(5065,0x2e05c03),
(5075,0x2e05be7),(5085,0x2e05bcb),(5095,0x2e05baf),(5105,0x2df5b93),
(5115,0x2df5b77),(5125,0x2df5b5b),(5135,0x2df5b3f),(5145,0x2df5b23),
(5155,0x2de5b07),(5165,0x2de5aeb),(5175,0x2de5acf)] = true := by
  decide +kernel

private def c8_28 : run g8 8 65536 4096 cl8 5185 [
(5185,0x2de5ab3),(5195,0x2de5a97),(5205,0x2de5a7b),(5215,0x2de5a5f),
(5225,0x2de5a43),(5235,0x2de5a27),(5245,0x2de5a0b),(5255,0x2de59ef),
(5265,0x2dd59d4),(5275,0x2dd59b8),(5285,0x2dd599c),(5295,0x2dd5980),
(5305,0x2dd5964),(5315,0x2dc5949),(5325,0x2dc592d),(5335,0x2dc5911),
(5345,0x2dc58f5),(5355,0x2dc58da),(5365,0x2dc58be)] = true := by
  decide +kernel

private def c8_29 : run g8 8 65536 4096 cl8 5375 [
(5375,0x2dc58a2),(5385,0x2db5887),(5395,0x2db586b),(5405,0x2dc584f),
(5415,0x2db5834),(5425,0x2db5818),(5435,0x2db57fc),(5445,0x2db57e1),
(5455,0x2db57c5),(5465,0x2da57aa),(5475,0x2da578e),(5485,0x2da5773),
(5495,0x2da5757),(5505,0x2d9573c),(5515,0x2da5720),(5525,0x2d95705),
(5535,0x2da56e9),(5545,0x2d956ce),(5555,0x2d956b2),(5565,0x2d95697)] = true := by
  decide +kernel

private def c8_30 : run g8 8 65536 4096 cl8 5575 [
(5575,0x2d8567c),(5585,0x2d95660),(5595,0x2d85645),(5605,0x2d8562a),
(5615,0x2d8560e),(5625,0x2d855f3),(5635,0x2d755d8),(5645,0x2d855bc),
(5655,0x2d755a1),(5665,0x2d75586),(5675,0x2d8556a),(5685,0x2d7554f),
(5695,0x2d75534),(5705,0x2d65519),(5715,0x2d654fe),(5725,0x2d754e2),
(5735,0x2d654c7),(5745,0x2d654ac),(5755,0x2d65491),(5765,0x2d65476)] = true := by
  decide +kernel

private def c8_31 : run g8 8 65536 4096 cl8 5775 [
(5775,0x2d5545b),(5785,0x2d55440),(5795,0x2d55425),(5805,0x2d5540a),
(5815,0x2d553ee),(5825,0x2d553d3),(5835,0x2d553b8),(5845,0x2d5539d),
(5855,0x2d55382),(5865,0x2d55367),(5875,0x2d3534d),(5885,0x2d35332),
(5895,0x2d35317),(5905,0x2d352fc),(5915,0x2d352e1),(5925,0x2d352c6),
(5935,0x2d352ab),(5945,0x2d35290),(5955,0x2d35275),(5965,0x2d2525b)] = true := by
  decide +kernel

private def c8_32 : run g8 8 65536 4096 cl8 5975 [
(5975,0x2d25240),(5985,0x2d25225),(5995,0x2d2520a),(6005,0x2d251ef),
(6015,0x2d151d5),(6025,0x2d151ba),(6035,0x2d1519f),(6045,0x2d25184),
(6055,0x2d1516a),(6065,0x2d1514f),(6075,0x2d15134),(6085,0x2d0511a),
(6095,0x2d050ff),(6105,0x2d150e4),(6115,0x2d050ca),(6125,0x2d050af),
(6135,0x2cf5095),(6145,0x2cf507a),(6155,0x2cf5060),(6165,0x2cf5045)] = true := by
  decide +kernel

private def c8_33 : run g8 8 65536 4096 cl8 6175 [
(6175,0x2ce502b),(6185,0x2cf5010),(6195,0x2ce4ff6),(6205,0x2ce4fdb),
(6215,0x2ce4fc1),(6225,0x2ce4fa6),(6235,0x2ce4f8c),(6245,0x2ce4f71),
(6255,0x2cd4f57),(6265,0x2cd4f3d),(6275,0x2cd4f22),(6285,0x2cd4f08),
(6295,0x2cd4eed),(6305,0x2cd4ed3),(6315,0x2cc4eb9),(6325,0x2cc4e9f),
(6335,0x2cc4e84),(6345,0x2cc4e6a),(6355,0x2cb4e50),(6365,0x2cc4e35)] = true := by
  decide +kernel

private def c8_34 : run g8 8 65536 4096 cl8 6375 [
(6375,0x2cc4e1b),(6385,0x2cb4e01),(6395,0x2cb4de7),(6405,0x2ca4dcd),
(6415,0x2cb4db2),(6425,0x2cb4d98),(6435,0x2ca4d7e),(6445,0x2ca4d64),
(6455,0x2ca4d4a),(6465,0x2ca4d30),(6475,0x2c94d16),(6485,0x2c94cfc),
(6495,0x2c94ce2),(6505,0x2c94cc8),(6515,0x2c84cae),(6525,0x2c84c94),
(6535,0x2c84c7a),(6545,0x2c84c60),(6555,0x2c84c46),(6565,0x2c84c2c)] = true := by
  decide +kernel

private def c8_35 : run g8 8 65536 4096 cl8 6575 [
(6575,0x2c84c12),(6585,0x2c74bf8),(6595,0x2c74bde),(6605,0x2c74bc4),
(6615,0x2c74baa),(6625,0x2c64b91),(6635,0x2c64b77),(6645,0x2c64b5d),
(6655,0x2c64b43),(6665,0x2c64b29),(6675,0x2c64b0f),(6685,0x2c54af6),
(6695,0x2c54adc),(6705,0x2c54ac2),(6715,0x2c44aa9),(6725,0x2c54a8f),
(6735,0x2c54a75),(6745,0x2c54a5b),(6755,0x2c44a42),(6765,0x2c44a28)] = true := by
  decide +kernel

private def c8_36 : run g8 8 65536 4096 cl8 6775 [
(6775,0x2c34a0f),(6785,0x2c449f5),(6795,0x2c449db),(6805,0x2c349c2),
(6815,0x2c349a8),(6825,0x2c2498f),(6835,0x2c34975),(6845,0x2c2495c),
(6855,0x2c24942),(6865,0x2c24929),(6875,0x2c2490f),(6885,0x2c148f6),
(6895,0x2c248dc),(6905,0x2c148c3),(6915,0x2c148a9),(6925,0x2c14890),
(6935,0x2c04877),(6945,0x2c1485d),(6955,0x2c04844),(6965,0x2c0482b)] = true := by
  decide +kernel

private def c8_37 : run g8 8 65536 4096 cl8 6975 [
(6975,0x2c04811),(6985,0x2c047f8),(6995,0x2bf47df),(7005,0x2c047c5),
(7015,0x2bf47ac),(7025,0x2bf4793),(7035,0x2be477a),(7045,0x2bf4760),
(7055,0x2be4747),(7065,0x2be472e),(7075,0x2be4715),(7085,0x2bd46fc),
(7095,0x2bd46e3),(7105,0x2be46c9),(7115,0x2bd46b0),(7125,0x2bd4697),
(7135,0x2bd467e),(7145,0x2bc4665),(7155,0x2bc464c),(7165,0x2bc4633)] = true := by
  decide +kernel

private def c8_38 : run g8 8 65536 4096 cl8 7175 [
(7175,0x2bc461a),(7185,0x2bc4601),(7195,0x2bb45e8),(7205,0x2bb45cf),
(7215,0x2bb45b6),(7225,0x2bb459d),(7235,0x2bb4584),(7245,0x2bb456b),
(7255,0x2bb4552),(7265,0x2b9453a),(7275,0x2b94521),(7285,0x2b94508),
(7295,0x2b944ef),(7305,0x2b944d6),(7315,0x2b944bd),(7325,0x2b844a5),
(7335,0x2b8448c),(7345,0x2b84473),(7355,0x2b8445a),(7365,0x2b74442)] = true := by
  decide +kernel

private def c8_39 : run g8 8 65536 4096 cl8 7375 [
(7375,0x2b74429),(7385,0x2b84410),(7395,0x2b743f8),(7405,0x2b743df),
(7415,0x2b743c6),(7425,0x2b643ae),(7435,0x2b64395),(7445,0x2b6437c),
(7455,0x2b64364),(7465,0x2b6434b),(7475,0x2b54333),(7485,0x2b5431a),
(7495,0x2b54302),(7505,0x2b542e9),(7515,0x2b442d1),(7525,0x2b442b8),
(7535,0x2b442a0),(7545,0x2b44287),(7555,0x2b3426f),(7565,0x2b44256),
(7575,0x2b3423e)] = true := by
  decide +kernel

private def c8_40 : run g8 8 65536 4096 cl8 7585 [
(7585,0x2b34226),(7595,0x2b3420d),(7605,0x2b241f5),(7615,0x2b241dd),
(7625,0x2b241c4),(7635,0x2b241ac),(7645,0x2b14194),(7655,0x2b2417b),
(7665,0x2b14163),(7675,0x2b1414b),(7685,0x2b04133),(7695,0x2b0411b),
(7705,0x2b04102),(7715,0x2b040ea),(7725,0x2b040d2),(7735,0x2af40ba),
(7745,0x2af40a2),(7755,0x2af408a),(7765,0x2ae4072),(7775,0x2af4059),
(7785,0x2af4041)] = true := by
  decide +kernel

private def c8_41 : run g8 8 65536 4096 cl8 7795 [
(7795,0x2ae4029),(7805,0x2ae4011),(7815,0x2ae3ff9),(7825,0x2ae3fe1),
(7835,0x2ad3fc9),(7845,0x2ad3fb1),(7855,0x2ad3f99),(7865,0x2ad3f81),
(7875,0x2ac3f6a),(7885,0x2ab3f52),(7895,0x2ab3f3a),(7905,0x2ab3f22),
(7915,0x2ab3f0a),(7925,0x2ab3ef2),(7935,0x2ab3eda),(7945,0x2ab3ec2),
(7955,0x2aa3eab),(7965,0x2aa3e93),(7975,0x2aa3e7b),(7985,0x2aa3e63),
(7995,0x2a93e4c)] = true := by
  decide +kernel

private def c8_42 : run g8 8 65536 4096 cl8 8005 [
(8005,0x2a93e34),(8015,0x2a93e1c),(8025,0x2a83e05),(8035,0x2a83ded),
(8045,0x2a83dd5),(8055,0x2a73dbe),(8065,0x2a73da6),(8075,0x2a83d8e),
(8085,0x2a73d77),(8095,0x2a73d5f),(8105,0x2a63d48),(8115,0x2a63d30),
(8125,0x2a63d19),(8135,0x2a63d01),(8145,0x2a53cea),(8155,0x2a53cd2),
(8165,0x2a53cbb),(8175,0x2a53ca3),(8185,0x2a43c8c),(8195,0x2a53c74),
(8205,0x2a43c5d)] = true := by
  decide +kernel

private def c8_43 : run g8 8 65536 4096 cl8 8215 [
(8215,0x2a33c46),(8225,0x2a43c2e),(8235,0x2a33c17),(8245,0x2a33c00),
(8255,0x2a33be8),(8265,0x2a23bd1),(8275,0x2a23bba),(8285,0x2a23ba2),
(8295,0x2a23b8b),(8305,0x2a13b74),(8315,0x2a13b5d),(8325,0x2a13b45),
(8335,0x2a13b2e),(8345,0x2a13b17),(8355,0x2a03b00),(8365,0x2a03ae9),
(8375,0x29f3ad2),(8385,0x29f3abb),(8395,0x2a03aa3),(8405,0x29f3a8c),
(8415,0x29f3a75)] = true := by
  decide +kernel

private def c8_44 : run g8 8 65536 4096 cl8 8425 [
(8425,0x29f3a5e),(8435,0x29e3a47),(8445,0x29e3a30),(8455,0x29e3a19),
(8465,0x29e3a02),(8475,0x29d39eb),(8485,0x29d39d4),(8495,0x29d39bd),
(8505,0x29c39a7),(8515,0x29c3990),(8525,0x29c3979),(8535,0x29b3962),
(8545,0x29b394b),(8555,0x29b3934),(8565,0x29b391d),(8575,0x29a3907),
(8585,0x29a38f0),(8595,0x29a38d9),(8605,0x29a38c2),(8615,0x29938ac),
(8625,0x2993895)] = true := by
  decide +kernel

private def c8_45 : run g8 8 65536 4096 cl8 8635 [
(8635,0x299387e),(8645,0x2983868),(8655,0x2983851),(8665,0x298383a),
(8675,0x2973824),(8685,0x297380d),(8695,0x29837f6),(8705,0x29737e0),
(8715,0x29737c9),(8725,0x29637b3),(8735,0x296379c),(8745,0x2953786),
(8755,0x296376f),(8765,0x2953759),(8775,0x2953742),(8785,0x294372c),
(8795,0x2953715),(8805,0x29436ff),(8815,0x29336e9),(8825,0x29436d2),
(8835,0x29336bc),(8845,0x29336a5)] = true := by
  decide +kernel

private def c8_46 : run g8 8 65536 4096 cl8 8855 [
(8855,0x293368f),(8865,0x2923679),(8875,0x2933662),(8885,0x292364c),
(8895,0x2923636),(8905,0x2913620),(8915,0x2923609),(8925,0x29135f3),
(8935,0x29135dd),(8945,0x29035c7),(8955,0x29035b1),(8965,0x28f359b),
(8975,0x2903584),(8985,0x28f356e),(8995,0x28f3558),(9005,0x28f3542),
(9015,0x28e352c),(9025,0x28e3516),(9035,0x28e3500),(9045,0x28d34ea),
(9055,0x28d34d4),(9065,0x28d34be)] = true := by
  decide +kernel

private def c8_47 : run g8 8 65536 4096 cl8 9075 [
(9075,0x28c34a8),(9085,0x28c3492),(9095,0x28c347c),(9105,0x28c3466),
(9115,0x28c3450),(9125,0x28b343a),(9135,0x28a3425),(9145,0x28a340f),
(9155,0x28a33f9),(9165,0x28a33e3),(9175,0x28a33cd),(9185,0x28933b8),
(9195,0x28933a2),(9205,0x289338c),(9215,0x2893376),(9225,0x2883361),
(9235,0x288334b),(9245,0x2883335),(9255,0x2873320),(9265,0x287330a),
(9275,0x28732f4),(9285,0x28632df)] = true := by
  decide +kernel

private def c8_48 : run g8 8 65536 4096 cl8 9295 [
(9295,0x28632c9),(9305,0x28532b4),(9315,0x285329e),(9325,0x2853288),
(9335,0x2853273),(9345,0x285325d),(9355,0x2843248),(9365,0x2843232),
(9375,0x284321d),(9385,0x2833208),(9395,0x28331f2),(9405,0x28231dd),
(9415,0x28331c7),(9425,0x28231b2),(9435,0x281319d),(9445,0x2823187),
(9455,0x2813172),(9465,0x280315d),(9475,0x2813147),(9485,0x2803132),
(9495,0x280311d),(9505,0x27f3108)] = true := by
  decide +kernel

private def c8_49 : run g8 8 65536 4096 cl8 9515 [
(9515,0x28030f2),(9525,0x27f30dd),(9535,0x27f30c8),(9545,0x27e30b3),
(9555,0x27e309e),(9565,0x27d3089),(9575,0x27d3074),(9585,0x27d305e),
(9595,0x27d3049),(9605,0x27d3034),(9615,0x27c301f),(9625,0x27c300a),
(9635,0x27c2ff5),(9645,0x27b2fe0),(9655,0x27b2fcb),(9665,0x27b2fb6),
(9675,0x27b2fa1),(9685,0x27a2f8c),(9695,0x2792f78),(9705,0x2792f63),
(9715,0x2792f4e),(9725,0x2792f39)] = true := by
  decide +kernel

private def c8_50 : run g8 8 65536 4096 cl8 9735 [
(9735,0x2782f24),(9745,0x2782f0f),(9755,0x2772efb),(9765,0x2772ee6),
(9775,0x2772ed1),(9785,0x2772ebc),(9795,0x2762ea8),(9805,0x2762e93),
(9815,0x2762e7e),(9825,0x2762e69),(9835,0x2752e55),(9845,0x2752e40),
(9855,0x2742e2c),(9865,0x2742e17),(9875,0x2742e02),(9885,0x2732dee),
(9895,0x2732dd9),(9905,0x2722dc5),(9915,0x2732db0),(9925,0x2722d9c),
(9935,0x2722d87),(9945,0x2712d73),(9955,0x2712d5e)] = true := by
  decide +kernel

private def c8_51 : run g8 8 65536 4096 cl8 9965 [
(9965,0x2712d4a),(9975,0x2712d35),(9985,0x2702d21),(9995,0x26f2d0d),
(10005,0x2702cf8),(10015,0x26f2ce4),(10025,0x26e2cd0),(10035,0x26f2cbb),
(10045,0x26e2ca7),(10055,0x26d2c93),(10065,0x26d2c7f),(10075,0x26d2c6a),
(10085,0x26d2c56),(10095,0x26c2c42),(10105,0x26c2c2e),(10115,0x26b2c1a),
(10125,0x26c2c05),(10135,0x26b2bf1),(10145,0x26b2bdd),(10155,0x26a2bc9),
(10165,0x26a2bb5),(10175,0x26a2ba1),(10185,0x2692b8d)] = true := by
  decide +kernel

private def c8_52 : run g8 8 65536 4096 cl8 10195 [
(10195,0x2692b79),(10205,0x2682b65),(10215,0x2682b51),(10225,0x2682b3d),
(10235,0x2682b29),(10245,0x2672b15),(10255,0x2672b01),(10265,0x2672aed),
(10275,0x2662ada),(10285,0x2652ac6),(10295,0x2652ab2),(10305,0x2652a9e),
(10315,0x2652a8a),(10325,0x2652a76),(10335,0x2642a63),(10345,0x2632a4f),
(10355,0x2632a3b),(10365,0x2622a28),(10375,0x2622a14),(10385,0x2622a00),
(10395,0x26229ec),(10405,0x26129d9),(10415,0x26129c5)] = true := by
  decide +kernel

private def c8_53 : run g8 8 65536 4096 cl8 10425 [
(10425,0x26029b2),(10435,0x260299e),(10445,0x25f298b),(10455,0x2602977),
(10465,0x2602963),(10475,0x25f2950),(10485,0x25f293c),(10495,0x25e2929),
(10505,0x25d2916),(10515,0x25d2902),(10525,0x25d28ef),(10535,0x25d28db),
(10545,0x25c28c8),(10555,0x25b28b5),(10565,0x25c28a1),(10575,0x25b288e),
(10585,0x25a287b),(10595,0x25b2867),(10605,0x25a2854),(10615,0x2592841),
(10625,0x259282e),(10635,0x259281a),(10645,0x2592807),(10655,0x25827f4)] = true := by
  decide +kernel

private def c8_54 : run g8 8 65536 4096 cl8 10665 [
(10665,0x25827e1),(10675,0x25727ce),(10685,0x25727bb),(10695,0x25727a7),
(10705,0x2572794),(10715,0x2562781),(10725,0x256276e),(10735,0x255275b),
(10745,0x2552748),(10755,0x2552735),(10765,0x2542722),(10775,0x254270f),
(10785,0x25426fc),(10795,0x25326e9),(10805,0x25226d7),(10815,0x25226c4),
(10825,0x25226b1),(10835,0x251269e),(10845,0x251268b),(10855,0x2512678),
(10865,0x2502666),(10875,0x2502653),(10885,0x24f2640),(10895,0x24f262d)] = true := by
  decide +kernel

private def c8_55 : run g8 8 65536 4096 cl8 10905 [
(10905,0x24e261b),(10915,0x24e2608),(10925,0x24e25f5),(10935,0x24d25e3),
(10945,0x24d25d0),(10955,0x24d25bd),(10965,0x24c25ab),(10975,0x24c2598),
(10985,0x24b2586),(10995,0x24b2573),(11005,0x24b2560),(11015,0x24a254e),
(11025,0x24a253c),(11035,0x24a2529),(11045,0x2492517),(11055,0x2492504),
(11065,0x24824f2),(11075,0x24824df),(11085,0x24824cd),(11095,0x24724bb),
(11105,0x24724a8),(11115,0x2462496),(11125,0x2462484),(11135,0x2462471)] = true := by
  decide +kernel

private def c8_56 : run g8 8 65536 4096 cl8 11145 [
(11145,0x245245f),(11155,0x245244d),(11165,0x244243b),(11175,0x2442429),
(11185,0x2442416),(11195,0x2432404),(11205,0x24323f2),(11215,0x24223e0),
(11225,0x24223ce),(11235,0x24123bc),(11245,0x24123aa),(11255,0x2402398),
(11265,0x2402386),(11275,0x23f2374),(11285,0x23f2362),(11295,0x23f2350),
(11305,0x23e233e),(11315,0x23e232c),(11325,0x23e231a),(11335,0x23d2308),
(11345,0x23d22f6),(11355,0x23d22e4),(11365,0x23d22d2),(11375,0x23b22c1),
(11385,0x23b22af)] = true := by
  decide +kernel

private def c8_57 : run g8 8 65536 4096 cl8 11395 [
(11395,0x23b229d),(11405,0x23b228b),(11415,0x23b2279),(11425,0x2392268),
(11435,0x2392256),(11445,0x2392244),(11455,0x2382233),(11465,0x2382221),
(11475,0x238220f),(11485,0x23721fe),(11495,0x23721ec),(11505,0x23621db),
(11515,0x23621c9),(11525,0x23521b8),(11535,0x23521a6),(11545,0x2342195),
(11555,0x2342183),(11565,0x2332172),(11575,0x2342160),(11585,0x233214f),
(11595,0x233213d),(11605,0x232212c),(11615,0x231211b),(11625,0x2322109),
(11635,0x23120f8)] = true := by
  decide +kernel

private def c8_58 : run g8 8 65536 4096 cl8 11645 [
(11645,0x23020e7),(11655,0x22f20d6),(11665,0x23020c4),(11675,0x22f20b3),
(11685,0x22e20a2),(11695,0x22e2091),(11705,0x22e207f),(11715,0x22e206e),
(11725,0x22d205d),(11735,0x22c204c),(11745,0x22c203b),(11755,0x22b202a),
(11765,0x22b2019),(11775,0x22a2008),(11785,0x22a1ff7),(11795,0x22a1fe6),
(11805,0x2291fd5),(11815,0x2291fc4),(11825,0x2281fb3),(11835,0x2281fa2),
(11845,0x2281f91),(11855,0x2271f80),(11865,0x2271f6f),(11875,0x2271f5e),
(11885,0x2251f4e),(11895,0x2251f3d)] = true := by
  decide +kernel

private def c8_59 : run g8 8 65536 4096 cl8 11905 [
(11905,0x2251f2c),(11915,0x2251f1b),(11925,0x2241f0b),(11935,0x2231efa),
(11945,0x2231ee9),(11955,0x2231ed8),(11965,0x2221ec8),(11975,0x2221eb7),
(11985,0x2211ea7),(11995,0x2211e96),(12005,0x2211e85),(12015,0x2201e75),
(12025,0x2201e64),(12035,0x21f1e54),(12045,0x21f1e43),(12055,0x21e1e33),
(12065,0x21e1e22),(12075,0x21d1e12),(12085,0x21d1e01),(12095,0x21c1df1),
(12105,0x21b1de1),(12115,0x21c1dd0),(12125,0x21b1dc0),(12135,0x21a1db0),
(12145,0x21a1d9f),(12155,0x21a1d8f)] = true := by
  decide +kernel

private def c8_60 : run g8 8 65536 4096 cl8 12165 [
(12165,0x2191d7f),(12175,0x2181d6f),(12185,0x2181d5e),(12195,0x2181d4e),
(12205,0x2171d3e),(12215,0x2171d2e),(12225,0x2161d1e),(12235,0x2151d0e),
(12245,0x2161cfd),(12255,0x2151ced),(12265,0x2151cdd),(12275,0x2141ccd),
(12285,0x2141cbd),(12295,0x2131cad),(12305,0x2131c9d),(12315,0x2121c8d),
(12325,0x2121c7d),(12335,0x2121c6d),(12345,0x2101c5e),(12355,0x2101c4e),
(12365,0x20f1c3e),(12375,0x20f1c2e),(12385,0x20f1c1e),(12395,0x20f1c0e),
(12405,0x20d1bff),(12415,0x20d1bef),(12425,0x20d1bdf)] = true := by
  decide +kernel

private def c8_61 : run g8 8 65536 4096 cl8 12435 [
(12435,0x20d1bcf),(12445,0x20c1bc0),(12455,0x20b1bb0),(12465,0x20b1ba0),
(12475,0x20a1b91),(12485,0x20a1b81),(12495,0x2091b72),(12505,0x2091b62),
(12515,0x2091b52),(12525,0x2081b43),(12535,0x2081b33),(12545,0x2071b24),
(12555,0x2071b14),(12565,0x2061b05),(12575,0x2051af6),(12585,0x2051ae6),
(12595,0x2041ad7),(12605,0x2041ac7),(12615,0x2041ab8),(12625,0x2031aa9),
(12635,0x2031a99),(12645,0x2021a8a),(12655,0x2011a7b),(12665,0x2011a6c),
(12675,0x2011a5c),(12685,0x2001a4d),(12695,0x2001a3e)] = true := by
  decide +kernel

private def c8_62 : run g8 8 65536 4096 cl8 12705 [
(12705,0x1ff1a2f),(12715,0x1fe1a20),(12725,0x1fe1a11),(12735,0x1fd1a02),
(12745,0x1fd19f3),(12755,0x1fd19e3),(12765,0x1fc19d4),(12775,0x1fc19c5),
(12785,0x1fb19b6),(12795,0x1fb19a7),(12805,0x1fb1998),(12815,0x1f9198a),
(12825,0x1f9197b),(12835,0x1f8196c),(12845,0x1f8195d),(12855,0x1f8194e),
(12865,0x1f7193f),(12875,0x1f71930),(12885,0x1f61922),(12895,0x1f51913),
(12905,0x1f51904),(12915,0x1f518f5),(12925,0x1f418e7),(12935,0x1f318d8),
(12945,0x1f318c9),(12955,0x1f218bb),(12965,0x1f218ac),(12975,0x1f2189d)] = true := by
  decide +kernel

private def c8_63 : run g8 8 65536 4096 cl8 12985 [
(12985,0x1f1188f),(12995,0x1f11880),(13005,0x1f01872),(13015,0x1f01863),
(13025,0x1ef1855),(13035,0x1ef1846),(13045,0x1ee1838),(13055,0x1ee1829),
(13065,0x1ed181b),(13075,0x1ec180d),(13085,0x1ec17fe),(13095,0x1eb17f0),
(13105,0x1ea17e2),(13115,0x1ea17d3),(13125,0x1ea17c5),(13135,0x1e917b7),
(13145,0x1e817a9),(13155,0x1e8179a),(13165,0x1e8178c),(13175,0x1e7177e),
(13185,0x1e61770),(13195,0x1e61762),(13205,0x1e61753),(13215,0x1e51745),
(13225,0x1e51737),(13235,0x1e41729),(13245,0x1e3171b),(13255,0x1e3170d),
(13265,0x1e216ff)] = true := by
  decide +kernel

private def c8_64 : run g8 8 65536 4096 cl8 13275 [
(13275,0x1e216f1),(13285,0x1e116e3),(13295,0x1e116d5),(13305,0x1e116c7),
(13315,0x1df16ba),(13325,0x1df16ac),(13335,0x1de169e),(13345,0x1de1690),
(13355,0x1de1682),(13365,0x1dd1674),(13375,0x1dc1667),(13385,0x1dc1659),
(13395,0x1dc164b),(13405,0x1da163e),(13415,0x1da1630),(13425,0x1da1622),
(13435,0x1d91615),(13445,0x1d91607),(13455,0x1d815f9),(13465,0x1d715ec),
(13475,0x1d715de),(13485,0x1d615d1),(13495,0x1d615c3),(13505,0x1d515b6),
(13515,0x1d515a8),(13525,0x1d4159b),(13535,0x1d4158d),(13545,0x1d31580),
(13555,0x1d21573),(13565,0x1d21565)] = true := by
  decide +kernel

private def c8_65 : run g8 8 65536 4096 cl8 13575 [
(13575,0x1d11558),(13585,0x1d1154b),(13595,0x1d1153d),(13605,0x1d01530),
(13615,0x1cf1523),(13625,0x1ce1516),(13635,0x1cf1508),(13645,0x1ce14fb),
(13655,0x1cd14ee),(13665,0x1cc14e1),(13675,0x1cc14d4),(13685,0x1cb14c7),
(13695,0x1ca14ba),(13705,0x1ca14ad),(13715,0x1c914a0),(13725,0x1ca1492),
(13735,0x1c91485),(13745,0x1c81479),(13755,0x1c7146c),(13765,0x1c7145f),
(13775,0x1c61452),(13785,0x1c61445),(13795,0x1c51438),(13805,0x1c5142b),
(13815,0x1c4141e),(13825,0x1c41411),(13835,0x1c31405),(13845,0x1c213f8),
(13855,0x1c213eb),(13865,0x1c213de),(13875,0x1c113d2)] = true := by
  decide +kernel

private def c8_66 : run g8 8 65536 4096 cl8 13885 [
(13885,0x1c013c5),(13895,0x1c013b8),(13905,0x1bf13ac),(13915,0x1bf139f),
(13925,0x1be1393),(13935,0x1bd1386),(13945,0x1bc137a),(13955,0x1bc136d),
(13965,0x1bc1360),(13975,0x1bb1354),(13985,0x1ba1348),(13995,0x1ba133b),
(14005,0x1b9132f),(14015,0x1b91322),(14025,0x1b81316),(14035,0x1b7130a),
(14045,0x1b712fd),(14055,0x1b612f1),(14065,0x1b612e5),(14075,0x1b612d8),
(14085,0x1b512cc),(14095,0x1b412c0),(14105,0x1b312b4),(14115,0x1b412a7),
(14125,0x1b3129b),(14135,0x1b2128f),(14145,0x1b11283),(14155,0x1b11277),
(14165,0x1b0126b),(14175,0x1af125f),(14185,0x1af1253),(14195,0x1ae1247)] = true := by
  decide +kernel

private def c8_67 : run g8 8 65536 4096 cl8 14205 [
(14205,0x1ae123b),(14215,0x1ad122f),(14225,0x1ad1223),(14235,0x1ac1217),
(14245,0x1ac120b),(14255,0x1ab11ff),(14265,0x1ab11f3),(14275,0x1aa11e7),
(14285,0x1a911dc),(14295,0x1a811d0),(14305,0x1a811c4),(14315,0x1a811b8),
(14325,0x1a711ac),(14335,0x1a611a1),(14345,0x1a61195),(14355,0x1a61189),
(14365,0x1a4117e),(14375,0x1a41172),(14385,0x1a41166),(14395,0x1a3115b),
(14405,0x1a3114f),(14415,0x1a21144),(14425,0x1a11138),(14435,0x1a0112d),
(14445,0x1a01121),(14455,0x19f1116),(14465,0x19f110a),(14475,0x19e10ff),
(14485,0x19d10f4),(14495,0x19d10e8),(14505,0x19c10dd),(14515,0x19c10d1),
(14525,0x19b10c6),(14535,0x19b10bb)] = true := by
  decide +kernel

private def c8_68 : run g8 8 65536 4096 cl8 14545 [
(14545,0x19a10b0),(14555,0x19a10a4),(14565,0x1991099),(14575,0x198108e),
(14585,0x1971083),(14595,0x1971078),(14605,0x197106c),(14615,0x1961061),
(14625,0x1961056),(14635,0x195104b),(14645,0x1941040),(14655,0x1941035),
(14665,0x193102a),(14675,0x192101f),(14685,0x1921014),(14695,0x1911009),
(14705,0x1910ffe),(14715,0x1900ff3),(14725,0x1900fe8),(14735,0x18f0fdd),
(14745,0x18e0fd3),(14755,0x18d0fc8),(14765,0x18d0fbd),(14775,0x18d0fb2),
(14785,0x18c0fa7),(14795,0x18b0f9d),(14805,0x18b0f92),(14815,0x18a0f87),
(14825,0x1890f7d),(14835,0x1890f72),(14845,0x1890f67),(14855,0x1870f5d),
(14865,0x1870f52),(14875,0x1860f48),(14885,0x1860f3d)] = true := by
  decide +kernel

private def c8_69 : run g8 8 65536 4096 cl8 14895 [
(14895,0x1860f32),(14905,0x1850f28),(14915,0x1850f1d),(14925,0x1830f13),
(14935,0x1820f09),(14945,0x1820efe),(14955,0x1810ef4),(14965,0x1810ee9),
(14975,0x1800edf),(14985,0x17f0ed5),(14995,0x1800eca),(15005,0x17f0ec0),
(15015,0x17e0eb6),(15025,0x17e0eab),(15035,0x17d0ea1),(15045,0x17c0e97),
(15055,0x17b0e8d),(15065,0x17b0e83),(15075,0x17a0e79),(15085,0x17a0e6e),
(15095,0x1790e64),(15105,0x1790e5a),(15115,0x1780e50),(15125,0x1770e46),
(15135,0x1770e3c),(15145,0x1760e32),(15155,0x1760e28),(15165,0x1750e1e),
(15175,0x1740e14),(15185,0x1740e0a),(15195,0x1730e00),(15205,0x1730df6),
(15215,0x1710ded),(15225,0x1710de3),(15235,0x1710dd9),(15245,0x1700dcf),
(15255,0x1700dc5)] = true := by
  decide +kernel

private def c8_70 : run g8 8 65536 4096 cl8 15265 [
(15265,0x16e0dbc),(15275,0x16e0db2),(15285,0x16e0da8),(15295,0x16d0d9e),
(15305,0x16c0d95),(15315,0x16c0d8b),(15325,0x16c0d81),(15335,0x16a0d78),
(15345,0x16a0d6e),(15355,0x1690d65),(15365,0x1690d5b),(15375,0x1680d52),
(15385,0x1680d48),(15395,0x1670d3f),(15405,0x1670d35),(15415,0x1650d2c),
(15425,0x1650d22),(15435,0x1640d19),(15445,0x1640d0f),(15455,0x1630d06),
(15465,0x1620cfd),(15475,0x1630cf3),(15485,0x1620cea),(15495,0x1610ce1),
(15505,0x1600cd8),(15515,0x1600cce),(15525,0x15f0cc5),(15535,0x15e0cbc),
(15545,0x15e0cb3),(15555,0x15d0caa),(15565,0x15d0ca0),(15575,0x15c0c97),
(15585,0x15c0c8e),(15595,0x15b0c85),(15605,0x15a0c7c),(15615,0x15a0c73),
(15625,0x1590c6a),(15635,0x1580c61),(15645,0x1580c58),(15655,0x1570c4f)] = true := by
  decide +kernel

private def c8_71 : run g8 8 65536 4096 cl8 15665 [
(15665,0x1570c46),(15675,0x1560c3d),(15685,0x1560c34),(15695,0x1550c2b),
(15705,0x1540c23),(15715,0x1530c1a),(15725,0x1530c11),(15735,0x1520c08),
(15745,0x1520bff),(15755,0x1510bf7),(15765,0x1500bee),(15775,0x1500be5),
(15785,0x1500bdc),(15795,0x14e0bd4),(15805,0x14e0bcb),(15815,0x14e0bc2),
(15825,0x14d0bba),(15835,0x14c0bb1),(15845,0x14b0ba9),(15855,0x14b0ba0),
(15865,0x14b0b97),(15875,0x14a0b8f),(15885,0x14a0b86),(15895,0x1490b7e),
(15905,0x1470b76),(15915,0x1470b6d),(15925,0x1460b65),(15935,0x1460b5c),
(15945,0x1450b54),(15955,0x1440b4c),(15965,0x1440b43),(15975,0x1440b3b),
(15985,0x1430b33),(15995,0x1430b2a),(16005,0x1420b22),(16015,0x1410b1a),
(16025,0x1400b12),(16035,0x1400b09),(16045,0x1400b01),(16055,0x13f0af9),
(16065,0x13e0af1),(16075,0x13d0ae9),(16085,0x13d0ae1)] = true := by
  decide +kernel

private def c8_72 : run g8 8 65536 4096 cl8 16095 [
(16095,0x13d0ad8),(16105,0x13c0ad0),(16115,0x13c0ac8),(16125,0x13b0ac0),
(16135,0x13a0ab8),(16145,0x13a0ab0),(16155,0x1390aa8),(16165,0x1390aa0),
(16175,0x1380a98),(16185,0x1370a91),(16195,0x1360a89),(16205,0x1360a81),
(16215,0x1350a79),(16225,0x1350a71),(16235,0x1340a69),(16245,0x1340a61),
(16255,0x1320a5a),(16265,0x1320a52),(16275,0x1320a4a),(16285,0x1310a42),
(16295,0x1300a3b),(16305,0x1300a33),(16315,0x1300a2b),(16325,0x12e0a24),
(16335,0x12e0a1c),(16345,0x12e0a14),(16355,0x12d0a0d),(16365,0x12d0a05),
(16375,0x12b09fe),(16385,0x12b09f6),(16395,0x12a09ef),(16405,0x12a09e7),
(16415,0x12909e0),(16425,0x12909d8),(16435,0x12809d1),(16445,0x12809c9),
(16455,0x12709c2),(16465,0x12609bb),(16475,0x12609b3),(16485,0x12509ac),
(16495,0x12409a5),(16505,0x124099d),(16515,0x1230996),(16525,0x122098f),
(16535,0x1230987),(16545,0x1220980)] = true := by
  decide +kernel

private def c8_73 : run g8 8 65536 4096 cl8 16555 [
(16555,0x1210979),(16565,0x1200972),(16575,0x11f096b),(16585,0x1200963),
(16595,0x11f095c),(16605,0x11e0955),(16615,0x11d094e),(16625,0x11d0947),
(16635,0x11c0940),(16645,0x11b0939),(16655,0x11b0932),(16665,0x11a092b),
(16675,0x11a0924),(16685,0x119091d),(16695,0x1180916),(16705,0x118090f),
(16715,0x1170908),(16725,0x1170901),(16735,0x11608fa),(16745,0x11608f3),
(16755,0x11608ec),(16765,0x11508e5),(16775,0x11408df),(16785,0x11308d8),
(16795,0x11308d1),(16805,0x11308ca),(16815,0x11108c4),(16825,0x11108bd),
(16835,0x11108b6),(16845,0x11008af),(16855,0x10f08a9),(16865,0x10f08a2),
(16875,0x10f089b),(16885,0x10d0895),(16895,0x10d088e),(16905,0x10c0888),
(16915,0x10c0881),(16925,0x10c087a),(16935,0x10b0874),(16945,0x10b086d),
(16955,0x1090867),(16965,0x1090860),(16975,0x108085a),(16985,0x1080853),
(16995,0x107084d),(17005,0x1060847),(17015,0x1060840),(17025,0x105083a),
(17035,0x1050833),(17045,0x105082d),(17055,0x1040827)] = true := by
  decide +kernel

private def c8_74 : run g8 8 65536 4096 cl8 17065 [
(17065,0x1040820),(17075,0x103081a),(17085,0x1020814),(17095,0x101080e),
(17105,0x1010807),(17115,0x1010801),(17125,0x10007fb)] = true := by
  decide +kernel

private def c8_75 : run g8 8 4096 256 cl8 17135 [
(17135,0xff7f5),(17145,0xff7ee),(17155,0xff7e8),(17165,0xfe7e2),
(17175,0xfd7dc),(17185,0xfc7d6),(17195,0xfc7d0),(17205,0xfb7ca),
(17215,0xfb7c4),(17225,0xfa7be),(17235,0xf97b8),(17245,0xf97b2),
(17255,0xf87ac),(17265,0xf87a6),(17275,0xf77a0),(17285,0xf779a),
(17295,0xf6794),(17305,0xf678e),(17315,0xf5788),(17325,0xf5782),
(17335,0xf477c),(17345,0xf4776),(17355,0xf4770),(17365,0xf276b),
(17375,0xf2765),(17385,0xf175f),(17395,0xf1759),(17405,0xf0754),
(17415,0xf074e),(17425,0xef748),(17435,0xef742),(17445,0xee73d),
(17455,0xee737),(17465,0xed731),(17475,0xec72c),(17485,0xec726),
(17495,0xec720),(17505,0xeb71b),(17515,0xeb715),(17525,0xea710),
(17535,0xe970a),(17545,0xe8705),(17555,0xe86ff),(17565,0xe76fa),
(17575,0xe76f4),(17585,0xe66ef),(17595,0xe66e9),(17605,0xe56e4),
(17615,0xe56de),(17625,0xe46d9),(17635,0xe36d4),(17645,0xe36ce),
(17655,0xe36c9),(17665,0xe36c3),(17675,0xe26be),(17685,0xe16b9),
(17695,0xe16b3),(17705,0xe06ae)] = true := by
  decide +kernel

private def c8_76 : run g8 8 4096 256 cl8 17715 [
(17715,0xe06a9),(17725,0xdf6a4),(17735,0xdf69e),(17745,0xde699),
(17755,0xde694),(17765,0xdd68f),(17775,0xdc68a),(17785,0xdc684),
(17795,0xdc67f),(17805,0xdb67a),(17815,0xda675),(17825,0xda670),
(17835,0xd966b),(17845,0xd9666),(17855,0xd8661),(17865,0xd765c),
(17875,0xd7657),(17885,0xd6652),(17895,0xd664d),(17905,0xd5648),
(17915,0xd5643),(17925,0xd463e),(17935,0xd4639),(17945,0xd3634),
(17955,0xd362f),(17965,0xd362a),(17975,0xd2625),(17985,0xd2620),
(17995,0xd161b),(18005,0xd1616),(18015,0xd0612),(18025,0xcf60d),
(18035,0xcf608),(18045,0xcf603),(18055,0xcf5fe),(18065,0xcd5fa),
(18075,0xcd5f5),(18085,0xcd5f0),(18095,0xcd5eb),(18105,0xcb5e7),
(18115,0xcb5e2),(18125,0xcb5dd),(18135,0xca5d9),(18145,0xca5d4),
(18155,0xca5cf),(18165,0xc85cb),(18175,0xc85c6),(18185,0xc75c2),
(18195,0xc75bd),(18205,0xc75b8),(18215,0xc65b4),(18225,0xc65af),
(18235,0xc55ab),(18245,0xc55a6),(18255,0xc45a2),(18265,0xc459d),
(18275,0xc3599),(18285,0xc3594),(18295,0xc2590),(18305,0xc258b),
(18315,0xc1587),(18325,0xc0583),(18335,0xc157e),(18345,0xc057a)] = true := by
  decide +kernel

private def c8_77 : run g8 8 4096 256 cl8 18355 [
(18355,0xc0575),(18365,0xbf571),(18375,0xbe56d),(18385,0xbe568),
(18395,0xbe564),(18405,0xbd560),(18415,0xbc55c),(18425,0xbc557),
(18435,0xbc553),(18445,0xbb54f),(18455,0xba54b),(18465,0xba546),
(18475,0xba542),(18485,0xb953e),(18495,0xb853a),(18505,0xb8536),
(18515,0xb8531),(18525,0xb852d),(18535,0xb7529),(18545,0xb6525),
(18555,0xb6521),(18565,0xb551d),(18575,0xb5519),(18585,0xb4515),
(18595,0xb4511),(18605,0xb450c),(18615,0xb4508),(18625,0xb3504),
(18635,0xb3500),(18645,0xb24fc),(18655,0xb24f8),(18665,0xb14f4),
(18675,0xb14f0),(18685,0xb04ed),(18695,0xaf4e9),(18705,0xaf4e5),
(18715,0xae4e1),(18725,0xae4dd),(18735,0xae4d9),(18745,0xad4d5),
(18755,0xad4d1),(18765,0xad4cd),(18775,0xad4c9),(18785,0xab4c6),
(18795,0xab4c2),(18805,0xab4be),(18815,0xaa4ba),(18825,0xaa4b6),
(18835,0xa94b3),(18845,0xa94af),(18855,0xa94ab),(18865,0xa84a7),
(18875,0xa74a4),(18885,0xa74a0),(18895,0xa749c),(18905,0xa6499),
(18915,0xa6495),(18925,0xa6491),(18935,0xa548e),(18945,0xa548a),
(18955,0xa4486),(18965,0xa3483),(18975,0xa347f),(18985,0xa347b)] = true := by
  decide +kernel

private def c8_78 : run g8 8 4096 256 cl8 18995 [
(18995,0xa2478),(19005,0xa2474),(19015,0xa1471),(19025,0xa146d),
(19035,0xa046a),(19045,0xa0466),(19055,0x9f463),(19065,0xa045f),
(19075,0x9f45c),(19085,0x9f458),(19095,0x9e455),(19105,0x9e451),
(19115,0x9d44e),(19125,0x9d44a),(19135,0x9c447),(19145,0x9d443),
(19155,0x9c440),(19165,0x9b43d),(19175,0x9b439),(19185,0x9a436),
(19195,0x9b432),(19205,0x9a42f),(19215,0x9942c),(19225,0x99428),
(19235,0x98425),(19245,0x98422),(19255,0x9841e),(19265,0x9741b),
(19275,0x97418),(19285,0x97414),(19295,0x96411),(19305,0x9640e),
(19315,0x9540b),(19325,0x95407),(19335,0x95404),(19345,0x94401),
(19355,0x943fe),(19365,0x933fb),(19375,0x933f7),(19385,0x933f4),
(19395,0x923f1),(19405,0x923ee),(19415,0x913eb),(19425,0x913e8),
(19435,0x903e5),(19445,0x913e1),(19455,0x903de),(19465,0x903db),
(19475,0x8f3d8),(19485,0x8f3d5),(19495,0x8e3d2),(19505,0x8e3cf),
(19515,0x8d3cc),(19525,0x8d3c9),(19535,0x8d3c6),(19545,0x8c3c3),
(19555,0x8c3c0),(19565,0x8b3bd),(19575,0x8b3ba),(19585,0x8b3b7),
(19595,0x8a3b4),(19605,0x8a3b1),(19615,0x8a3ae),(19625,0x893ab)] = true := by
  decide +kernel

private def c8_79 : run g8 8 4096 256 cl8 19635 [
(19635,0x893a8),(19645,0x893a5),(19655,0x893a2),(19665,0x8839f),
(19675,0x8839c),(19685,0x8739a),(19695,0x86397),(19705,0x86394),
(19715,0x86391),(19725,0x8638e),(19735,0x8638b),(19745,0x85388),
(19755,0x84386),(19765,0x84383),(19775,0x84380),(19785,0x8437d),
(19795,0x8437a),(19805,0x82378),(19815,0x82375),(19825,0x82372),
(19835,0x8236f),(19845,0x8136d),(19855,0x8136a),(19865,0x81367),
(19875,0x81364),(19885,0x80362),(19895,0x8035f),(19905,0x8035c),
(19915,0x7f35a),(19925,0x7f357),(19935,0x7f354),(19945,0x7e352),
(19955,0x7e34f),(19965,0x7e34c),(19975,0x7d34a),(19985,0x7d347),
(19995,0x7d344),(20005,0x7c342),(20015,0x7c33f),(20025,0x7b33d),
(20035,0x7b33a),(20045,0x7a338),(20055,0x7a335),(20065,0x7a332),
(20075,0x79330),(20085,0x7a32d),(20095,0x7932b),(20105,0x79328),
(20115,0x78326),(20125,0x78323),(20135,0x77321),(20145,0x7831e),
(20155,0x7731c),(20165,0x77319),(20175,0x76317),(20185,0x76314),
(20195,0x76312),(20205,0x7630f),(20215,0x7530d),(20225,0x7430b),
(20235,0x75308),(20245,0x74306),(20255,0x74303),(20265,0x73301)] = true := by
  decide +kernel

private def c8_80 : run g8 8 4096 256 cl8 20275 [
(20275,0x732ff),(20285,0x732fc),(20295,0x722fa),(20305,0x732f7),
(20315,0x722f5),(20325,0x712f3),(20335,0x722f0),(20345,0x712ee),
(20355,0x702ec),(20365,0x712e9),(20375,0x702e7),(20385,0x6f2e5),
(20395,0x6f2e3),(20405,0x6f2e0),(20415,0x6f2de),(20425,0x6e2dc),
(20435,0x6f2d9),(20445,0x6e2d7),(20455,0x6d2d5),(20465,0x6d2d3),
(20475,0x6d2d0),(20485,0x6d2ce),(20495,0x6c2cc),(20505,0x6c2ca),
(20515,0x6b2c8),(20525,0x6c2c5),(20535,0x6b2c3),(20545,0x6b2c1),
(20555,0x6a2bf),(20565,0x6a2bd),(20575,0x6a2ba),(20585,0x6a2b8),
(20595,0x692b6),(20605,0x692b4),(20615,0x692b2),(20625,0x682b0),
(20635,0x682ae),(20645,0x672ac),(20655,0x682a9),(20665,0x682a7),
(20675,0x672a5),(20685,0x672a3),(20695,0x662a1),(20705,0x6629f),
(20715,0x6629d),(20725,0x6529b),(20735,0x65299),(20745,0x65297),
(20755,0x64295),(20765,0x64293),(20775,0x64291),(20785,0x6328f),
(20795,0x6328d),(20805,0x6328b),(20815,0x63289),(20825,0x62287),
(20835,0x62285),(20845,0x62283),(20855,0x62281),(20865,0x6127f),
(20875,0x6127d),(20885,0x6127b),(20895,0x61279),(20905,0x60277)] = true := by
  decide +kernel

private def c8_81 : run g8 8 4096 256 cl8 20915 [
(20915,0x60275),(20925,0x60273),(20935,0x60271),(20945,0x6026f),
(20955,0x5f26d),(20965,0x5f26b),(20975,0x5f269),(20985,0x5e268),
(20995,0x5e266),(21005,0x5e264),(21015,0x5e262),(21025,0x5d260),
(21035,0x5d25e),(21045,0x5d25c),(21055,0x5d25a),(21065,0x5c259),
(21075,0x5c257),(21085,0x5c255),(21095,0x5c253),(21105,0x5c251),
(21115,0x5c24f),(21125,0x5a24e),(21135,0x5a24c),(21145,0x5a24a),
(21155,0x5a248),(21165,0x5a246),(21175,0x59245),(21185,0x59243),
(21195,0x59241),(21205,0x5923f),(21215,0x5823e),(21225,0x5823c),
(21235,0x5823a),(21245,0x58238),(21255,0x57237),(21265,0x57235),
(21275,0x57233),(21285,0x57231),(21295,0x56230),(21305,0x5622e),
(21315,0x5622c),(21325,0x5622b),(21335,0x56229),(21345,0x56227),
(21355,0x55226),(21365,0x55224),(21375,0x55222),(21385,0x54221),
(21395,0x5421f),(21405,0x5421d),(21415,0x5321c),(21425,0x5421a),
(21435,0x54218),(21445,0x53217),(21455,0x53215),(21465,0x53213),
(21475,0x52212),(21485,0x52210),(21495,0x5220f),(21505,0x5220d),
(21515,0x5220b),(21525,0x5120a),(21535,0x51208),(21545,0x50207)] = true := by
  decide +kernel

private def c8_82 : run g8 8 4096 256 cl8 21555 [
(21555,0x51205),(21565,0x50204),(21575,0x50202),(21585,0x50200),
(21595,0x501ff),(21605,0x501fd),(21615,0x4f1fc),(21625,0x4f1fa),
(21635,0x4e1f9),(21645,0x4f1f7),(21655,0x4e1f6),(21665,0x4e1f4),
(21675,0x4e1f3),(21685,0x4e1f1),(21695,0x4d1f0),(21705,0x4d1ee),
(21715,0x4d1ed),(21725,0x4d1eb),(21735,0x4c1ea),(21745,0x4d1e8),
(21755,0x4c1e7),(21765,0x4c1e5),(21775,0x4c1e4),(21785,0x4c1e2),
(21795,0x4b1e1),(21805,0x4c1df),(21815,0x4b1de),(21825,0x4a1dd),
(21835,0x4b1db),(21845,0x4a1da),(21855,0x4a1d8),(21865,0x4a1d7),
(21875,0x4a1d5),(21885,0x491d4),(21895,0x491d3),(21905,0x491d1),
(21915,0x491d0),(21925,0x491ce),(21935,0x481cd),(21945,0x481cc),
(21955,0x481ca),(21965,0x481c9),(21975,0x471c8),(21985,0x481c6),
(21995,0x471c5),(22005,0x471c3),(22015,0x471c2),(22025,0x461c1),
(22035,0x471bf),(22045,0x461be),(22055,0x461bd),(22065,0x461bb),
(22075,0x461ba),(22085,0x451b9),(22095,0x461b7),(22105,0x451b6),
(22115,0x451b5),(22125,0x451b3),(22135,0x451b2),(22145,0x441b1),
(22155,0x441b0),(22165,0x441ae),(22175,0x441ad),(22185,0x431ac)] = true := by
  decide +kernel

private def c8_83 : run g8 8 4096 256 cl8 22195 [
(22195,0x441aa),(22205,0x431a9),(22215,0x431a8),(22225,0x421a7),
(22235,0x431a5),(22245,0x431a4),(22255,0x421a3),(22265,0x421a2),
(22275,0x421a0),(22285,0x4219f),(22295,0x4119e),(22305,0x4119d),
(22315,0x4219b),(22325,0x4119a),(22335,0x41199),(22345,0x40198),
(22355,0x40197),(22365,0x41195),(22375,0x40194),(22385,0x40193),
(22395,0x3f192),(22405,0x3f191),(22415,0x4018f),(22425,0x3f18e),
(22435,0x3f18d),(22445,0x3f18c),(22455,0x3e18b),(22465,0x3e18a),
(22475,0x3f188),(22485,0x3e187),(22495,0x3e186),(22505,0x3e185),
(22515,0x3d184),(22525,0x3d183),(22535,0x3e181),(22545,0x3d180),
(22555,0x3d17f),(22565,0x3d17e),(22575,0x3c17d),(22585,0x3c17c),
(22595,0x3c17b),(22605,0x3c17a),(22615,0x3c178),(22625,0x3c177),
(22635,0x3c176),(22645,0x3b175),(22655,0x3b174),(22665,0x3b173),
(22675,0x3b172),(22685,0x3a171),(22695,0x3a170),(22705,0x3a16f),
(22715,0x3b16d),(22725,0x3a16c),(22735,0x3a16b),(22745,0x3a16a),
(22755,0x3a169),(22765,0x3a168),(22775,0x39167),(22785,0x39166),
(22795,0x39165),(22805,0x39164),(22815,0x38163),(22825,0x38162)] = true := by
  decide +kernel

private def c8_84 : run g8 8 4096 256 cl8 22835 [
(22835,0x38161),(22845,0x38160),(22855,0x3815f),(22865,0x3815e),
(22875,0x3715d),(22885,0x3715c),(22895,0x3715b),(22905,0x3715a),
(22915,0x37159),(22925,0x37158),(22935,0x36157),(22945,0x36156),
(22955,0x36155),(22965,0x36154),(22975,0x36153),(22985,0x36152),
(22995,0x36151),(23005,0x35150),(23015,0x3514f),(23025,0x3514e),
(23035,0x3514d),(23045,0x3514c),(23055,0x3514b),(23065,0x3514a),
(23075,0x35149),(23085,0x34148),(23095,0x34147),(23105,0x34146),
(23115,0x34145),(23125,0x34144),(23135,0x34143),(23145,0x34142),
(23155,0x34141),(23165,0x34140),(23175,0x3413f),(23185,0x3313f),
(23195,0x3313e),(23205,0x3213d),(23215,0x3213c),(23225,0x3213b),
(23235,0x3213a),(23245,0x32139),(23255,0x32138),(23265,0x32137),
(23275,0x32136),(23285,0x32135),(23295,0x31135),(23305,0x31134),
(23315,0x31133),(23325,0x31132),(23335,0x31131),(23345,0x31130),
(23355,0x3112f),(23365,0x3112e),(23375,0x3112d),(23385,0x3012d),
(23395,0x3012c),(23405,0x3012b),(23415,0x3012a),(23425,0x30129),
(23435,0x30128),(23445,0x30127),(23455,0x2f127),(23465,0x2f126)] = true := by
  decide +kernel

private def c8_85 : run g8 8 4096 256 cl8 23475 [
(23475,0x2f125),(23485,0x2f124),(23495,0x2f123),(23505,0x2f122),
(23515,0x2e122),(23525,0x2e121),(23535,0x2e120),(23545,0x2e11f),
(23555,0x2e11e),(23565,0x2e11d),(23575,0x2d11d),(23585,0x2e11c),
(23595,0x2e11b),(23605,0x2e11a),(23615,0x2e119),(23625,0x2d119),
(23635,0x2d118),(23645,0x2d117),(23655,0x2d116),(23665,0x2d115),
(23675,0x2c115),(23685,0x2c114),(23695,0x2c113),(23705,0x2c112),
(23715,0x2d111),(23725,0x2c111),(23735,0x2c110),(23745,0x2c10f),
(23755,0x2c10e),(23765,0x2b10e),(23775,0x2b10d),(23785,0x2b10c),
(23795,0x2b10b),(23805,0x2c10a),(23815,0x2b10a),(23825,0x2b109),
(23835,0x2b108),(23845,0x2b107),(23855,0x2a107),(23865,0x2a106),
(23875,0x2a105),(23885,0x2b104),(23895,0x2a104),(23905,0x2a103),
(23915,0x2a102),(23925,0x29102),(23935,0x29101),(23945,0x29100),
(23955,0x2a0ff),(23965,0x290ff),(23975,0x290fe),(23985,0x290fd),
(23995,0x290fc),(24005,0x280fc),(24015,0x290fb),(24025,0x290fa),
(24035,0x280fa),(24045,0x280f9),(24055,0x280f8),(24065,0x290f7),
(24075,0x280f7),(24085,0x280f6),(24095,0x280f5),(24105,0x270f5)] = true := by
  decide +kernel

private def c8_86 : run g8 8 4096 256 cl8 24115 [
(24115,0x280f4),(24125,0x280f3),(24135,0x270f3),(24145,0x270f2),
(24155,0x270f1),(24165,0x270f1),(24175,0x270f0),(24185,0x270ef),
(24195,0x260ef),(24205,0x270ee),(24215,0x270ed),(24225,0x260ed),
(24235,0x260ec),(24245,0x260eb),(24255,0x260eb),(24265,0x260ea),
(24275,0x260e9),(24285,0x250e9),(24295,0x260e8),(24305,0x260e7),
(24315,0x250e7),(24325,0x250e6),(24335,0x260e5),(24345,0x250e5),
(24355,0x250e4),(24365,0x250e3),(24375,0x250e3),(24385,0x250e2),
(24395,0x240e2),(24405,0x240e1),(24415,0x250e0),(24425,0x240e0),
(24435,0x240df),(24445,0x250de),(24455,0x240de),(24465,0x240dd),
(24475,0x230dd),(24485,0x240dc),(24495,0x240db),(24505,0x230db),
(24515,0x240da),(24525,0x230da),(24535,0x230d9),(24545,0x230d8),
(24555,0x230d8),(24565,0x230d7),(24575,0x220d7),(24585,0x230d6),
(24595,0x230d5),(24605,0x220d5),(24615,0x230d4),(24625,0x220d4),
(24635,0x220d3),(24645,0x230d2),(24655,0x220d2),(24665,0x220d1),
(24675,0x220d1),(24685,0x220d0),(24695,0x220cf),(24705,0x220cf),
(24715,0x220ce),(24725,0x210ce),(24735,0x220cd),(24745,0x210cd)] = true := by
  decide +kernel

private def c8_87 : run g8 8 4096 256 cl8 24755 [
(24755,0x210cc),(24765,0x220cb),(24775,0x210cb),(24785,0x210ca),
(24795,0x210ca),(24805,0x210c9),(24815,0x200c9),(24825,0x210c8),
(24835,0x200c8),(24845,0x210c7),(24855,0x210c6),(24865,0x200c6),
(24875,0x210c5),(24885,0x200c5),(24895,0x200c4),(24905,0x200c4),
(24915,0x200c3),(24925,0x1f0c3),(24935,0x200c2),(24945,0x1f0c2),
(24955,0x200c1),(24965,0x1f0c1),(24975,0x1f0c0),(24985,0x1f0c0),
(24995,0x1f0bf),(25005,0x200be),(25015,0x1f0be),(25025,0x1f0bd),
(25035,0x1f0bd),(25045,0x1f0bc),(25055,0x1f0bc),(25065,0x1f0bb),
(25075,0x1e0bb),(25085,0x1f0ba),(25095,0x1e0ba),(25105,0x1f0b9),
(25115,0x1e0b9),(25125,0x1e0b8),(25135,0x1e0b8),(25145,0x1e0b7),
(25155,0x1e0b7),(25165,0x1e0b6),(25175,0x1e0b6),(25185,0x1e0b5),
(25195,0x1d0b5),(25205,0x1e0b4),(25215,0x1d0b4),(25225,0x1e0b3),
(25235,0x1d0b3),(25245,0x1e0b2),(25255,0x1d0b2),(25265,0x1d0b1),
(25275,0x1d0b1),(25285,0x1d0b0),(25295,0x1d0b0),(25305,0x1d0af),
(25315,0x1d0af),(25325,0x1c0af),(25335,0x1d0ae),(25345,0x1c0ae),
(25355,0x1c0ad),(25365,0x1c0ad),(25375,0x1c0ac),(25385,0x1c0ac)] = true := by
  decide +kernel

private def c8_88 : run g8 8 4096 256 cl8 25395 [
(25395,0x1c0ab),(25405,0x1c0ab),(25415,0x1c0aa),(25425,0x1c0aa),
(25435,0x1c0a9),(25445,0x1c0a9),(25455,0x1c0a8),(25465,0x1c0a8),
(25475,0x1b0a8),(25485,0x1c0a7),(25495,0x1b0a7),(25505,0x1b0a6),
(25515,0x1b0a6),(25525,0x1b0a5),(25535,0x1b0a5),(25545,0x1b0a4),
(25555,0x1b0a4),(25565,0x1a0a4),(25575,0x1b0a3),(25585,0x1a0a3),
(25595,0x1b0a2),(25605,0x1a0a2),(25615,0x1b0a1),(25625,0x1a0a1),
(25635,0x1a0a1),(25645,0x1a0a0),(25655,0x1a0a0),(25665,0x1a09f),
(25675,0x1a09f),(25685,0x1a09e),(25695,0x1a09e),(25705,0x1909e),
(25715,0x1a09d),(25725,0x1909d),(25735,0x1a09c),(25745,0x1909c),
(25755,0x1a09b),(25765,0x1909b),(25775,0x1909b),(25785,0x1909a),
(25795,0x1909a),(25805,0x1a099),(25815,0x19099),(25825,0x19099),
(25835,0x19098),(25845,0x19098),(25855,0x19097),(25865,0x19097),
(25875,0x18097),(25885,0x19096),(25895,0x18096),(25905,0x19095),
(25915,0x18095),(25925,0x18095),(25935,0x18094),(25945,0x18094),
(25955,0x19093),(25965,0x18093),(25975,0x18093),(25985,0x18092),
(25995,0x18092),(26005,0x18091),(26015,0x18091),(26025,0x17091)] = true := by
  decide +kernel

private def c8_89 : run g8 8 4096 256 cl8 26035 [
(26035,0x18090),(26045,0x18090),(26055,0x1808f),(26065,0x1808f),
(26075,0x1708f),(26085,0x1808e),(26095,0x1708e),(26105,0x1708e),
(26115,0x1708d),(26125,0x1708d),(26135,0x1808c),(26145,0x1708c),
(26155,0x1708c),(26165,0x1708b),(26175,0x1708b),(26185,0x1608b),
(26195,0x1708a),(26205,0x1708a),(26215,0x1608a),(26225,0x17089),
(26235,0x16089),(26245,0x17088),(26255,0x16088),(26265,0x16088),
(26275,0x17087),(26285,0x16087),(26295,0x16087),(26305,0x16086),
(26315,0x16086),(26325,0x16086),(26335,0x16085),(26345,0x16085),
(26355,0x15085),(26365,0x16084),(26375,0x16084),(26385,0x15084),
(26395,0x16083),(26405,0x15083),(26415,0x16082),(26425,0x16082),
(26435,0x15082),(26445,0x16081),(26455,0x15081),(26465,0x15081),
(26475,0x16080),(26485,0x15080),(26495,0x15080),(26505,0x1507f),
(26515,0x1507f),(26525,0x1507f),(26535,0x1507e),(26545,0x1507e),
(26555,0x1507e),(26565,0x1507d),(26575,0x1507d),(26585,0x1407d),
(26595,0x1507c),(26605,0x1507c),(26615,0x1407c),(26625,0x1407c),
(26635,0x1507b),(26645,0x1407b),(26655,0x1407b),(26665,0x1407a)] = true := by
  decide +kernel

private def c8_90 : run g8 8 4096 256 cl8 26675 [
(26675,0x1407a),(26685,0x1407a),(26695,0x14079),(26705,0x14079),
(26715,0x14079),(26725,0x14078),(26735,0x14078),(26745,0x13078),
(26755,0x14077),(26765,0x14077),(26775,0x13077),(26785,0x14076),
(26795,0x14076),(26805,0x13076),(26815,0x13076),(26825,0x14075),
(26835,0x13075),(26845,0x13075),(26855,0x14074),(26865,0x13074),
(26875,0x13074),(26885,0x14073),(26895,0x13073),(26905,0x13073),
(26915,0x13073),(26925,0x13072),(26935,0x13072),(26945,0x12072),
(26955,0x13071),(26965,0x13071),(26975,0x12071),(26985,0x12071),
(26995,0x13070),(27005,0x12070),(27015,0x12070),(27025,0x1306f),
(27035,0x1206f),(27045,0x1206f),(27055,0x1206f),(27065,0x1206e),
(27075,0x1206e),(27085,0x1206e),(27095,0x1206d),(27105,0x1206d),
(27115,0x1206d),(27125,0x1206d),(27135,0x1206c),(27145,0x1206c),
(27155,0x1206c),(27165,0x1206b),(27175,0x1206b),(27185,0x1206b),
(27195,0x1106b),(27205,0x1206a),(27215,0x1206a),(27225,0x1106a),
(27235,0x1106a),(27245,0x12069),(27255,0x11069),(27265,0x11069),
(27275,0x12068),(27285,0x11068),(27295,0x11068),(27305,0x11068)] = true := by
  decide +kernel

private def c8_91 : run g8 8 4096 256 cl8 27315 [
(27315,0x12067),(27325,0x11067),(27335,0x11067),(27345,0x11067),
(27355,0x11066),(27365,0x11066),(27375,0x11066),(27385,0x10066),
(27395,0x11065),(27405,0x11065),(27415,0x11065),(27425,0x10065),
(27435,0x11064),(27445,0x11064),(27455,0x10064),(27465,0x10064),
(27475,0x11063),(27485,0x10063),(27495,0x10063),(27505,0x10063),
(27515,0x11062),(27525,0x10062),(27535,0x10062),(27545,0x10062),
(27555,0x10061),(27565,0x10061),(27575,0x10061),(27585,0x10061),
(27595,0x10060),(27605,0x10060),(27615,0x10060),(27625,0xf060),
(27635,0x1005f),(27645,0x1005f),(27655,0x1005f),(27665,0xf05f),
(27675,0x1005e),(27685,0x1005e),(27695,0xf05e),(27705,0xf05e),
(27715,0x1005d),(27725,0x1005d),(27735,0xf05d),(27745,0xf05d),
(27755,0xf05d),(27765,0x1005c),(27775,0xf05c),(27785,0xf05c),
(27795,0xf05c),(27805,0x1005b),(27815,0xf05b),(27825,0xf05b),
(27835,0xf05b),(27845,0xf05a),(27855,0xf05a),(27865,0xf05a),
(27875,0xf05a),(27885,0xe05a),(27895,0xf059),(27905,0xf059),
(27915,0xf059),(27925,0xe059),(27935,0xf058),(27945,0xf058)] = true := by
  decide +kernel

private def c8_92 : run g8 8 4096 256 cl8 27955 [
(27955,0xf058),(27965,0xe058),(27975,0xe058),(27985,0xf057),
(27995,0xf057),(28005,0xe057),(28015,0xe057),(28025,0xf056),
(28035,0xf056),(28045,0xe056),(28055,0xe056),(28065,0xe056),
(28075,0xf055),(28085,0xe055),(28095,0xe055),(28105,0xe055),
(28115,0xe055),(28125,0xe054),(28135,0xe054),(28145,0xe054),
(28155,0xe054),(28165,0xd054),(28175,0xe053),(28185,0xe053),
(28195,0xe053),(28205,0xd053),(28215,0xe052),(28225,0xe052),
(28235,0xe052),(28245,0xd052),(28255,0xd052),(28265,0xe051),
(28275,0xe051),(28285,0xe051),(28295,0xd051),(28305,0xd051),
(28315,0xe050),(28325,0xe050),(28335,0xd050),(28345,0xd050),
(28355,0xd050),(28365,0xe04f),(28375,0xd04f),(28385,0xd04f),
(28395,0xd04f),(28405,0xd04f),(28415,0xd04f),(28425,0xd04e),
(28435,0xd04e),(28445,0xd04e),(28455,0xd04e),(28465,0xc04e),
(28475,0xd04d),(28485,0xd04d),(28495,0xd04d),(28505,0xd04d),
(28515,0xc04d),(28525,0xd04c),(28535,0xd04c),(28545,0xd04c),
(28555,0xc04c),(28565,0xc04c),(28575,0xc04c),(28585,0xd04b)] = true := by
  decide +kernel

private def c8_93 : run g8 8 4096 256 cl8 28595 [
(28595,0xd04b),(28605,0xc04b),(28615,0xc04b),(28625,0xc04b),
(28635,0xd04a),(28645,0xd04a),(28655,0xc04a),(28665,0xc04a),
(28675,0xc04a),(28685,0xc04a),(28695,0xd049),(28705,0xc049),
(28715,0xc049),(28725,0xc049),(28735,0xc049),(28745,0xc048),
(28755,0xc048),(28765,0xc048),(28775,0xc048),(28785,0xc048),
(28795,0xb048),(28805,0xc047),(28815,0xc047),(28825,0xc047),
(28835,0xc047),(28845,0xb047),(28855,0xb047),(28865,0xc046),
(28875,0xc046),(28885,0xc046),(28895,0xb046),(28905,0xb046),
(28915,0xb046),(28925,0xc045),(28935,0xc045),(28945,0xc045),
(28955,0xb045),(28965,0xb045),(28975,0xb045),(28985,0xc044),
(28995,0xc044),(29005,0xb044),(29015,0xb044),(29025,0xb044),
(29035,0xb044),(29045,0xc043),(29055,0xb043),(29065,0xb043),
(29075,0xb043),(29085,0xb043),(29095,0xb043),(29105,0xb042),
(29115,0xb042),(29125,0xb042),(29135,0xb042),(29145,0xb042),
(29155,0xb042),(29165,0xb041),(29175,0xb041),(29185,0xb041),
(29195,0xb041),(29205,0xb041),(29215,0xa041),(29225,0xa041)] = true := by
  decide +kernel

private def c8_94 : run g8 8 4096 256 cl8 29235 [
(29235,0xb040),(29245,0xb040),(29255,0xb040),(29265,0xb040),
(29275,0xa040),(29285,0xa040),(29295,0xb03f),(29305,0xb03f),
(29315,0xb03f),(29325,0xa03f),(29335,0xa03f),(29345,0xa03f),
(29355,0xa03f),(29365,0xb03e),(29375,0xb03e),(29385,0xa03e),
(29395,0xa03e),(29405,0xa03e),(29415,0xa03e),(29425,0xb03d),
(29435,0xb03d),(29445,0xa03d),(29455,0xa03d),(29465,0xa03d),
(29475,0xa03d),(29485,0xa03d),(29495,0xb03c),(29505,0xa03c),
(29515,0xa03c),(29525,0xa03c),(29535,0xa03c),(29545,0xa03c),
(29555,0xa03c),(29565,0xa03b),(29575,0xa03b),(29585,0xa03b),
(29595,0xa03b),(29605,0xa03b),(29615,0xa03b),(29625,0x903b),
(29635,0xa03a),(29645,0xa03a),(29655,0xa03a),(29665,0xa03a),
(29675,0xa03a),(29685,0x903a),(29695,0x903a),(29705,0x903a),
(29715,0xa039),(29725,0xa039),(29735,0xa039),(29745,0xa039),
(29755,0x9039),(29765,0x9039),(29775,0x9039),(29785,0xa038),
(29795,0xa038),(29805,0xa038),(29815,0x9038),(29825,0x9038),
(29835,0x9038),(29845,0x9038),(29855,0x9038),(29865,0xa037)] = true := by
  decide +kernel

private def c8_95 : run g8 8 4096 256 cl8 29875 [
(29875,0xa037),(29885,0x9037),(29895,0x9037),(29905,0x9037),
(29915,0x9037),(29925,0x9037),(29935,0x9037),(29945,0x9036),
(29955,0x9036),(29965,0x9036),(29975,0x9036),(29985,0x9036),
(29995,0x9036),(30005,0x9036),(30015,0x9035),(30025,0x9035),
(30035,0x9035),(30045,0x9035),(30055,0x9035),(30065,0x9035),
(30075,0x9035),(30085,0x8035),(30095,0x8035),(30105,0x9034),
(30115,0x9034),(30125,0x9034),(30135,0x9034),(30145,0x9034),
(30155,0x8034),(30165,0x8034),(30175,0x8034),(30185,0x9033),
(30195,0x9033),(30205,0x9033),(30215,0x9033),(30225,0x8033),
(30235,0x8033),(30245,0x8033),(30255,0x8033),(30265,0x9032),
(30275,0x9032),(30285,0x9032),(30295,0x9032),(30305,0x8032),
(30315,0x8032),(30325,0x8032),(30335,0x8032),(30345,0x8032),
(30355,0x9031),(30365,0x9031),(30375,0x8031),(30385,0x8031),
(30395,0x8031),(30405,0x8031),(30415,0x8031),(30425,0x8031),
(30435,0x8031),(30445,0x9030),(30455,0x8030),(30465,0x8030),
(30475,0x8030),(30485,0x8030),(30495,0x8030),(30505,0x8030)] = true := by
  decide +kernel

private def c8_96 : run g8 8 4096 256 cl8 30515 [
(30515,0x8030),(30525,0x7030),(30535,0x802f),(30545,0x802f),
(30555,0x802f),(30565,0x802f),(30575,0x802f),(30585,0x802f),
(30595,0x802f),(30605,0x702f),(30615,0x702f),(30625,0x802e),
(30635,0x802e),(30645,0x802e),(30655,0x802e),(30665,0x802e),
(30675,0x802e),(30685,0x702e),(30695,0x702e),(30705,0x702e),
(30715,0x802d),(30725,0x802d),(30735,0x802d),(30745,0x802d),
(30755,0x802d),(30765,0x802d),(30775,0x702d),(30785,0x702d),
(30795,0x702d),(30805,0x702d),(30815,0x802c),(30825,0x802c),
(30835,0x802c),(30845,0x802c),(30855,0x702c),(30865,0x702c),
(30875,0x702c),(30885,0x702c),(30895,0x702c),(30905,0x702c),
(30915,0x802b),(30925,0x802b),(30935,0x802b),(30945,0x702b),
(30955,0x702b),(30965,0x702b),(30975,0x702b),(30985,0x702b),
(30995,0x702b),(31005,0x702b),(31015,0x802a),(31025,0x702a),
(31035,0x702a),(31045,0x702a),(31055,0x702a),(31065,0x702a),
(31075,0x702a),(31085,0x702a),(31095,0x702a),(31105,0x702a),
(31115,0x602a),(31125,0x7029),(31135,0x7029),(31145,0x7029)] = true := by
  decide +kernel

private def c8_97 : run g8 8 4096 256 cl8 31155 [
(31155,0x7029),(31165,0x7029),(31175,0x7029),(31185,0x7029),
(31195,0x7029),(31205,0x7029),(31215,0x6029),(31225,0x7028),
(31235,0x7028),(31245,0x7028),(31255,0x7028),(31265,0x7028),
(31275,0x7028),(31285,0x7028),(31295,0x7028),(31305,0x6028),
(31315,0x6028),(31325,0x6028),(31335,0x6028),(31345,0x7027),
(31355,0x7027),(31365,0x7027),(31375,0x7027),(31385,0x7027),
(31395,0x7027),(31405,0x6027),(31415,0x6027),(31425,0x6027),
(31435,0x6027),(31445,0x6027),(31455,0x7026),(31465,0x7026),
(31475,0x7026),(31485,0x7026),(31495,0x7026),(31505,0x6026),
(31515,0x6026),(31525,0x6026),(31535,0x6026),(31545,0x6026),
(31555,0x6026),(31565,0x6026),(31575,0x7025),(31585,0x7025),
(31595,0x7025),(31605,0x6025),(31615,0x6025),(31625,0x6025),
(31635,0x6025),(31645,0x6025),(31655,0x6025),(31665,0x6025),
(31675,0x6025),(31685,0x6025),(31695,0x7024),(31705,0x6024),
(31715,0x6024),(31725,0x6024),(31735,0x6024),(31745,0x6024),
(31755,0x6024),(31765,0x6024),(31775,0x6024),(31785,0x6024)] = true := by
  decide +kernel

private def c8_98 : run g8 8 4096 256 cl8 31795 [
(31795,0x6024),(31805,0x6024),(31815,0x6023),(31825,0x6023),
(31835,0x6023),(31845,0x6023),(31855,0x6023),(31865,0x6023),
(31875,0x6023),(31885,0x6023),(31895,0x6023),(31905,0x6023),
(31915,0x6023),(31925,0x5023),(31935,0x5023),(31945,0x6022),
(31955,0x6022),(31965,0x6022),(31975,0x6022),(31985,0x6022),
(31995,0x6022),(32005,0x6022),(32015,0x6022),(32025,0x6022),
(32035,0x5022),(32045,0x5022),(32055,0x5022),(32065,0x5022),
(32075,0x6021),(32085,0x6021),(32095,0x6021),(32105,0x6021),
(32115,0x6021),(32125,0x6021),(32135,0x6021),(32145,0x6021),
(32155,0x5021),(32165,0x5021),(32175,0x5021),(32185,0x5021),
(32195,0x5021),(32205,0x5021),(32215,0x6020),(32225,0x6020),
(32235,0x6020),(32245,0x6020),(32255,0x6020),(32265,0x6020),
(32275,0x5020),(32285,0x5020),(32295,0x5020),(32305,0x5020),
(32315,0x5020),(32325,0x5020),(32335,0x5020),(32345,0x5020),
(32355,0x601f),(32365,0x601f),(32375,0x601f),(32385,0x601f),
(32395,0x501f),(32405,0x501f),(32415,0x501f),(32425,0x501f)] = true := by
  decide +kernel

private def c8_99 : run g8 8 4096 256 cl8 32435 [
(32435,0x501f),(32445,0x501f),(32455,0x501f),(32465,0x501f),
(32475,0x501f),(32485,0x501f),(32495,0x501f),(32505,0x601e),
(32515,0x601e),(32525,0x501e),(32535,0x501e),(32545,0x501e),
(32555,0x501e),(32565,0x501e),(32575,0x501e),(32585,0x501e),
(32595,0x501e),(32605,0x501e),(32615,0x501e),(32625,0x501e),
(32635,0x501e),(32645,0x501e),(32655,0x501d),(32665,0x501d),
(32675,0x501d),(32685,0x501d),(32695,0x501d),(32705,0x501d),
(32715,0x501d),(32725,0x501d),(32735,0x501d),(32745,0x501d),
(32755,0x501d),(32765,0x501d),(32775,0x501d),(32785,0x501d),
(32795,0x401d),(32805,0x401d),(32815,0x501c),(32825,0x501c),
(32835,0x501c),(32845,0x501c),(32855,0x501c),(32865,0x501c),
(32875,0x501c),(32885,0x501c),(32895,0x501c),(32905,0x501c),
(32915,0x501c),(32925,0x501c),(32935,0x401c),(32945,0x401c),
(32955,0x401c),(32965,0x401c),(32975,0x401c),(32985,0x501b),
(32995,0x501b),(33005,0x501b),(33015,0x501b),(33025,0x501b),
(33035,0x501b),(33045,0x501b),(33055,0x501b),(33065,0x501b)] = true := by
  decide +kernel

private def c8_100 : run g8 8 4096 256 cl8 33075 [
(33075,0x401b),(33085,0x401b),(33095,0x401b),(33105,0x401b),
(33115,0x401b),(33125,0x401b),(33135,0x401b),(33145,0x401b),
(33155,0x501a),(33165,0x501a),(33175,0x501a),(33185,0x501a),
(33195,0x501a),(33205,0x501a),(33215,0x501a),(33225,0x501a),
(33235,0x401a),(33245,0x401a),(33255,0x401a),(33265,0x401a),
(33275,0x401a),(33285,0x401a),(33295,0x401a),(33305,0x401a),
(33315,0x401a),(33325,0x401a),(33335,0x5019),(33345,0x5019),
(33355,0x5019),(33365,0x5019),(33375,0x5019),(33385,0x4019),
(33395,0x4019),(33405,0x4019),(33415,0x4019),(33425,0x4019),
(33435,0x4019),(33445,0x4019),(33455,0x4019),(33465,0x4019),
(33475,0x4019),(33485,0x4019),(33495,0x4019),(33505,0x4019),
(33515,0x4019),(33525,0x5018),(33535,0x5018),(33545,0x4018),
(33555,0x4018),(33565,0x4018),(33575,0x4018),(33585,0x4018),
(33595,0x4018),(33605,0x4018),(33615,0x4018),(33625,0x4018),
(33635,0x4018),(33645,0x4018),(33655,0x4018),(33665,0x4018),
(33675,0x4018),(33685,0x4018),(33695,0x4018),(33705,0x4018)] = true := by
  decide +kernel

private def c8_101 : run g8 8 4096 256 cl8 33715 [
(33715,0x4017),(33725,0x4017),(33735,0x4017),(33745,0x4017),
(33755,0x4017),(33765,0x4017),(33775,0x4017),(33785,0x4017),
(33795,0x4017),(33805,0x4017),(33815,0x4017),(33825,0x4017),
(33835,0x4017),(33845,0x4017),(33855,0x4017),(33865,0x4017),
(33875,0x4017),(33885,0x4017),(33895,0x3017),(33905,0x3017),
(33915,0x3017),(33925,0x4016),(33935,0x4016),(33945,0x4016),
(33955,0x4016),(33965,0x4016),(33975,0x4016),(33985,0x4016),
(33995,0x4016),(34005,0x4016),(34015,0x4016),(34025,0x4016),
(34035,0x4016),(34045,0x4016),(34055,0x4016),(34065,0x4016),
(34075,0x3016),(34085,0x3016),(34095,0x3016),(34105,0x3016),
(34115,0x3016),(34125,0x3016),(34135,0x3016),(34145,0x4015),
(34155,0x4015),(34165,0x4015),(34175,0x4015),(34185,0x4015),
(34195,0x4015),(34205,0x4015),(34215,0x4015),(34225,0x4015),
(34235,0x4015),(34245,0x4015),(34255,0x4015),(34265,0x3015),
(34275,0x3015),(34285,0x3015),(34295,0x3015),(34305,0x3015),
(34315,0x3015),(34325,0x3015),(34335,0x3015),(34345,0x3015)] = true := by
  decide +kernel

private def c8_102 : run g8 8 4096 256 cl8 34355 [
(34355,0x3015),(34365,0x4014),(34375,0x4014),(34385,0x4014),
(34395,0x4014),(34405,0x4014),(34415,0x4014),(34425,0x4014),
(34435,0x4014),(34445,0x4014),(34455,0x4014),(34465,0x4014),
(34475,0x3014),(34485,0x3014),(34495,0x3014),(34505,0x3014),
(34515,0x3014),(34525,0x3014),(34535,0x3014),(34545,0x3014),
(34555,0x3014),(34565,0x3014),(34575,0x3014),(34585,0x3014),
(34595,0x3014),(34605,0x3014),(34615,0x4013),(34625,0x4013),
(34635,0x4013),(34645,0x4013),(34655,0x4013),(34665,0x4013),
(34675,0x4013),(34685,0x3013),(34695,0x3013),(34705,0x3013),
(34715,0x3013),(34725,0x3013),(34735,0x3013),(34745,0x3013),
(34755,0x3013),(34765,0x3013),(34775,0x3013),(34785,0x3013),
(34795,0x3013),(34805,0x3013),(34815,0x3013),(34825,0x3013),
(34835,0x3013),(34845,0x3013),(34855,0x3013),(34865,0x4012),
(34875,0x4012),(34885,0x4012),(34895,0x4012),(34905,0x3012),
(34915,0x3012),(34925,0x3012),(34935,0x3012),(34945,0x3012),
(34955,0x3012),(34965,0x3012),(34975,0x3012),(34985,0x3012)] = true := by
  decide +kernel

private def c8_103 : run g8 8 4096 256 cl8 34995 [
(34995,0x3012),(35005,0x3012),(35015,0x3012),(35025,0x3012),
(35035,0x3012),(35045,0x3012),(35055,0x3012),(35065,0x3012),
(35075,0x3012),(35085,0x3012),(35095,0x3012),(35105,0x3012),
(35115,0x3012),(35125,0x3012),(35135,0x3011),(35145,0x3011),
(35155,0x3011),(35165,0x3011),(35175,0x3011),(35185,0x3011),
(35195,0x3011),(35205,0x3011),(35215,0x3011),(35225,0x3011),
(35235,0x3011),(35245,0x3011),(35255,0x3011),(35265,0x3011),
(35275,0x3011),(35285,0x3011),(35295,0x3011),(35305,0x3011),
(35315,0x3011),(35325,0x3011),(35335,0x3011),(35345,0x3011),
(35355,0x3011),(35365,0x3011),(35375,0x3011),(35385,0x2011),
(35395,0x2011),(35405,0x2011),(35415,0x2011),(35425,0x3010),
(35435,0x3010),(35445,0x3010),(35455,0x3010),(35465,0x3010),
(35475,0x3010),(35485,0x3010),(35495,0x3010),(35505,0x3010),
(35515,0x3010),(35525,0x3010),(35535,0x3010),(35545,0x3010),
(35555,0x3010),(35565,0x3010),(35575,0x3010),(35585,0x3010),
(35595,0x3010),(35605,0x3010),(35615,0x3010),(35625,0x3010)] = true := by
  decide +kernel

private def c8_104 : run g8 8 4096 256 cl8 35635 [
(35635,0x3010),(35645,0x2010),(35655,0x2010),(35665,0x2010),
(35675,0x2010),(35685,0x2010),(35695,0x2010),(35705,0x2010),
(35715,0x2010),(35725,0x2010),(35735,0x300f),(35745,0x300f),
(35755,0x300f),(35765,0x300f),(35775,0x300f),(35785,0x300f),
(35795,0x300f),(35805,0x300f),(35815,0x300f),(35825,0x300f),
(35835,0x300f),(35845,0x300f),(35855,0x300f),(35865,0x300f),
(35875,0x300f),(35885,0x300f),(35895,0x300f),(35905,0x300f),
(35915,0x200f),(35925,0x200f),(35935,0x200f),(35945,0x200f),
(35955,0x200f),(35965,0x200f),(35975,0x200f),(35985,0x200f),
(35995,0x200f),(36005,0x200f),(36015,0x200f),(36025,0x200f),
(36035,0x200f),(36045,0x200f),(36055,0x200f),(36065,0x300e),
(36075,0x300e),(36085,0x300e),(36095,0x300e),(36105,0x300e),
(36115,0x300e),(36125,0x300e),(36135,0x300e),(36145,0x300e),
(36155,0x300e),(36165,0x300e),(36175,0x300e),(36185,0x300e),
(36195,0x300e),(36205,0x300e),(36215,0x200e),(36225,0x200e),
(36235,0x200e),(36245,0x200e),(36255,0x200e),(36265,0x200e)] = true := by
  decide +kernel

private def c8_105 : run g8 8 4096 256 cl8 36275 [
(36275,0x200e),(36285,0x200e),(36295,0x200e),(36305,0x200e),
(36315,0x200e),(36325,0x200e),(36335,0x200e),(36345,0x200e),
(36355,0x200e),(36365,0x200e),(36375,0x200e),(36385,0x200e),
(36395,0x200e),(36405,0x200e),(36415,0x200e),(36425,0x300d),
(36435,0x300d),(36445,0x300d),(36455,0x300d),(36465,0x300d),
(36475,0x300d),(36485,0x300d),(36495,0x300d),(36505,0x300d),
(36515,0x300d),(36525,0x200d),(36535,0x200d),(36545,0x200d),
(36555,0x200d),(36565,0x200d),(36575,0x200d),(36585,0x200d),
(36595,0x200d),(36605,0x200d),(36615,0x200d),(36625,0x200d),
(36635,0x200d),(36645,0x200d),(36655,0x200d),(36665,0x200d),
(36675,0x200d),(36685,0x200d),(36695,0x200d),(36705,0x200d),
(36715,0x200d),(36725,0x200d),(36735,0x200d),(36745,0x200d),
(36755,0x200d),(36765,0x200d),(36775,0x200d),(36785,0x200d),
(36795,0x200d),(36805,0x200d),(36815,0x300c),(36825,0x300c),
(36835,0x300c),(36845,0x300c),(36855,0x300c),(36865,0x200c),
(36875,0x200c),(36885,0x200c),(36895,0x200c),(36905,0x200c)] = true := by
  decide +kernel

private def c8_106 : run g8 8 4096 256 cl8 36915 [
(36915,0x200c),(36925,0x200c),(36935,0x200c),(36945,0x200c),
(36955,0x200c),(36965,0x200c),(36975,0x200c),(36985,0x200c),
(36995,0x200c),(37005,0x200c),(37015,0x200c),(37025,0x200c),
(37035,0x200c),(37045,0x200c),(37055,0x200c),(37065,0x200c),
(37075,0x200c),(37085,0x200c),(37095,0x200c),(37105,0x200c),
(37115,0x200c),(37125,0x200c),(37135,0x200c),(37145,0x200c),
(37155,0x200c),(37165,0x200c),(37175,0x200c),(37185,0x200c),
(37195,0x200c),(37205,0x200c),(37215,0x200c),(37225,0x200c),
(37235,0x200b),(37245,0x200b),(37255,0x200b),(37265,0x200b),
(37275,0x200b),(37285,0x200b),(37295,0x200b),(37305,0x200b),
(37315,0x200b),(37325,0x200b),(37335,0x200b),(37345,0x200b),
(37355,0x200b),(37365,0x200b),(37375,0x200b),(37385,0x200b),
(37395,0x200b),(37405,0x200b),(37415,0x200b),(37425,0x200b),
(37435,0x200b),(37445,0x200b),(37455,0x200b),(37465,0x200b),
(37475,0x200b),(37485,0x200b),(37495,0x200b),(37505,0x200b),
(37515,0x200b),(37525,0x200b),(37535,0x200b),(37545,0x200b)] = true := by
  decide +kernel

private def c8_107 : run g8 8 4096 256 cl8 37555 [
(37555,0x200b),(37565,0x200b),(37575,0x200b),(37585,0x200b),
(37595,0x200b),(37605,0x200b),(37615,0x200b),(37625,0x100b),
(37635,0x100b),(37645,0x100b),(37655,0x100b),(37665,0x100b),
(37675,0x100b),(37685,0x100b),(37695,0x100b),(37705,0x200a),
(37715,0x200a),(37725,0x200a),(37735,0x200a),(37745,0x200a),
(37755,0x200a),(37765,0x200a),(37775,0x200a),(37785,0x200a),
(37795,0x200a),(37805,0x200a),(37815,0x200a),(37825,0x200a),
(37835,0x200a),(37845,0x200a),(37855,0x200a),(37865,0x200a),
(37875,0x200a),(37885,0x200a),(37895,0x200a),(37905,0x200a),
(37915,0x200a),(37925,0x200a),(37935,0x200a),(37945,0x200a),
(37955,0x200a),(37965,0x200a),(37975,0x200a),(37985,0x200a),
(37995,0x200a),(38005,0x200a),(38015,0x200a),(38025,0x200a),
(38035,0x200a),(38045,0x200a),(38055,0x200a),(38065,0x100a),
(38075,0x100a),(38085,0x100a),(38095,0x100a),(38105,0x100a),
(38115,0x100a),(38125,0x100a),(38135,0x100a),(38145,0x100a),
(38155,0x100a),(38165,0x100a),(38175,0x100a),(38185,0x100a)] = true := by
  decide +kernel

private def c8_108 : run g8 8 4096 256 cl8 38195 [
(38195,0x100a),(38205,0x100a),(38215,0x2009),(38225,0x2009),
(38235,0x2009),(38245,0x2009),(38255,0x2009),(38265,0x2009),
(38275,0x2009),(38285,0x2009),(38295,0x2009),(38305,0x2009),
(38315,0x2009),(38325,0x2009),(38335,0x2009),(38345,0x2009),
(38355,0x2009),(38365,0x2009),(38375,0x2009),(38385,0x2009),
(38395,0x2009),(38405,0x2009),(38415,0x2009),(38425,0x2009),
(38435,0x2009),(38445,0x2009),(38455,0x2009),(38465,0x2009),
(38475,0x2009),(38485,0x2009),(38495,0x2009),(38505,0x2009),
(38515,0x2009),(38525,0x2009),(38535,0x1009),(38545,0x1009),
(38555,0x1009),(38565,0x1009),(38575,0x1009),(38585,0x1009),
(38595,0x1009),(38605,0x1009),(38615,0x1009),(38625,0x1009),
(38635,0x1009),(38645,0x1009),(38655,0x1009),(38665,0x1009),
(38675,0x1009),(38685,0x1009),(38695,0x1009),(38705,0x1009),
(38715,0x1009),(38725,0x1009),(38735,0x1009),(38745,0x1009),
(38755,0x1009),(38765,0x1009),(38775,0x1009),(38785,0x1009),
(38795,0x2008),(38805,0x2008),(38815,0x2008),(38825,0x2008)] = true := by
  decide +kernel

private def c8_109 : run g8 8 4096 256 cl8 38835 [
(38835,0x2008),(38845,0x2008),(38855,0x2008),(38865,0x2008),
(38875,0x2008),(38885,0x2008),(38895,0x2008),(38905,0x2008),
(38915,0x2008),(38925,0x2008),(38935,0x2008),(38945,0x2008),
(38955,0x2008),(38965,0x2008),(38975,0x2008),(38985,0x2008),
(38995,0x2008),(39005,0x2008),(39015,0x2008),(39025,0x2008),
(39035,0x2008),(39045,0x2008),(39055,0x2008),(39065,0x1008),
(39075,0x1008),(39085,0x1008),(39095,0x1008),(39105,0x1008),
(39115,0x1008),(39125,0x1008),(39135,0x1008),(39145,0x1008),
(39155,0x1008),(39165,0x1008),(39175,0x1008),(39185,0x1008),
(39195,0x1008),(39205,0x1008),(39215,0x1008),(39225,0x1008),
(39235,0x1008),(39245,0x1008),(39255,0x1008),(39265,0x1008),
(39275,0x1008),(39285,0x1008),(39295,0x1008),(39305,0x1008),
(39315,0x1008),(39325,0x1008),(39335,0x1008),(39345,0x1008),
(39355,0x1008),(39365,0x1008),(39375,0x1008),(39385,0x1008),
(39395,0x1008),(39405,0x1008),(39415,0x1008),(39425,0x1008),
(39435,0x1008),(39445,0x1008),(39455,0x2007),(39465,0x2007)] = true := by
  decide +kernel

private def c8_110 : run g8 8 4096 256 cl8 39475 [
(39475,0x2007),(39485,0x2007),(39495,0x2007),(39505,0x2007),
(39515,0x2007),(39525,0x2007),(39535,0x2007),(39545,0x2007),
(39555,0x2007),(39565,0x2007),(39575,0x2007),(39585,0x2007),
(39595,0x2007),(39605,0x2007),(39615,0x2007),(39625,0x2007),
(39635,0x2007),(39645,0x2007),(39655,0x2007),(39665,0x1007),
(39675,0x1007),(39685,0x1007),(39695,0x1007),(39705,0x1007),
(39715,0x1007),(39725,0x1007),(39735,0x1007),(39745,0x1007),
(39755,0x1007),(39765,0x1007),(39775,0x1007),(39785,0x1007),
(39795,0x1007),(39805,0x1007),(39815,0x1007),(39825,0x1007),
(39835,0x1007),(39845,0x1007),(39855,0x1007),(39865,0x1007),
(39875,0x1007),(39885,0x1007),(39895,0x1007),(39905,0x1007),
(39915,0x1007),(39925,0x1007),(39935,0x1007),(39945,0x1007),
(39955,0x1007),(39965,0x1007),(39975,0x1007),(39985,0x1007),
(39995,0x1007),(40005,0x1007),(40015,0x1007),(40025,0x1007),
(40035,0x1007),(40045,0x1007),(40055,0x1007),(40065,0x1007),
(40075,0x1007),(40085,0x1007),(40095,0x1007),(40105,0x1007)] = true := by
  decide +kernel

private def c8_111 : run g8 8 4096 256 cl8 40115 [
(40115,0x1007),(40125,0x1007),(40135,0x1007),(40145,0x1007),
(40155,0x1007),(40165,0x1007),(40175,0x1007),(40185,0x1007),
(40195,0x1007),(40205,0x1007),(40215,0x2006),(40225,0x2006),
(40235,0x2006),(40245,0x2006),(40255,0x2006),(40265,0x2006),
(40275,0x2006),(40285,0x2006),(40295,0x2006),(40305,0x2006),
(40315,0x2006),(40325,0x2006),(40335,0x1006),(40345,0x1006),
(40355,0x1006),(40365,0x1006),(40375,0x1006),(40385,0x1006),
(40395,0x1006),(40405,0x1006),(40415,0x1006),(40425,0x1006),
(40435,0x1006),(40445,0x1006),(40455,0x1006),(40465,0x1006),
(40475,0x1006),(40485,0x1006),(40495,0x1006),(40505,0x1006),
(40515,0x1006),(40525,0x1006),(40535,0x1006),(40545,0x1006),
(40555,0x1006),(40565,0x1006),(40575,0x1006),(40585,0x1006),
(40595,0x1006),(40605,0x1006),(40615,0x1006),(40625,0x1006),
(40635,0x1006),(40645,0x1006),(40655,0x1006),(40665,0x1006),
(40675,0x1006),(40685,0x1006),(40695,0x1006),(40705,0x1006),
(40715,0x1006),(40725,0x1006),(40735,0x1006),(40745,0x1006)] = true := by
  decide +kernel

private def c8_112 : run g8 8 4096 256 cl8 40755 [
(40755,0x1006),(40765,0x1006),(40775,0x1006),(40785,0x1006),
(40795,0x1006),(40805,0x1006),(40815,0x1006),(40825,0x1006),
(40835,0x1006),(40845,0x1006),(40855,0x1006),(40865,0x1006),
(40875,0x1006),(40885,0x1006),(40895,0x1006),(40905,0x1006),
(40915,0x1006),(40925,0x1006),(40935,0x1006),(40945,0x1006),
(40955,0x1006),(40965,0x1006),(40975,0x1006),(40985,0x1006),
(40995,0x1006),(41005,0x1006),(41015,0x1006),(41025,0x1006),
(41035,0x1006),(41045,0x1006),(41055,0x1006),(41065,0x1006),
(41075,0x1006),(41085,0x1006),(41095,0x1006),(41105,0x1006),
(41115,0x1005),(41125,0x1005),(41135,0x1005),(41145,0x1005),
(41155,0x1005),(41165,0x1005),(41175,0x1005),(41185,0x1005),
(41195,0x1005),(41205,0x1005),(41215,0x1005),(41225,0x1005),
(41235,0x1005),(41245,0x1005),(41255,0x1005),(41265,0x1005),
(41275,0x1005),(41285,0x1005),(41295,0x1005),(41305,0x1005),
(41315,0x1005),(41325,0x1005),(41335,0x1005),(41345,0x1005),
(41355,0x1005),(41365,0x1005),(41375,0x1005),(41385,0x1005)] = true := by
  decide +kernel

private def c8_113 : run g8 8 4096 256 cl8 41395 [
(41395,0x1005),(41405,0x1005),(41415,0x1005),(41425,0x1005),
(41435,0x1005),(41445,0x1005),(41455,0x1005),(41465,0x1005),
(41475,0x1005),(41485,0x1005),(41495,0x1005),(41505,0x1005),
(41515,0x1005),(41525,0x1005),(41535,0x1005),(41545,0x1005),
(41555,0x1005),(41565,0x1005),(41575,0x1005),(41585,0x1005),
(41595,0x1005),(41605,0x1005),(41615,0x1005),(41625,0x1005),
(41635,0x1005),(41645,0x1005),(41655,0x1005),(41665,0x1005),
(41675,0x1005),(41685,0x1005),(41695,0x1005),(41705,0x1005),
(41715,0x1005),(41725,0x1005),(41735,0x1005),(41745,0x1005),
(41755,0x1005),(41765,0x1005),(41775,0x1005),(41785,0x1005),
(41795,0x1005),(41805,0x1005),(41815,0x1005),(41825,0x1005),
(41835,0x1005),(41845,0x1005),(41855,0x1005),(41865,0x1005),
(41875,0x1005),(41885,0x1005),(41895,0x1005),(41905,0x1005),
(41915,0x1005),(41925,0x1005),(41935,0x1005),(41945,0x1005),
(41955,0x1005),(41965,0x1005),(41975,0x1005),(41985,0x1005),
(41995,0x1005),(42005,0x1005),(42015,0x1005),(42025,0x5)] = true := by
  decide +kernel

private def c8_114 : run g8 8 4096 256 cl8 42035 [
(42035,0x5),(42045,0x5),(42055,0x5),(42065,0x5),
(42075,0x5),(42085,0x5),(42095,0x5),(42105,0x5),
(42115,0x5),(42125,0x5),(42135,0x5),(42145,0x5),
(42155,0x5),(42165,0x5),(42175,0x5),(42185,0x5),
(42195,0x1004),(42205,0x1004),(42215,0x1004),(42225,0x1004),
(42235,0x1004),(42245,0x1004),(42255,0x1004),(42265,0x1004),
(42275,0x1004),(42285,0x1004),(42295,0x1004),(42305,0x1004),
(42315,0x1004),(42325,0x1004),(42335,0x1004),(42345,0x1004),
(42355,0x1004),(42365,0x1004),(42375,0x1004),(42385,0x1004),
(42395,0x1004),(42405,0x1004),(42415,0x1004),(42425,0x1004),
(42435,0x1004),(42445,0x1004),(42455,0x1004),(42465,0x1004),
(42475,0x1004),(42485,0x1004),(42495,0x1004),(42505,0x1004),
(42515,0x1004),(42525,0x1004),(42535,0x1004),(42545,0x1004),
(42555,0x1004),(42565,0x1004),(42575,0x1004),(42585,0x1004),
(42595,0x1004),(42605,0x1004),(42615,0x1004),(42625,0x1004),
(42635,0x1004),(42645,0x1004),(42655,0x1004),(42665,0x1004)] = true := by
  decide +kernel

private def c8_115 : run g8 8 4096 256 cl8 42675 [
(42675,0x1004),(42685,0x1004),(42695,0x1004),(42705,0x1004),
(42715,0x1004),(42725,0x1004),(42735,0x1004),(42745,0x1004),
(42755,0x1004),(42765,0x1004),(42775,0x1004),(42785,0x1004),
(42795,0x1004),(42805,0x1004),(42815,0x1004),(42825,0x1004),
(42835,0x1004),(42845,0x1004),(42855,0x1004),(42865,0x1004),
(42875,0x1004),(42885,0x1004),(42895,0x1004),(42905,0x1004),
(42915,0x1004),(42925,0x1004),(42935,0x1004),(42945,0x1004),
(42955,0x1004),(42965,0x1004),(42975,0x1004),(42985,0x1004),
(42995,0x1004),(43005,0x1004),(43015,0x1004),(43025,0x1004),
(43035,0x1004),(43045,0x1004),(43055,0x1004),(43065,0x1004),
(43075,0x1004),(43085,0x1004),(43095,0x1004),(43105,0x1004),
(43115,0x1004),(43125,0x1004),(43135,0x4),(43145,0x4),
(43155,0x4),(43165,0x4),(43175,0x4),(43185,0x4),
(43195,0x4),(43205,0x4),(43215,0x4),(43225,0x4),
(43235,0x4),(43245,0x4),(43255,0x4),(43265,0x4),
(43275,0x4),(43285,0x4),(43295,0x4),(43305,0x4)] = true := by
  decide +kernel

private def c8_116 : run g8 8 4096 256 cl8 43315 [
(43315,0x4),(43325,0x4),(43335,0x4),(43345,0x4),
(43355,0x4),(43365,0x4),(43375,0x4),(43385,0x4),
(43395,0x4),(43405,0x4),(43415,0x4),(43425,0x4),
(43435,0x4),(43445,0x4),(43455,0x4),(43465,0x4),
(43475,0x4),(43485,0x4),(43495,0x4),(43505,0x4),
(43515,0x4),(43525,0x4),(43535,0x4),(43545,0x4),
(43555,0x4),(43565,0x1003),(43575,0x1003),(43585,0x1003),
(43595,0x1003),(43605,0x1003),(43615,0x1003),(43625,0x1003),
(43635,0x1003),(43645,0x1003),(43655,0x1003),(43665,0x1003),
(43675,0x1003),(43685,0x1003),(43695,0x1003),(43705,0x1003),
(43715,0x1003),(43725,0x1003),(43735,0x1003),(43745,0x1003),
(43755,0x1003),(43765,0x1003),(43775,0x1003),(43785,0x1003),
(43795,0x1003),(43805,0x1003),(43815,0x1003),(43825,0x1003),
(43835,0x1003),(43845,0x1003),(43855,0x1003),(43865,0x1003),
(43875,0x1003),(43885,0x1003),(43895,0x1003),(43905,0x1003),
(43915,0x1003),(43925,0x1003),(43935,0x1003),(43945,0x1003)] = true := by
  decide +kernel

private def c8_117 : run g8 8 4096 256 cl8 43955 [
(43955,0x1003),(43965,0x1003),(43975,0x1003),(43985,0x1003),
(43995,0x1003),(44005,0x1003),(44015,0x1003),(44025,0x1003),
(44035,0x1003),(44045,0x1003),(44055,0x1003),(44065,0x1003),
(44075,0x1003),(44085,0x1003),(44095,0x1003),(44105,0x1003),
(44115,0x1003),(44125,0x1003),(44135,0x1003),(44145,0x1003),
(44155,0x1003),(44165,0x1003),(44175,0x1003),(44185,0x1003),
(44195,0x1003),(44205,0x1003),(44215,0x1003),(44225,0x1003),
(44235,0x1003),(44245,0x1003),(44255,0x1003),(44265,0x1003),
(44275,0x1003),(44285,0x1003),(44295,0x1003),(44305,0x1003),
(44315,0x1003),(44325,0x1003),(44335,0x1003),(44345,0x1003),
(44355,0x1003),(44365,0x1003),(44375,0x1003),(44385,0x1003),
(44395,0x1003),(44405,0x1003),(44415,0x1003),(44425,0x1003),
(44435,0x1003),(44445,0x1003),(44455,0x1003),(44465,0x1003),
(44475,0x1003),(44485,0x1003),(44495,0x1003),(44505,0x1003),
(44515,0x1003),(44525,0x1003),(44535,0x3),(44545,0x3),
(44555,0x3),(44565,0x3),(44575,0x3),(44585,0x3)] = true := by
  decide +kernel

private def c8_118 : run g8 8 4096 256 cl8 44595 [
(44595,0x3),(44605,0x3),(44615,0x3),(44625,0x3),
(44635,0x3),(44645,0x3),(44655,0x3),(44665,0x3),
(44675,0x3),(44685,0x3),(44695,0x3),(44705,0x3),
(44715,0x3),(44725,0x3),(44735,0x3),(44745,0x3),
(44755,0x3),(44765,0x3),(44775,0x3),(44785,0x3),
(44795,0x3),(44805,0x3),(44815,0x3),(44825,0x3),
(44835,0x3),(44845,0x3),(44855,0x3),(44865,0x3),
(44875,0x3),(44885,0x3),(44895,0x3),(44905,0x3),
(44915,0x3),(44925,0x3),(44935,0x3),(44945,0x3),
(44955,0x3),(44965,0x3),(44975,0x3),(44985,0x3),
(44995,0x3),(45005,0x3),(45015,0x3),(45025,0x3),
(45035,0x3),(45045,0x3),(45055,0x3),(45065,0x3),
(45075,0x3),(45085,0x3),(45095,0x3),(45105,0x3),
(45115,0x3),(45125,0x3),(45135,0x3),(45145,0x3),
(45155,0x3),(45165,0x3),(45175,0x3),(45185,0x3),
(45195,0x3),(45205,0x3),(45215,0x3),(45225,0x3)] = true := by
  decide +kernel

private def c8_119 : run g8 8 4096 256 cl8 45235 [
(45235,0x3),(45245,0x3),(45255,0x3),(45265,0x3),
(45275,0x3),(45285,0x3),(45295,0x3),(45305,0x3),
(45315,0x3),(45325,0x3),(45335,0x3),(45345,0x3),
(45355,0x3),(45365,0x3),(45375,0x3),(45385,0x3),
(45395,0x1002),(45405,0x1002),(45415,0x1002),(45425,0x1002),
(45435,0x1002),(45445,0x1002),(45455,0x1002),(45465,0x1002),
(45475,0x1002),(45485,0x1002),(45495,0x1002),(45505,0x1002),
(45515,0x1002),(45525,0x1002),(45535,0x1002),(45545,0x1002),
(45555,0x1002),(45565,0x1002),(45575,0x1002),(45585,0x1002),
(45595,0x1002),(45605,0x1002),(45615,0x1002),(45625,0x1002),
(45635,0x1002),(45645,0x1002),(45655,0x1002),(45665,0x1002),
(45675,0x1002),(45685,0x1002),(45695,0x1002),(45705,0x1002),
(45715,0x1002),(45725,0x1002),(45735,0x1002),(45745,0x1002),
(45755,0x1002),(45765,0x1002),(45775,0x1002),(45785,0x1002),
(45795,0x1002),(45805,0x1002),(45815,0x1002),(45825,0x1002),
(45835,0x1002),(45845,0x1002),(45855,0x1002),(45865,0x1002)] = true := by
  decide +kernel

private def c8_120 : run g8 8 4096 256 cl8 45875 [
(45875,0x1002),(45885,0x1002),(45895,0x1002),(45905,0x1002),
(45915,0x1002),(45925,0x1002),(45935,0x1002),(45945,0x1002),
(45955,0x1002),(45965,0x1002),(45975,0x1002),(45985,0x1002),
(45995,0x1002),(46005,0x1002),(46015,0x1002),(46025,0x1002),
(46035,0x1002),(46045,0x1002),(46055,0x1002),(46065,0x1002),
(46075,0x1002),(46085,0x1002),(46095,0x1002),(46105,0x1002),
(46115,0x1002),(46125,0x1002),(46135,0x1002),(46145,0x1002),
(46155,0x1002),(46165,0x1002),(46175,0x1002),(46185,0x1002),
(46195,0x1002),(46205,0x1002),(46215,0x1002),(46225,0x1002),
(46235,0x1002),(46245,0x1002),(46255,0x1002),(46265,0x1002),
(46275,0x1002),(46285,0x1002),(46295,0x1002),(46305,0x1002),
(46315,0x1002),(46325,0x1002),(46335,0x1002),(46345,0x1002),
(46355,0x1002),(46365,0x1002),(46375,0x1002),(46385,0x1002),
(46395,0x1002),(46405,0x2),(46415,0x2),(46425,0x2),
(46435,0x2),(46445,0x2),(46455,0x2),(46465,0x2),
(46475,0x2),(46485,0x2),(46495,0x2),(46505,0x2)] = true := by
  decide +kernel

private def c8_121 : run g8 8 4096 256 cl8 46515 [
(46515,0x2),(46525,0x2),(46535,0x2),(46545,0x2),
(46555,0x2),(46565,0x2),(46575,0x2),(46585,0x2),
(46595,0x2),(46605,0x2),(46615,0x2),(46625,0x2),
(46635,0x2),(46645,0x2),(46655,0x2),(46665,0x2),
(46675,0x2),(46685,0x2),(46695,0x2),(46705,0x2),
(46715,0x2),(46725,0x2),(46735,0x2),(46745,0x2),
(46755,0x2),(46765,0x2),(46775,0x2),(46785,0x2),
(46795,0x2),(46805,0x2),(46815,0x2),(46825,0x2),
(46835,0x2),(46845,0x2),(46855,0x2),(46865,0x2),
(46875,0x2),(46885,0x2),(46895,0x2),(46905,0x2),
(46915,0x2),(46925,0x2),(46935,0x2),(46945,0x2),
(46955,0x2),(46965,0x2),(46975,0x2),(46985,0x2),
(46995,0x2),(47005,0x2),(47015,0x2),(47025,0x2),
(47035,0x2),(47045,0x2),(47055,0x2),(47065,0x2),
(47075,0x2),(47085,0x2),(47095,0x2),(47105,0x2),
(47115,0x2),(47125,0x2),(47135,0x2),(47145,0x2)] = true := by
  decide +kernel

private def c8_122 : run g8 8 4096 256 cl8 47155 [
(47155,0x2),(47165,0x2),(47175,0x2),(47185,0x2),
(47195,0x2),(47205,0x2),(47215,0x2),(47225,0x2),
(47235,0x2),(47245,0x2),(47255,0x2),(47265,0x2),
(47275,0x2),(47285,0x2),(47295,0x2),(47305,0x2),
(47315,0x2),(47325,0x2),(47335,0x2),(47345,0x2),
(47355,0x2),(47365,0x2),(47375,0x2),(47385,0x2),
(47395,0x2),(47405,0x2),(47415,0x2),(47425,0x2),
(47435,0x2),(47445,0x2),(47455,0x2),(47465,0x2),
(47475,0x2),(47485,0x2),(47495,0x2),(47505,0x2),
(47515,0x2),(47525,0x2),(47535,0x2),(47545,0x2),
(47555,0x2),(47565,0x2),(47575,0x2),(47585,0x2),
(47595,0x2),(47605,0x2),(47615,0x2),(47625,0x2),
(47635,0x2),(47645,0x2),(47655,0x2),(47665,0x2),
(47675,0x2),(47685,0x2),(47695,0x2),(47705,0x2),
(47715,0x2),(47725,0x2),(47735,0x2),(47745,0x2),
(47755,0x2),(47765,0x2),(47775,0x2),(47785,0x2)] = true := by
  decide +kernel

private def c8_123 : run g8 8 4096 256 cl8 47795 [
(47795,0x2),(47805,0x2),(47815,0x2),(47825,0x2),
(47835,0x2),(47845,0x2),(47855,0x2),(47865,0x2),
(47875,0x2),(47885,0x2),(47895,0x2),(47905,0x2),
(47915,0x2),(47925,0x2),(47935,0x2),(47945,0x2),
(47955,0x2),(47965,0x2),(47975,0x2),(47985,0x2),
(47995,0x2),(48005,0x2),(48015,0x2),(48025,0x2),
(48035,0x2),(48045,0x2),(48055,0x2),(48065,0x2),
(48075,0x2),(48085,0x2),(48095,0x1001),(48105,0x1001),
(48115,0x1001),(48125,0x1001),(48135,0x1001),(48145,0x1001),
(48155,0x1001),(48165,0x1001),(48175,0x1001),(48185,0x1001),
(48195,0x1001),(48205,0x1001),(48215,0x1001),(48225,0x1001),
(48235,0x1001),(48245,0x1001),(48255,0x1001),(48265,0x1001),
(48275,0x1001),(48285,0x1001),(48295,0x1001),(48305,0x1001),
(48315,0x1001),(48325,0x1001),(48335,0x1001),(48345,0x1001),
(48355,0x1001),(48365,0x1001),(48375,0x1001),(48385,0x1001),
(48395,0x1001),(48405,0x1001),(48415,0x1001),(48425,0x1001)] = true := by
  decide +kernel

private def c8_124 : run g8 8 4096 256 cl8 48435 [
(48435,0x1001),(48445,0x1001),(48455,0x1001),(48465,0x1001),
(48475,0x1001),(48485,0x1001),(48495,0x1001),(48505,0x1001),
(48515,0x1001),(48525,0x1001),(48535,0x1001),(48545,0x1001),
(48555,0x1001),(48565,0x1001),(48575,0x1001),(48585,0x1001),
(48595,0x1001),(48605,0x1001),(48615,0x1001),(48625,0x1001),
(48635,0x1001),(48645,0x1001),(48655,0x1001),(48665,0x1001),
(48675,0x1001),(48685,0x1001),(48695,0x1001),(48705,0x1001),
(48715,0x1001),(48725,0x1001),(48735,0x1001),(48745,0x1001),
(48755,0x1001),(48765,0x1001),(48775,0x1001),(48785,0x1001),
(48795,0x1001),(48805,0x1001),(48815,0x1001),(48825,0x1001),
(48835,0x1001),(48845,0x1001),(48855,0x1001),(48865,0x1001),
(48875,0x1001),(48885,0x1001),(48895,0x1001),(48905,0x1001),
(48915,0x1001),(48925,0x1001),(48935,0x1001),(48945,0x1001),
(48955,0x1001),(48965,0x1001),(48975,0x1001),(48985,0x1001),
(48995,0x1001),(49005,0x1001),(49015,0x1001),(49025,0x1001),
(49035,0x1001),(49045,0x1001),(49055,0x1001),(49065,0x1001)] = true := by
  decide +kernel

private def c8_125 : run g8 8 4096 256 cl8 49075 [
(49075,0x1001),(49085,0x1001),(49095,0x1001),(49105,0x1001),
(49115,0x1001),(49125,0x1001),(49135,0x1001),(49145,0x1001),
(49155,0x1001),(49165,0x1),(49175,0x1),(49185,0x1),
(49195,0x1),(49205,0x1),(49215,0x1),(49225,0x1),
(49235,0x1),(49245,0x1),(49255,0x1),(49265,0x1),
(49275,0x1),(49285,0x1),(49295,0x1),(49305,0x1),
(49315,0x1),(49325,0x1),(49335,0x1),(49345,0x1),
(49355,0x1),(49365,0x1),(49375,0x1),(49385,0x1),
(49395,0x1),(49405,0x1),(49415,0x1),(49425,0x1),
(49435,0x1),(49445,0x1),(49455,0x1),(49465,0x1),
(49475,0x1),(49485,0x1),(49495,0x1),(49505,0x1),
(49515,0x1),(49525,0x1),(49535,0x1),(49545,0x1),
(49555,0x1),(49565,0x1),(49575,0x1),(49585,0x1),
(49595,0x1),(49605,0x1),(49615,0x1),(49625,0x1),
(49635,0x1),(49645,0x1),(49655,0x1),(49665,0x1),
(49675,0x1),(49685,0x1),(49695,0x1),(49705,0x1)] = true := by
  decide +kernel

private def c8_126 : run g8 8 4096 256 cl8 49715 [
(49715,0x1),(49725,0x1),(49735,0x1),(49745,0x1),
(49755,0x1),(49765,0x1),(49775,0x1),(49785,0x1),
(49795,0x1),(49805,0x1),(49815,0x1),(49825,0x1),
(49835,0x1),(49845,0x1),(49855,0x1),(49865,0x1),
(49875,0x1),(49885,0x1),(49895,0x1),(49905,0x1),
(49915,0x1),(49925,0x1),(49935,0x1),(49945,0x1),
(49955,0x1),(49965,0x1),(49975,0x1),(49985,0x1),
(49995,0x1),(50005,0x1),(50015,0x1),(50025,0x1),
(50035,0x1),(50045,0x1),(50055,0x1),(50065,0x1),
(50075,0x1),(50085,0x1),(50095,0x1),(50105,0x1),
(50115,0x1),(50125,0x1),(50135,0x1),(50145,0x1),
(50155,0x1),(50165,0x1),(50175,0x1),(50185,0x1),
(50195,0x1),(50205,0x1),(50215,0x1),(50225,0x1),
(50235,0x1),(50245,0x1),(50255,0x1),(50265,0x1),
(50275,0x1),(50285,0x1),(50295,0x1),(50305,0x1),
(50315,0x1),(50325,0x1),(50335,0x1),(50345,0x1)] = true := by
  decide +kernel

private def c8_127 : run g8 8 4096 256 cl8 50355 [
(50355,0x1),(50365,0x1),(50375,0x1),(50385,0x1),
(50395,0x1),(50405,0x1),(50415,0x1),(50425,0x1),
(50435,0x1),(50445,0x1),(50455,0x1),(50465,0x1),
(50475,0x1),(50485,0x1),(50495,0x1),(50505,0x1),
(50515,0x1),(50525,0x1),(50535,0x1),(50545,0x1),
(50555,0x1),(50565,0x1),(50575,0x1),(50585,0x1),
(50595,0x1),(50605,0x1),(50615,0x1),(50625,0x1),
(50635,0x1),(50645,0x1),(50655,0x1),(50665,0x1),
(50675,0x1),(50685,0x1),(50695,0x1),(50705,0x1),
(50715,0x1),(50725,0x1),(50735,0x1),(50745,0x1),
(50755,0x1),(50765,0x1),(50775,0x1),(50785,0x1),
(50795,0x1),(50805,0x1),(50815,0x1),(50825,0x1),
(50835,0x1),(50845,0x1),(50855,0x1),(50865,0x1),
(50875,0x1),(50885,0x1),(50895,0x1),(50905,0x1),
(50915,0x1),(50925,0x1),(50935,0x1),(50945,0x1),
(50955,0x1),(50965,0x1),(50975,0x1),(50985,0x1)] = true := by
  decide +kernel

private def c8_128 : run g8 8 4096 256 cl8 50995 [
(50995,0x1),(51005,0x1),(51015,0x1),(51025,0x1),
(51035,0x1),(51045,0x1),(51055,0x1),(51065,0x1),
(51075,0x1),(51085,0x1),(51095,0x1),(51105,0x1),
(51115,0x1),(51125,0x1),(51135,0x1),(51145,0x1),
(51155,0x1),(51165,0x1),(51175,0x1),(51185,0x1),
(51195,0x1),(51205,0x1),(51215,0x1),(51225,0x1),
(51235,0x1),(51245,0x1),(51255,0x1),(51265,0x1),
(51275,0x1),(51285,0x1),(51295,0x1),(51305,0x1),
(51315,0x1),(51325,0x1),(51335,0x1),(51345,0x1),
(51355,0x1),(51365,0x1),(51375,0x1),(51385,0x1),
(51395,0x1),(51405,0x1),(51415,0x1),(51425,0x1),
(51435,0x1),(51445,0x1),(51455,0x1),(51465,0x1),
(51475,0x1),(51485,0x1),(51495,0x1),(51505,0x1),
(51515,0x1),(51525,0x1),(51535,0x1),(51545,0x1),
(51555,0x1),(51565,0x1),(51575,0x1),(51585,0x1),
(51595,0x1),(51605,0x1),(51615,0x1),(51625,0x1)] = true := by
  decide +kernel

private def c8_129 : run g8 8 4096 256 cl8 51635 [
(51635,0x1),(51645,0x1),(51655,0x1),(51665,0x1),
(51675,0x1),(51685,0x1),(51695,0x1),(51705,0x1),
(51715,0x1),(51725,0x1),(51735,0x1),(51745,0x1),
(51755,0x1),(51765,0x1),(51775,0x1),(51785,0x1),
(51795,0x1),(51805,0x1),(51815,0x1),(51825,0x1),
(51835,0x1),(51845,0x1),(51855,0x1),(51865,0x1),
(51875,0x1),(51885,0x1),(51895,0x1),(51905,0x1),
(51915,0x1),(51925,0x1),(51935,0x1),(51945,0x1),
(51955,0x1),(51965,0x1),(51975,0x1),(51985,0x1),
(51995,0x1),(52005,0x1),(52015,0x1),(52025,0x1),
(52035,0x1),(52045,0x1),(52055,0x1),(52065,0x1),
(52075,0x1),(52085,0x1),(52095,0x1),(52105,0x1),
(52115,0x1),(52125,0x1),(52135,0x1),(52145,0x1),
(52155,0x1),(52165,0x1),(52175,0x1),(52185,0x1),
(52195,0x1),(52205,0x1),(52215,0x1),(52225,0x1),
(52235,0x1),(52245,0x1),(52255,0x1),(52265,0x1)] = true := by
  decide +kernel

private def c8_130 : run g8 8 4096 256 cl8 52275 [
(52275,0x1),(52285,0x1),(52295,0x1),(52305,0x1),
(52315,0x1),(52325,0x1),(52335,0x1),(52345,0x1),
(52355,0x1),(52365,0x1),(52375,0x1),(52385,0x1),
(52395,0x1),(52405,0x1),(52415,0x1),(52425,0x1),
(52435,0x1),(52445,0x1),(52455,0x1),(52465,0x1),
(52475,0x1),(52485,0x1),(52495,0x1),(52505,0x1),
(52515,0x1),(52525,0x1),(52535,0x1),(52545,0x1),
(52555,0x1),(52565,0x1),(52575,0x1),(52585,0x1),
(52595,0x1),(52605,0x1),(52615,0x1),(52625,0x1),
(52635,0x1),(52645,0x1),(52655,0x1),(52665,0x1),
(52675,0x1),(52685,0x1),(52695,0x1),(52705,0x1),
(52715,0x1),(52725,0x1),(52735,0x1),(52745,0x1),
(52755,0x1),(52765,0x1),(52775,0x1),(52785,0x1),
(52795,0x1),(52805,0x1),(52815,0x1),(52825,0x1),
(52835,0x1),(52845,0x1),(52855,0x1),(52865,0x1),
(52875,0x1),(52885,0x1),(52895,0x1),(52905,0x1)] = true := by
  decide +kernel

private def c8_131 : run g8 8 4096 256 cl8 52915 [
(52915,0x1),(52925,0x1),(52935,0x1),(52945,0x1),
(52955,0x1),(52965,0x1),(52975,0x1),(52985,0x1),
(52995,0x1),(53005,0x1),(53015,0x1),(53025,0x1),
(53035,0x1),(53045,0x1),(53055,0x1),(53065,0x1),
(53075,0x1),(53085,0x1),(53095,0x1),(53105,0x1000),
(53115,0x1000),(53125,0x1000),(53135,0x1000),(53145,0x1000),
(53155,0x1000),(53165,0x1000),(53175,0x1000),(53185,0x1000),
(53195,0x1000),(53205,0x1000),(53215,0x1000),(53225,0x1000),
(53235,0x1000),(53245,0x1000),(53255,0x1000),(53265,0x1000),
(53275,0x1000),(53285,0x1000),(53295,0x1000),(53305,0x1000),
(53315,0x1000),(53325,0x1000),(53335,0x1000),(53345,0x1000),
(53355,0x1000),(53365,0x1000),(53375,0x1000),(53385,0x1000),
(53395,0x1000),(53405,0x1000),(53415,0x1000),(53425,0x1000),
(53435,0x1000),(53445,0x1000),(53455,0x1000),(53465,0x1000),
(53475,0x1000),(53485,0x1000),(53495,0x1000),(53505,0x1000),
(53515,0x1000),(53525,0x1000),(53535,0x1000),(53545,0x1000)] = true := by
  decide +kernel

private def c8_132 : run g8 8 4096 256 cl8 53555 [
(53555,0x1000),(53565,0x1000),(53575,0x1000),(53585,0x1000),
(53595,0x1000),(53605,0x1000),(53615,0x1000),(53625,0x1000),
(53635,0x1000),(53645,0x1000),(53655,0x1000),(53665,0x1000),
(53675,0x1000),(53685,0x1000),(53695,0x1000),(53705,0x1000),
(53715,0x1000),(53725,0x1000),(53735,0x1000),(53745,0x1000),
(53755,0x1000),(53765,0x1000),(53775,0x1000),(53785,0x1000),
(53795,0x1000),(53805,0x1000),(53815,0x1000),(53825,0x1000),
(53835,0x1000),(53845,0x1000),(53855,0x1000),(53865,0x1000),
(53875,0x1000),(53885,0x1000),(53895,0x1000),(53905,0x1000),
(53915,0x1000),(53925,0x1000),(53935,0x1000),(53945,0x1000),
(53955,0x1000),(53965,0x1000),(53975,0x1000),(53985,0x1000),
(53995,0x1000),(54005,0x1000),(54015,0x1000),(54025,0x1000),
(54035,0x1000),(54045,0x1000),(54055,0x1000),(54065,0x1000),
(54075,0x1000),(54085,0x1000),(54095,0x1000),(54105,0x1000),
(54115,0x1000),(54125,0x1000),(54135,0x1000),(54145,0x1000),
(54155,0x1000),(54165,0x1000),(54175,0x1000),(54185,0x1000)] = true := by
  decide +kernel

private def c8_133 : run g8 8 4096 256 cl8 54195 [
(54195,0x1000),(54205,0x1000),(54215,0x1000),(54225,0x1000),
(54235,0x1000),(54245,0x1000),(54255,0x1000),(54265,0x1000),
(54275,0x1000),(54285,0x0),(54295,0x0),(54305,0x0),
(54315,0x0),(54325,0x0),(54335,0x0),(54345,0x0),
(54355,0x0),(54365,0x0),(54375,0x0),(54385,0x0),
(54395,0x0),(54405,0x0),(54415,0x0),(54425,0x0),
(54435,0x0),(54445,0x0),(54455,0x0),(54465,0x0),
(54475,0x0),(54485,0x0),(54495,0x0),(54505,0x0),
(54515,0x0),(54525,0x0),(54535,0x0),(54545,0x0),
(54555,0x0),(54565,0x0),(54575,0x0),(54585,0x0),
(54595,0x0),(54605,0x0),(54615,0x0),(54625,0x0),
(54635,0x0),(54645,0x0),(54655,0x0),(54665,0x0),
(54675,0x0),(54685,0x0),(54695,0x0),(54705,0x0),
(54715,0x0),(54725,0x0),(54735,0x0),(54745,0x0),
(54755,0x0),(54765,0x0),(54775,0x0),(54785,0x0),
(54795,0x0),(54805,0x0),(54815,0x0),(54825,0x0)] = true := by
  decide +kernel

private def c8_134 : run g8 8 4096 256 cl8 54835 [
(54835,0x0),(54845,0x0),(54855,0x0),(54865,0x0),
(54875,0x0),(54885,0x0),(54895,0x0),(54905,0x0),
(54915,0x0),(54925,0x0),(54935,0x0),(54945,0x0),
(54955,0x0),(54965,0x0),(54975,0x0),(54985,0x0),
(54995,0x0),(55005,0x0),(55015,0x0),(55025,0x0),
(55035,0x0),(55045,0x0),(55055,0x0),(55065,0x0),
(55075,0x0),(55085,0x0),(55095,0x0),(55105,0x0),
(55115,0x0),(55125,0x0),(55135,0x0),(55145,0x0),
(55155,0x0),(55165,0x0),(55175,0x0),(55185,0x0),
(55195,0x0),(55205,0x0),(55215,0x0),(55225,0x0),
(55235,0x0),(55245,0x0),(55255,0x0),(55265,0x0),
(55275,0x0),(55285,0x0),(55295,0x0),(55305,0x0),
(55315,0x0),(55325,0x0),(55335,0x0),(55345,0x0),
(55355,0x0),(55365,0x0),(55375,0x0),(55385,0x0),
(55395,0x0),(55405,0x0),(55415,0x0),(55425,0x0),
(55435,0x0),(55445,0x0),(55455,0x0),(55465,0x0)] = true := by
  decide +kernel

private def c8_135 : run g8 8 4096 256 cl8 55475 [
(55475,0x0),(55485,0x0),(55495,0x0),(55505,0x0),
(55515,0x0),(55525,0x0),(55535,0x0),(55545,0x0),
(55555,0x0),(55565,0x0),(55575,0x0),(55585,0x0),
(55595,0x0),(55605,0x0),(55615,0x0),(55625,0x0),
(55635,0x0),(55645,0x0),(55655,0x0),(55665,0x0),
(55675,0x0),(55685,0x0),(55695,0x0),(55705,0x0),
(55715,0x0),(55725,0x0),(55735,0x0),(55745,0x0),
(55755,0x0),(55765,0x0),(55775,0x0),(55785,0x0),
(55795,0x0),(55805,0x0),(55815,0x0),(55825,0x0),
(55835,0x0),(55845,0x0),(55855,0x0),(55865,0x0),
(55875,0x0),(55885,0x0),(55895,0x0),(55905,0x0),
(55915,0x0),(55925,0x0),(55935,0x0),(55945,0x0),
(55955,0x0),(55965,0x0),(55975,0x0),(55985,0x0),
(55995,0x0),(56005,0x0),(56015,0x0),(56025,0x0),
(56035,0x0),(56045,0x0),(56055,0x0),(56065,0x0),
(56075,0x0),(56085,0x0),(56095,0x0),(56105,0x0)] = true := by
  decide +kernel

private def c8_136 : run g8 8 4096 256 cl8 56115 [
(56115,0x0),(56125,0x0),(56135,0x0),(56145,0x0),
(56155,0x0),(56165,0x0),(56175,0x0),(56185,0x0),
(56195,0x0),(56205,0x0),(56215,0x0),(56225,0x0),
(56235,0x0),(56245,0x0),(56255,0x0),(56265,0x0),
(56275,0x0),(56285,0x0),(56295,0x0),(56305,0x0),
(56315,0x0),(56325,0x0),(56335,0x0),(56345,0x0),
(56355,0x0),(56365,0x0),(56375,0x0),(56385,0x0),
(56395,0x0),(56405,0x0),(56415,0x0),(56425,0x0),
(56435,0x0),(56445,0x0),(56455,0x0),(56465,0x0),
(56475,0x0),(56485,0x0),(56495,0x0),(56505,0x0),
(56515,0x0),(56525,0x0),(56535,0x0),(56545,0x0),
(56555,0x0),(56565,0x0),(56575,0x0),(56585,0x0),
(56595,0x0),(56605,0x0),(56615,0x0),(56625,0x0),
(56635,0x0),(56645,0x0),(56655,0x0),(56665,0x0),
(56675,0x0),(56685,0x0),(56695,0x0),(56705,0x0),
(56715,0x0),(56725,0x0),(56735,0x0),(56745,0x0)] = true := by
  decide +kernel

private def c8_137 : run g8 8 4096 256 cl8 56755 [
(56755,0x0),(56765,0x0),(56775,0x0),(56785,0x0),
(56795,0x0),(56805,0x0),(56815,0x0),(56825,0x0),
(56835,0x0),(56845,0x0),(56855,0x0),(56865,0x0),
(56875,0x0),(56885,0x0),(56895,0x0),(56905,0x0),
(56915,0x0),(56925,0x0),(56935,0x0),(56945,0x0),
(56955,0x0),(56965,0x0),(56975,0x0),(56985,0x0),
(56995,0x0),(57005,0x0),(57015,0x0),(57025,0x0),
(57035,0x0),(57045,0x0),(57055,0x0),(57065,0x0),
(57075,0x0),(57085,0x0),(57095,0x0),(57105,0x0),
(57115,0x0)] = true := by
  decide +kernel

private theorem q8_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 2145) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 1005 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 435 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 25 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c8_0 hk
      · rcases Nat.lt_or_ge d 245 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 25 + 10 * k := ⟨(d - 25) / 10, by omega, by omega⟩
          exact run_sound _ 25 k c8_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 245 + 10 * k := ⟨(d - 245) / 10, by omega, by omega⟩
          exact run_sound _ 245 k c8_2 hk
    · rcases Nat.lt_or_ge d 625 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 435 + 10 * k := ⟨(d - 435) / 10, by omega, by omega⟩
        exact run_sound _ 435 k c8_3 hk
      · rcases Nat.lt_or_ge d 815 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 625 + 10 * k := ⟨(d - 625) / 10, by omega, by omega⟩
          exact run_sound _ 625 k c8_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 815 + 10 * k := ⟨(d - 815) / 10, by omega, by omega⟩
          exact run_sound _ 815 k c8_5 hk
  · rcases Nat.lt_or_ge d 1575 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 1195 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1005 + 10 * k := ⟨(d - 1005) / 10, by omega, by omega⟩
        exact run_sound _ 1005 k c8_6 hk
      · rcases Nat.lt_or_ge d 1385 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1195 + 10 * k := ⟨(d - 1195) / 10, by omega, by omega⟩
          exact run_sound _ 1195 k c8_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1385 + 10 * k := ⟨(d - 1385) / 10, by omega, by omega⟩
          exact run_sound _ 1385 k c8_8 hk
    · rcases Nat.lt_or_ge d 1765 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1575 + 10 * k := ⟨(d - 1575) / 10, by omega, by omega⟩
        exact run_sound _ 1575 k c8_9 hk
      · rcases Nat.lt_or_ge d 1955 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1765 + 10 * k := ⟨(d - 1765) / 10, by omega, by omega⟩
          exact run_sound _ 1765 k c8_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 1955 + 10 * k := ⟨(d - 1955) / 10, by omega, by omega⟩
          exact run_sound _ 1955 k c8_11 hk

private theorem q8_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 2145 ≤ d) (hd : d < 4425) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 3285 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 2715 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 2335 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 2145 + 10 * k := ⟨(d - 2145) / 10, by omega, by omega⟩
        exact run_sound _ 2145 k c8_12 hk
      · rcases Nat.lt_or_ge d 2525 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 2335 + 10 * k := ⟨(d - 2335) / 10, by omega, by omega⟩
          exact run_sound _ 2335 k c8_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 2525 + 10 * k := ⟨(d - 2525) / 10, by omega, by omega⟩
          exact run_sound _ 2525 k c8_14 hk
    · rcases Nat.lt_or_ge d 2905 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 2715 + 10 * k := ⟨(d - 2715) / 10, by omega, by omega⟩
        exact run_sound _ 2715 k c8_15 hk
      · rcases Nat.lt_or_ge d 3095 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 2905 + 10 * k := ⟨(d - 2905) / 10, by omega, by omega⟩
          exact run_sound _ 2905 k c8_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 3095 + 10 * k := ⟨(d - 3095) / 10, by omega, by omega⟩
          exact run_sound _ 3095 k c8_17 hk
  · rcases Nat.lt_or_ge d 3855 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 3475 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 3285 + 10 * k := ⟨(d - 3285) / 10, by omega, by omega⟩
        exact run_sound _ 3285 k c8_18 hk
      · rcases Nat.lt_or_ge d 3665 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 3475 + 10 * k := ⟨(d - 3475) / 10, by omega, by omega⟩
          exact run_sound _ 3475 k c8_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 3665 + 10 * k := ⟨(d - 3665) / 10, by omega, by omega⟩
          exact run_sound _ 3665 k c8_20 hk
    · rcases Nat.lt_or_ge d 4045 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 3855 + 10 * k := ⟨(d - 3855) / 10, by omega, by omega⟩
        exact run_sound _ 3855 k c8_21 hk
      · rcases Nat.lt_or_ge d 4235 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4045 + 10 * k := ⟨(d - 4045) / 10, by omega, by omega⟩
          exact run_sound _ 4045 k c8_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4235 + 10 * k := ⟨(d - 4235) / 10, by omega, by omega⟩
          exact run_sound _ 4235 k c8_23 hk

private theorem q8_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 4425 ≤ d) (hd : d < 6775) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 5575 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 4995 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 4615 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4425 + 10 * k := ⟨(d - 4425) / 10, by omega, by omega⟩
        exact run_sound _ 4425 k c8_24 hk
      · rcases Nat.lt_or_ge d 4805 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4615 + 10 * k := ⟨(d - 4615) / 10, by omega, by omega⟩
          exact run_sound _ 4615 k c8_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4805 + 10 * k := ⟨(d - 4805) / 10, by omega, by omega⟩
          exact run_sound _ 4805 k c8_26 hk
    · rcases Nat.lt_or_ge d 5185 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4995 + 10 * k := ⟨(d - 4995) / 10, by omega, by omega⟩
        exact run_sound _ 4995 k c8_27 hk
      · rcases Nat.lt_or_ge d 5375 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 5185 + 10 * k := ⟨(d - 5185) / 10, by omega, by omega⟩
          exact run_sound _ 5185 k c8_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 5375 + 10 * k := ⟨(d - 5375) / 10, by omega, by omega⟩
          exact run_sound _ 5375 k c8_29 hk
  · rcases Nat.lt_or_ge d 6175 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 5775 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 5575 + 10 * k := ⟨(d - 5575) / 10, by omega, by omega⟩
        exact run_sound _ 5575 k c8_30 hk
      · rcases Nat.lt_or_ge d 5975 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 5775 + 10 * k := ⟨(d - 5775) / 10, by omega, by omega⟩
          exact run_sound _ 5775 k c8_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 5975 + 10 * k := ⟨(d - 5975) / 10, by omega, by omega⟩
          exact run_sound _ 5975 k c8_32 hk
    · rcases Nat.lt_or_ge d 6375 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 6175 + 10 * k := ⟨(d - 6175) / 10, by omega, by omega⟩
        exact run_sound _ 6175 k c8_33 hk
      · rcases Nat.lt_or_ge d 6575 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 6375 + 10 * k := ⟨(d - 6375) / 10, by omega, by omega⟩
          exact run_sound _ 6375 k c8_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 6575 + 10 * k := ⟨(d - 6575) / 10, by omega, by omega⟩
          exact run_sound _ 6575 k c8_35 hk

private theorem q8_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 6775 ≤ d) (hd : d < 9295) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 8005 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 7375 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 6975 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 6775 + 10 * k := ⟨(d - 6775) / 10, by omega, by omega⟩
        exact run_sound _ 6775 k c8_36 hk
      · rcases Nat.lt_or_ge d 7175 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 6975 + 10 * k := ⟨(d - 6975) / 10, by omega, by omega⟩
          exact run_sound _ 6975 k c8_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 7175 + 10 * k := ⟨(d - 7175) / 10, by omega, by omega⟩
          exact run_sound _ 7175 k c8_38 hk
    · rcases Nat.lt_or_ge d 7585 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 7375 + 10 * k := ⟨(d - 7375) / 10, by omega, by omega⟩
        exact run_sound _ 7375 k c8_39 hk
      · rcases Nat.lt_or_ge d 7795 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 7585 + 10 * k := ⟨(d - 7585) / 10, by omega, by omega⟩
          exact run_sound _ 7585 k c8_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 7795 + 10 * k := ⟨(d - 7795) / 10, by omega, by omega⟩
          exact run_sound _ 7795 k c8_41 hk
  · rcases Nat.lt_or_ge d 8635 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 8215 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 8005 + 10 * k := ⟨(d - 8005) / 10, by omega, by omega⟩
        exact run_sound _ 8005 k c8_42 hk
      · rcases Nat.lt_or_ge d 8425 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 8215 + 10 * k := ⟨(d - 8215) / 10, by omega, by omega⟩
          exact run_sound _ 8215 k c8_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 8425 + 10 * k := ⟨(d - 8425) / 10, by omega, by omega⟩
          exact run_sound _ 8425 k c8_44 hk
    · rcases Nat.lt_or_ge d 8855 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 8635 + 10 * k := ⟨(d - 8635) / 10, by omega, by omega⟩
        exact run_sound _ 8635 k c8_45 hk
      · rcases Nat.lt_or_ge d 9075 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 8855 + 10 * k := ⟨(d - 8855) / 10, by omega, by omega⟩
          exact run_sound _ 8855 k c8_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 9075 + 10 * k := ⟨(d - 9075) / 10, by omega, by omega⟩
          exact run_sound _ 9075 k c8_47 hk

private theorem q8_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9295 ≤ d) (hd : d < 12165) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 10665 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 9965 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 9515 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 9295 + 10 * k := ⟨(d - 9295) / 10, by omega, by omega⟩
        exact run_sound _ 9295 k c8_48 hk
      · rcases Nat.lt_or_ge d 9735 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 9515 + 10 * k := ⟨(d - 9515) / 10, by omega, by omega⟩
          exact run_sound _ 9515 k c8_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 9735 + 10 * k := ⟨(d - 9735) / 10, by omega, by omega⟩
          exact run_sound _ 9735 k c8_50 hk
    · rcases Nat.lt_or_ge d 10195 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 9965 + 10 * k := ⟨(d - 9965) / 10, by omega, by omega⟩
        exact run_sound _ 9965 k c8_51 hk
      · rcases Nat.lt_or_ge d 10425 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 10195 + 10 * k := ⟨(d - 10195) / 10, by omega, by omega⟩
          exact run_sound _ 10195 k c8_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 10425 + 10 * k := ⟨(d - 10425) / 10, by omega, by omega⟩
          exact run_sound _ 10425 k c8_53 hk
  · rcases Nat.lt_or_ge d 11395 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 10905 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 10665 + 10 * k := ⟨(d - 10665) / 10, by omega, by omega⟩
        exact run_sound _ 10665 k c8_54 hk
      · rcases Nat.lt_or_ge d 11145 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 10905 + 10 * k := ⟨(d - 10905) / 10, by omega, by omega⟩
          exact run_sound _ 10905 k c8_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 11145 + 10 * k := ⟨(d - 11145) / 10, by omega, by omega⟩
          exact run_sound _ 11145 k c8_56 hk
    · rcases Nat.lt_or_ge d 11645 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 11395 + 10 * k := ⟨(d - 11395) / 10, by omega, by omega⟩
        exact run_sound _ 11395 k c8_57 hk
      · rcases Nat.lt_or_ge d 11905 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 11645 + 10 * k := ⟨(d - 11645) / 10, by omega, by omega⟩
          exact run_sound _ 11645 k c8_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 11905 + 10 * k := ⟨(d - 11905) / 10, by omega, by omega⟩
          exact run_sound _ 11905 k c8_59 hk

private theorem q8_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 12165 ≤ d) (hd : d < 16095) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 13885 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 12985 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 12435 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 27 ∧ d = 12165 + 10 * k := ⟨(d - 12165) / 10, by omega, by omega⟩
        exact run_sound _ 12165 k c8_60 hk
      · rcases Nat.lt_or_ge d 12705 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 27 ∧ d = 12435 + 10 * k := ⟨(d - 12435) / 10, by omega, by omega⟩
          exact run_sound _ 12435 k c8_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 28 ∧ d = 12705 + 10 * k := ⟨(d - 12705) / 10, by omega, by omega⟩
          exact run_sound _ 12705 k c8_62 hk
    · rcases Nat.lt_or_ge d 13275 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 29 ∧ d = 12985 + 10 * k := ⟨(d - 12985) / 10, by omega, by omega⟩
        exact run_sound _ 12985 k c8_63 hk
      · rcases Nat.lt_or_ge d 13575 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 13275 + 10 * k := ⟨(d - 13275) / 10, by omega, by omega⟩
          exact run_sound _ 13275 k c8_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 31 ∧ d = 13575 + 10 * k := ⟨(d - 13575) / 10, by omega, by omega⟩
          exact run_sound _ 13575 k c8_65 hk
  · rcases Nat.lt_or_ge d 14895 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 14205 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 32 ∧ d = 13885 + 10 * k := ⟨(d - 13885) / 10, by omega, by omega⟩
        exact run_sound _ 13885 k c8_66 hk
      · rcases Nat.lt_or_ge d 14545 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 34 ∧ d = 14205 + 10 * k := ⟨(d - 14205) / 10, by omega, by omega⟩
          exact run_sound _ 14205 k c8_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 35 ∧ d = 14545 + 10 * k := ⟨(d - 14545) / 10, by omega, by omega⟩
          exact run_sound _ 14545 k c8_68 hk
    · rcases Nat.lt_or_ge d 15265 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 37 ∧ d = 14895 + 10 * k := ⟨(d - 14895) / 10, by omega, by omega⟩
        exact run_sound _ 14895 k c8_69 hk
      · rcases Nat.lt_or_ge d 15665 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 40 ∧ d = 15265 + 10 * k := ⟨(d - 15265) / 10, by omega, by omega⟩
          exact run_sound _ 15265 k c8_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 43 ∧ d = 15665 + 10 * k := ⟨(d - 15665) / 10, by omega, by omega⟩
          exact run_sound _ 15665 k c8_71 hk

private theorem q8_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 16095 ≤ d) (hd : d < 22835) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 18995 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 17135 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 16555 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 46 ∧ d = 16095 + 10 * k := ⟨(d - 16095) / 10, by omega, by omega⟩
        exact run_sound _ 16095 k c8_72 hk
      · rcases Nat.lt_or_ge d 17065 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 51 ∧ d = 16555 + 10 * k := ⟨(d - 16555) / 10, by omega, by omega⟩
          exact run_sound _ 16555 k c8_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 7 ∧ d = 17065 + 10 * k := ⟨(d - 17065) / 10, by omega, by omega⟩
          exact run_sound _ 17065 k c8_74 hk
    · rcases Nat.lt_or_ge d 17715 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 58 ∧ d = 17135 + 10 * k := ⟨(d - 17135) / 10, by omega, by omega⟩
        exact run_sound _ 17135 k c8_75 hk
      · rcases Nat.lt_or_ge d 18355 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 17715 + 10 * k := ⟨(d - 17715) / 10, by omega, by omega⟩
          exact run_sound _ 17715 k c8_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 18355 + 10 * k := ⟨(d - 18355) / 10, by omega, by omega⟩
          exact run_sound _ 18355 k c8_77 hk
  · rcases Nat.lt_or_ge d 20915 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 19635 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 18995 + 10 * k := ⟨(d - 18995) / 10, by omega, by omega⟩
        exact run_sound _ 18995 k c8_78 hk
      · rcases Nat.lt_or_ge d 20275 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 19635 + 10 * k := ⟨(d - 19635) / 10, by omega, by omega⟩
          exact run_sound _ 19635 k c8_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 20275 + 10 * k := ⟨(d - 20275) / 10, by omega, by omega⟩
          exact run_sound _ 20275 k c8_80 hk
    · rcases Nat.lt_or_ge d 21555 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 20915 + 10 * k := ⟨(d - 20915) / 10, by omega, by omega⟩
        exact run_sound _ 20915 k c8_81 hk
      · rcases Nat.lt_or_ge d 22195 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 21555 + 10 * k := ⟨(d - 21555) / 10, by omega, by omega⟩
          exact run_sound _ 21555 k c8_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 22195 + 10 * k := ⟨(d - 22195) / 10, by omega, by omega⟩
          exact run_sound _ 22195 k c8_83 hk

private theorem q8_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 22835 ≤ d) (hd : d < 30515) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 26675 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 24755 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 23475 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 22835 + 10 * k := ⟨(d - 22835) / 10, by omega, by omega⟩
        exact run_sound _ 22835 k c8_84 hk
      · rcases Nat.lt_or_ge d 24115 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 23475 + 10 * k := ⟨(d - 23475) / 10, by omega, by omega⟩
          exact run_sound _ 23475 k c8_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 24115 + 10 * k := ⟨(d - 24115) / 10, by omega, by omega⟩
          exact run_sound _ 24115 k c8_86 hk
    · rcases Nat.lt_or_ge d 25395 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 24755 + 10 * k := ⟨(d - 24755) / 10, by omega, by omega⟩
        exact run_sound _ 24755 k c8_87 hk
      · rcases Nat.lt_or_ge d 26035 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 25395 + 10 * k := ⟨(d - 25395) / 10, by omega, by omega⟩
          exact run_sound _ 25395 k c8_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 26035 + 10 * k := ⟨(d - 26035) / 10, by omega, by omega⟩
          exact run_sound _ 26035 k c8_89 hk
  · rcases Nat.lt_or_ge d 28595 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 27315 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 26675 + 10 * k := ⟨(d - 26675) / 10, by omega, by omega⟩
        exact run_sound _ 26675 k c8_90 hk
      · rcases Nat.lt_or_ge d 27955 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 27315 + 10 * k := ⟨(d - 27315) / 10, by omega, by omega⟩
          exact run_sound _ 27315 k c8_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 27955 + 10 * k := ⟨(d - 27955) / 10, by omega, by omega⟩
          exact run_sound _ 27955 k c8_92 hk
    · rcases Nat.lt_or_ge d 29235 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 28595 + 10 * k := ⟨(d - 28595) / 10, by omega, by omega⟩
        exact run_sound _ 28595 k c8_93 hk
      · rcases Nat.lt_or_ge d 29875 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 29235 + 10 * k := ⟨(d - 29235) / 10, by omega, by omega⟩
          exact run_sound _ 29235 k c8_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 29875 + 10 * k := ⟨(d - 29875) / 10, by omega, by omega⟩
          exact run_sound _ 29875 k c8_95 hk

private theorem q8_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 30515 ≤ d) (hd : d < 38195) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 34355 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 32435 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 31155 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 30515 + 10 * k := ⟨(d - 30515) / 10, by omega, by omega⟩
        exact run_sound _ 30515 k c8_96 hk
      · rcases Nat.lt_or_ge d 31795 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 31155 + 10 * k := ⟨(d - 31155) / 10, by omega, by omega⟩
          exact run_sound _ 31155 k c8_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 31795 + 10 * k := ⟨(d - 31795) / 10, by omega, by omega⟩
          exact run_sound _ 31795 k c8_98 hk
    · rcases Nat.lt_or_ge d 33075 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 32435 + 10 * k := ⟨(d - 32435) / 10, by omega, by omega⟩
        exact run_sound _ 32435 k c8_99 hk
      · rcases Nat.lt_or_ge d 33715 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 33075 + 10 * k := ⟨(d - 33075) / 10, by omega, by omega⟩
          exact run_sound _ 33075 k c8_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 33715 + 10 * k := ⟨(d - 33715) / 10, by omega, by omega⟩
          exact run_sound _ 33715 k c8_101 hk
  · rcases Nat.lt_or_ge d 36275 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 34995 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34355 + 10 * k := ⟨(d - 34355) / 10, by omega, by omega⟩
        exact run_sound _ 34355 k c8_102 hk
      · rcases Nat.lt_or_ge d 35635 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34995 + 10 * k := ⟨(d - 34995) / 10, by omega, by omega⟩
          exact run_sound _ 34995 k c8_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 35635 + 10 * k := ⟨(d - 35635) / 10, by omega, by omega⟩
          exact run_sound _ 35635 k c8_104 hk
    · rcases Nat.lt_or_ge d 36915 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36275 + 10 * k := ⟨(d - 36275) / 10, by omega, by omega⟩
        exact run_sound _ 36275 k c8_105 hk
      · rcases Nat.lt_or_ge d 37555 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36915 + 10 * k := ⟨(d - 36915) / 10, by omega, by omega⟩
          exact run_sound _ 36915 k c8_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 37555 + 10 * k := ⟨(d - 37555) / 10, by omega, by omega⟩
          exact run_sound _ 37555 k c8_107 hk

private theorem q8_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 38195 ≤ d) (hd : d < 45875) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 42035 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 40115 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 38835 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38195 + 10 * k := ⟨(d - 38195) / 10, by omega, by omega⟩
        exact run_sound _ 38195 k c8_108 hk
      · rcases Nat.lt_or_ge d 39475 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38835 + 10 * k := ⟨(d - 38835) / 10, by omega, by omega⟩
          exact run_sound _ 38835 k c8_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 39475 + 10 * k := ⟨(d - 39475) / 10, by omega, by omega⟩
          exact run_sound _ 39475 k c8_110 hk
    · rcases Nat.lt_or_ge d 40755 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40115 + 10 * k := ⟨(d - 40115) / 10, by omega, by omega⟩
        exact run_sound _ 40115 k c8_111 hk
      · rcases Nat.lt_or_ge d 41395 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40755 + 10 * k := ⟨(d - 40755) / 10, by omega, by omega⟩
          exact run_sound _ 40755 k c8_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 41395 + 10 * k := ⟨(d - 41395) / 10, by omega, by omega⟩
          exact run_sound _ 41395 k c8_113 hk
  · rcases Nat.lt_or_ge d 43955 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 42675 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 42035 + 10 * k := ⟨(d - 42035) / 10, by omega, by omega⟩
        exact run_sound _ 42035 k c8_114 hk
      · rcases Nat.lt_or_ge d 43315 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 42675 + 10 * k := ⟨(d - 42675) / 10, by omega, by omega⟩
          exact run_sound _ 42675 k c8_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43315 + 10 * k := ⟨(d - 43315) / 10, by omega, by omega⟩
          exact run_sound _ 43315 k c8_116 hk
    · rcases Nat.lt_or_ge d 44595 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43955 + 10 * k := ⟨(d - 43955) / 10, by omega, by omega⟩
        exact run_sound _ 43955 k c8_117 hk
      · rcases Nat.lt_or_ge d 45235 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 44595 + 10 * k := ⟨(d - 44595) / 10, by omega, by omega⟩
          exact run_sound _ 44595 k c8_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45235 + 10 * k := ⟨(d - 45235) / 10, by omega, by omega⟩
          exact run_sound _ 45235 k c8_119 hk

private theorem q8_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 45875 ≤ d) (hd : d < 53555) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 49715 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 47795 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 46515 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45875 + 10 * k := ⟨(d - 45875) / 10, by omega, by omega⟩
        exact run_sound _ 45875 k c8_120 hk
      · rcases Nat.lt_or_ge d 47155 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 46515 + 10 * k := ⟨(d - 46515) / 10, by omega, by omega⟩
          exact run_sound _ 46515 k c8_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47155 + 10 * k := ⟨(d - 47155) / 10, by omega, by omega⟩
          exact run_sound _ 47155 k c8_122 hk
    · rcases Nat.lt_or_ge d 48435 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47795 + 10 * k := ⟨(d - 47795) / 10, by omega, by omega⟩
        exact run_sound _ 47795 k c8_123 hk
      · rcases Nat.lt_or_ge d 49075 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 48435 + 10 * k := ⟨(d - 48435) / 10, by omega, by omega⟩
          exact run_sound _ 48435 k c8_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 49075 + 10 * k := ⟨(d - 49075) / 10, by omega, by omega⟩
          exact run_sound _ 49075 k c8_125 hk
  · rcases Nat.lt_or_ge d 51635 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 50355 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 49715 + 10 * k := ⟨(d - 49715) / 10, by omega, by omega⟩
        exact run_sound _ 49715 k c8_126 hk
      · rcases Nat.lt_or_ge d 50995 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50355 + 10 * k := ⟨(d - 50355) / 10, by omega, by omega⟩
          exact run_sound _ 50355 k c8_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50995 + 10 * k := ⟨(d - 50995) / 10, by omega, by omega⟩
          exact run_sound _ 50995 k c8_128 hk
    · rcases Nat.lt_or_ge d 52275 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 51635 + 10 * k := ⟨(d - 51635) / 10, by omega, by omega⟩
        exact run_sound _ 51635 k c8_129 hk
      · rcases Nat.lt_or_ge d 52915 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52275 + 10 * k := ⟨(d - 52275) / 10, by omega, by omega⟩
          exact run_sound _ 52275 k c8_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52915 + 10 * k := ⟨(d - 52915) / 10, by omega, by omega⟩
          exact run_sound _ 52915 k c8_131 hk

private theorem q8_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 53555 ≤ d) (hd : d < 57125) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 55475 with hx132_138 | hx132_138
  · rcases Nat.lt_or_ge d 54195 with hx132_135 | hx132_135
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 53555 + 10 * k := ⟨(d - 53555) / 10, by omega, by omega⟩
      exact run_sound _ 53555 k c8_132 hk
    · rcases Nat.lt_or_ge d 54835 with hx133_135 | hx133_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54195 + 10 * k := ⟨(d - 54195) / 10, by omega, by omega⟩
        exact run_sound _ 54195 k c8_133 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54835 + 10 * k := ⟨(d - 54835) / 10, by omega, by omega⟩
        exact run_sound _ 54835 k c8_134 hk
  · rcases Nat.lt_or_ge d 56115 with hx135_138 | hx135_138
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 55475 + 10 * k := ⟨(d - 55475) / 10, by omega, by omega⟩
      exact run_sound _ 55475 k c8_135 hk
    · rcases Nat.lt_or_ge d 56755 with hx136_138 | hx136_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 56115 + 10 * k := ⟨(d - 56115) / 10, by omega, by omega⟩
        exact run_sound _ 56115 k c8_136 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 37 ∧ d = 56755 + 10 * k := ⟨(d - 56755) / 10, by omega, by omega⟩
        exact run_sound _ 56755 k c8_137 hk

theorem r8 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((8 - 1) * d - 1) ^ 2) (h1 : 10 ^ 36 ≤ pr 8 a d) (h2 : pr 8 a d < 10 ^ 37) :
    ¬ IsPalindrome (pr 8 a d) := by
  have hd : d < 57125 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
    rcases Nat.lt_or_ge d 16095 with hx0_12 | hx0_12
    · rcases Nat.lt_or_ge d 6775 with hx0_6 | hx0_6
      · rcases Nat.lt_or_ge d 2145 with hx0_3 | hx0_3
        · exact q8_0 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 4425 with hx1_3 | hx1_3
          · exact q8_1 hd10 (by omega) (by omega)
          · exact q8_2 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 9295 with hx3_6 | hx3_6
        · exact q8_3 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 12165 with hx4_6 | hx4_6
          · exact q8_4 hd10 (by omega) (by omega)
          · exact q8_5 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 38195 with hx6_12 | hx6_12
      · rcases Nat.lt_or_ge d 22835 with hx6_9 | hx6_9
        · exact q8_6 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 30515 with hx7_9 | hx7_9
          · exact q8_7 hd10 (by omega) (by omega)
          · exact q8_8 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 45875 with hx9_12 | hx9_12
        · exact q8_9 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 53555 with hx10_12 | hx10_12
          · exact q8_10 hd10 (by omega) (by omega)
          · exact q8_11 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e8 cov8 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a d ha hd10 ha5 hw P h1 h2 hpal
  change 10 ^ 36 ≤ ∏ i ∈ range 8, (a + i * d) at h1
  change ∏ i ∈ range 8, (a + i * d) < 10 ^ 37 at h2
  change IsPalindrome (∏ i ∈ range 8, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r8 ha hd10 ha5 hw h1 h2 hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.result
