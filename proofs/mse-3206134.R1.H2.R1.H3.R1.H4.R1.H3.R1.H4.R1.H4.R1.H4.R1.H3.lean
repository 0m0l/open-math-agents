import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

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

def cl8 : List (ℕ × ℕ) := [(35, 6), (34, 6), (33, 6)]

theorem cov8 : Cov 8 32 3 cl8 := by
  unfold Cov cl8
  decide +kernel

private def c8_0 : run g8 8 4096 256 cl8 5 [
(5,0x1210012100121),(15,0xa9000a9000a90)] = true := by
  decide +kernel

private def c8_1 : run g8 8 65536 4096 cl8 25 [
(25,0x1d910001d910001d91),(35,0xf330640003a240003a24),(45,0xf33041145408d1b15649),(55,0xf3301e145406a1b15626),
(65,0xf42ffb14540471b15603),(75,0xf32fd914440251b055e1),(85,0xf32fb614440021b155be),(95,0xf42f931453fdf1b1559b),
(105,0xf32f711443fbd1b15578),(115,0xf32f4e1443f9a1b15555),(125,0xf32f2c1453f771b15533),(135,0xf32f091443f551b15510),
(145,0xf32ee71453f321b154ed),(155,0xf42ec41443f101b054cb),(165,0xf32ea21453eed1b154a8)] = true := by
  decide +kernel

private def c8_2 : run g8 8 65536 4096 cl8 175 [
(175,0xf32e801443ecb1b15485),(185,0xf32e5e1453ea81b15463),(195,0xf42e3b1443e861b15440),(205,0xf32e191453e631b1541e),
(215,0xf32df71453e411b153fb),(225,0xf32dd51443e1f1b153d9),(235,0xf32db31453dfc1b153b6),(245,0xf32d911453dda1b15394),
(255,0xf32d6f1443db81b05372),(265,0xf32d4d1443d961b1534f),(275,0xf32d2b1443d741b0532d),(285,0xf32d091443d521b1530a),
(295,0xf32ce81453d2f1b152e8),(305,0xf32cc61453d0d1b052c6)] = true := by
  decide +kernel

private def c8_3 : run g8 8 65536 4096 cl8 315 [
(315,0xf32ca41453ceb1b052a4),(325,0xf22c831453cc91b15281),(335,0xf32c611453ca71b1525f),(345,0xf32c3f1443c861b0523d),
(355,0xf32c1e1443c641b0521b),(365,0xf32bfc1443c421b051f9),(375,0xf32bdb1443c201b151d6),(385,0xf32bb91443bfe1b151b4),
(395,0xf32b981443bdc1b15192),(405,0xf32b771443bbb1b15170),(415,0xf32b551443b991b1514e),(425,0xf32b341443b771b1512c),
(435,0xf32b131443b561b1510a),(445,0xf32af21443b341b150e8)] = true := by
  decide +kernel

private def c8_4 : run g8 8 65536 4096 cl8 455 [
(455,0xf22ad11443b121b150c6),(465,0xf22ab01443af11b150a4),(475,0xf22a8f1443acf1b05083),(485,0xf22a6e1443aae1b05061),
(495,0xf22a4d1443a8c1b0503f),(505,0xf22a2c1443a6b1b0501d),(515,0xf22a0b1433a4a1b04ffb),(525,0xf329ea1443a281b14fd9),
(535,0xf329c91443a071b04fb8),(545,0xf229a914339e61b04f96),(555,0xf2298814439c41b04f74),(565,0xf3296714439a31b04f53),
(575,0xf2294714339821b04f31),(585,0xf2292614339611b04f0f)] = true := by
  decide +kernel

private def c8_5 : run g8 8 65536 4096 cl8 595 [
(595,0xf2290614339401b04eee),(605,0xf228e5144391e1b04ecc),(615,0xf228c514438fd1af4eab),(625,0xf228a414438dc1b04e89),
(635,0xf2288414438bb1b04e67),(645,0xf22864144389a1b04e46),(655,0xf1284414438791af4e25),(665,0xf2282314438581b04e03),
(675,0xf2280314338381af4de2),(685,0xf227e314338171b04dc0),(695,0xf127c314337f61b04d9f),(705,0xf127a314337d51af4d7e),
(715,0xf1278314337b41b04d5c),(725,0xf1276314337941b04d3b)] = true := by
  decide +kernel

private def c8_6 : run g8 8 65536 4096 cl8 735 [
(735,0xf1274314337731af4d1a),(745,0xf1272314337521b04cf8),(755,0xf1270314237321b04cd7),(765,0xf126e314337111af4cb6),
(775,0xf126c414336f01af4c95),(785,0xf126a414336d01af4c74),(795,0xf1268414336af1af4c53),(805,0xf02665143368f1b04c31),
(815,0xf12645143366e1b04c10),(825,0xf02626143364e1b04bef),(835,0xf12606142362e1af4bce),(845,0xf025e7143360d1af4bad),
(855,0xf125c714235ed1af4b8c),(865,0xf025a814235cd1af4b6b)] = true := by
  decide +kernel

private def c8_7 : run g8 8 65536 4096 cl8 875 [
(875,0xf0258914335ac1af4b4a),(885,0xf02569142358c1af4b29),(895,0xf0254a142356c1b04b08),(905,0xf0252b142354c1af4ae8),
(915,0xf0250c142352c1af4ac7),(925,0xef24ed142350c1af4aa6),(935,0xf024cd14234ec1af4a85),(945,0xf024ae14234cc1af4a64),
(955,0xf0248f14134ac1ae4a44),(965,0xef2471141348c1af4a23),(975,0xef2452141346c1af4a02),(985,0xef2433141344c1ae49e2),
(995,0xef2414142342c1ae49c1),(1005,0xf023f5142340c1af49a0)] = true := by
  decide +kernel

private def c8_8 : run g8 8 65536 4096 cl8 1015 [
(1015,0xf023d614233ec1ae4980),(1025,0xef23b814133cd1ae495f),(1035,0xef239914133ad1af493e),(1045,0xef237b141338d1ae491e),
(1055,0xef235c142336d1af48fd),(1065,0xee233e141334e1ae48dd),(1075,0xef231f141332e1af48bc),(1085,0xee2301141330f1ae489c),
(1095,0xef22e214132ef1ae487c),(1105,0xee22c414032d01ae485b),(1115,0xee22a614132b01ae483b),(1125,0xef228714032911ae481a),
(1135,0xee226914132711ae47fa),(1145,0xee224b14032521ae47da)] = true := by
  decide +kernel

private def c8_9 : run g8 8 65536 4096 cl8 1155 [
(1155,0xee222d14132321ad47ba),(1165,0xee220f14132131ae4799),(1175,0xee21f114031f41ae4779),(1185,0xed21d314031d51ae4759),
(1195,0xed21b514131b51ad4739),(1205,0xed219714031961ad4719),(1215,0xed217914031771ae46f8),(1225,0xee215b14031581ae46d8),
(1235,0xed213e14031391ae46b8),(1245,0xed2120140311a1ad4698),(1255,0xed210213f30fb1ad4678),(1265,0xec20e513f30dc1ad4658),
(1275,0xed20c713f30bd1ad4638),(1285,0xed20a913f309e1ad4618)] = true := by
  decide +kernel

private def c8_10 : run g8 8 65536 4096 cl8 1295 [
(1295,0xec208c13f307f1ad45f8),(1305,0xed206e13f30601ad45d8),(1315,0xec205113f30411ad45b8),(1325,0xec203413f30221ac4599),
(1335,0xec201614030031ac4579),(1345,0xec1ff913f2fe51ad4559),(1355,0xec1fdc13f2fc61ad4539),(1365,0xeb1fbf13f2fa71ad4519),
(1375,0xec1fa113f2f891ac44fa),(1385,0xec1f8413f2f6a1ac44da),(1395,0xec1f6713f2f4b1ad44ba),(1405,0xeb1f4a13f2f2d1ad449a),
(1415,0xeb1f2d13f2f0e1ac447b),(1425,0xeb1f1013e2ef01ac445b)] = true := by
  decide +kernel

private def c8_11 : run g8 8 65536 4096 cl8 1435 [
(1435,0xeb1ef313f2ed11ac443c),(1445,0xea1ed713e2eb31ac441c),(1455,0xea1eba13e2e951ac43fc),(1465,0xeb1e9d13e2e761ac43dd),
(1475,0xeb1e8013e2e581ac43bd),(1485,0xea1e6413e2e3a1ac439e),(1495,0xea1e4713e2e1b1ac437e),(1505,0xeb1e2a13e2dfd1ac435f),
(1515,0xea1e0e13e2ddf1ab4340),(1525,0xea1df113d2dc11ac4320),(1535,0xea1dd513d2da31ab4301),(1545,0xe91db913d2d851ac42e1),
(1555,0xea1d9c13d2d671ab42c2),(1565,0xe91d8013d2d491ab42a3)] = true := by
  decide +kernel

private def c8_12 : run g8 8 65536 4096 cl8 1575 [
(1575,0xe91d6413d2d2b1ab4284),(1585,0xe91d4713c2d0d1ab4264),(1595,0xe91d2b13c2cef1ab4245),(1605,0xe91d0f13c2cd11ab4226),
(1615,0xe91cf313c2cb31ab4207),(1625,0xe81cd713d2c951aa41e8),(1635,0xe81cbb13d2c771ab41c8),(1645,0xe81c9f13d2c591ab41a9),
(1655,0xe81c8313c2c3c1ab418a),(1665,0xe81c6713c2c1e1ab416b),(1675,0xe71c4c13c2c001ab414c),(1685,0xe71c3013c2be31ab412d),
(1695,0xe71c1413c2bc51ab410e),(1705,0xe81bf813b2ba81aa40ef)] = true := by
  decide +kernel

private def c8_13 : run g8 8 65536 4096 cl8 1715 [
(1715,0xe71bdd13c2b8a1aa40d0),(1725,0xe71bc113b2b6d1aa40b1),(1735,0xe61ba613b2b4f1aa4093),(1745,0xe71b8a13b2b321aa4074),
(1755,0xe61b6f13b2b141aa4055),(1765,0xe71b5313b2af71aa4036),(1775,0xe61b3813b2ad91aa4017),(1785,0xe61b1d13b2abc1a93ff9),
(1795,0xe61b0113b2a9f1a93fda),(1805,0xe61ae613a2a821a93fbb),(1815,0xe61acb13b2a641aa3f9c),(1825,0xe51ab013b2a471a93f7e),
(1835,0xe51a9513a2a2a1a93f5f),(1845,0xe51a7a13a2a0d1aa3f40)] = true := by
  decide +kernel

private def c8_14 : run g8 8 65536 4096 cl8 1855 [
(1855,0xe51a5f13a29f01a93f22),(1865,0xe51a4413a29d31a93f03),(1875,0xe51a2913a29b61a93ee5),(1885,0xe41a0e13a29991a93ec6),
(1895,0xe519f3139297c1a83ea8),(1905,0xe519d8139295f1a93e89),(1915,0xe419be13929421a83e6b),(1925,0xe419a313929251a93e4c),
(1935,0xe4198813929091a83e2e),(1945,0xe3196e13928ec1a83e10),(1955,0xe4195313928cf1a83df1),(1965,0xe3193913928b21a83dd3),
(1975,0xe3191e13828961a83db5),(1985,0xe3190413828791a83d96)] = true := by
  decide +kernel

private def c8_15 : run g8 8 65536 4096 cl8 1995 [
(1995,0xe218ea139285c1a83d78),(2005,0xe318cf13828401a83d5a),(2015,0xe218b513828231a73d3c),(2025,0xe2189b13828071a73d1e),
(2035,0xe2188113827ea1a83cff),(2045,0xe1186713727ce1a73ce1),(2055,0xe1184d13827b11a73cc3),(2065,0xe1183313727951a73ca5),
(2075,0xe1181913727791a73c87),(2085,0xe117ff137275c1a73c69),(2095,0xe117e513727401a73c4b),(2105,0xe117cb13727241a73c2d),
(2115,0xe117b113627081a73c0f),(2125,0xe0179813726eb1a73bf1)] = true := by
  decide +kernel

private def c8_16 : run g8 8 65536 4096 cl8 2135 [
(2135,0xe0177e13726cf1a73bd3),(2145,0xe0176413726b31a73bb5),(2155,0xdf174b13626971a73b97),(2165,0xe01731136267b1a63b7a),
(2175,0xdf1718136265f1a63b5c),(2185,0xdf16fe13626431a63b3e),(2195,0xdf16e513626271a63b20),(2205,0xde16cc136260b1a53b03),
(2215,0xdf16b213625ef1a53ae5),(2225,0xde169913525d41a63ac7),(2235,0xde168013525b81a63aa9),(2245,0xdd1667135259c1a53a8c),
(2255,0xdd164e13525801a53a6e),(2265,0xdd163513425651a53a51)] = true := by
  decide +kernel

private def c8_17 : run g8 8 65536 4096 cl8 2275 [
(2275,0xdd161c13425491a53a33),(2285,0xdd1603135252d1a53a15),(2295,0xdc15ea13425121a539f8),(2305,0xdc15d113424f61a539da),
(2315,0xdc15b813324db1a539bd),(2325,0xdc159f13424bf1a439a0),(2335,0xdb158713324a41a43982),(2345,0xdc156e13424881a43965),
(2355,0xdc1555133246d1a43947),(2365,0xdb153d13424511a4392a),(2375,0xdb152413324361a4390d),(2385,0xda150c133241b1a438ef),
(2395,0xdb14f313224001a438d2),(2405,0xda14db13323e41a338b5)] = true := by
  decide +kernel

private def c8_18 : run g8 8 65536 4096 cl8 2415 [
(2415,0xda14c313223c91a33898),(2425,0xda14aa13223ae1a3387b),(2435,0xda149213223931a4385d),(2445,0xd9147a13223781a33840),
(2455,0xd91462131235d1a33823),(2465,0xd9144a13123421a33806),(2475,0xd8143213123271a337e9),(2485,0xd8141a131230c1a237cc),
(2495,0xd8140213122f11a237af),(2505,0xd813ea13122d61a23792),(2515,0xd813d213122bb1a23775),(2525,0xd813ba13122a01a23758),
(2535,0xd713a313022861a2373b),(2545,0xd7138b130226b1a2371e),(2555,0xd7137313022501a23701)] = true := by
  decide +kernel

private def c8_19 : run g8 8 65536 4096 cl8 2565 [
(2565,0xd6135c12f22361a236e4),(2575,0xd71344130221b1a136c8),(2585,0xd6132d13022001a136ab),(2595,0xd6131512f21e61a1368e),
(2605,0xd612fe12f21cb1a13671),(2615,0xd512e712f21b11a13655),(2625,0xd512d012f21961a13638),(2635,0xd512b812e217c1a1361b),
(2645,0xd512a112e21621a035ff),(2655,0xd4128a12e21471a035e2),(2665,0xd4127312e212d1a135c5),(2675,0xd4125c12d21131a035a9),
(2685,0xd4124512e20f81a0358c),(2695,0xd3122e12e20de1a03570),(2705,0xd3121712d20c41a03553)] = true := by
  decide +kernel

private def c8_20 : run g8 8 65536 4096 cl8 2715 [
(2715,0xd2120112d20aa19f3537),(2725,0xd211ea12d20901a0351a),(2735,0xd211d312c207619f34fe),(2745,0xd211bc12c205c19f34e2),
(2755,0xd111a612c204219f34c5),(2765,0xd2118f12c202819f34a9),(2775,0xd1117912c200e19f348c),(2785,0xd1116212c1ff419f3470),
(2795,0xd1114c12c1fda19f3454),(2805,0xd0113612c1fc019e3438),(2815,0xd0111f12c1fa619f341b),(2825,0xd0110912b1f8d19f33ff),
(2835,0xcf10f312b1f7319e33e3),(2845,0xcf10dd12b1f5919e33c7),(2855,0xcf10c712a1f4019e33ab)] = true := by
  decide +kernel

private def c8_21 : run g8 8 65536 4096 cl8 2865 [
(2865,0xce10b112a1f2619d338f),(2875,0xce109b12b1f0c19d3373),(2885,0xce108512a1ef319d3357),(2895,0xce106f12a1ed919d333b),
(2905,0xce10591291ec019d331f),(2915,0xcd104412a1ea619d3303),(2925,0xcd102e1291e8d19d32e7),(2935,0xcd10181291e7419d32cb),
(2945,0xcc10031291e5a19d32af),(2955,0xcc0fed1291e4119d3293),(2965,0xcb0fd81281e2819d3277),(2975,0xcc0fc21281e0f19d325b),
(2985,0xcb0fad1271df619c3240),(2995,0xca0f981281ddc19c3224),(3005,0xcb0f821281dc319c3208)] = true := by
  decide +kernel

private def c8_22 : run g8 8 65536 4096 cl8 3015 [
(3015,0xca0f6d1271daa19c31ec),(3025,0xca0f581271d9119b31d1),(3035,0xc90f431271d7819b31b5),(3045,0xc90f2e1271d5f19c3199),
(3055,0xc90f191271d4619b317e),(3065,0xc80f041271d2d19b3162),(3075,0xc80eef1261d1519a3147),(3085,0xc80eda1261cfc19b312b),
(3095,0xc70ec61261ce319a3110),(3105,0xc70eb11261cca19a30f4),(3115,0xc70e9c1251cb219a30d9),(3125,0xc60e881251c9919a30bd),
(3135,0xc60e731251c8019a30a2),(3145,0xc50e5f1241c681993087),(3155,0xc60e4a1241c4f19a306b)] = true := by
  decide +kernel

private def c8_23 : run g8 8 65536 4096 cl8 3165 [
(3165,0xc50e361241c371993050),(3175,0xc40e221241c1e1993035),(3185,0xc50e0d1231c061993019),(3195,0xc40df91241bed1992ffe),
(3205,0xc40de51231bd51992fe3),(3215,0xc30dd11231bbd1982fc8),(3225,0xc30dbd1231ba41982fad),(3235,0xc30da91231b8c1992f91),
(3245,0xc20d951221b741982f76),(3255,0xc20d811221b5c1982f5b),(3265,0xc20d6d1211b441982f40),(3275,0xc10d5a1221b2b1982f25),
(3285,0xc10d461221b131972f0a),(3295,0xc10d321211afb1972eef),(3305,0xc00d1f1211ae31972ed4)] = true := by
  decide +kernel

private def c8_24 : run g8 8 65536 4096 cl8 3315 [
(3315,0xc00d0b1211acb1972eb9),(3325,0xbf0cf81211ab31972e9e),(3335,0xbf0ce41201a9c1972e83),(3345,0xbf0cd11201a841972e68),
(3355,0xbe0cbe1201a6c1962e4e),(3365,0xbe0caa1201a541962e33),(3375,0xbe0c971201a3c1962e18),(3385,0xbd0c8411f1a251962dfd),
(3395,0xbd0c7111f1a0d1952de3),(3405,0xbd0c5e11f19f51952dc8),(3415,0xbc0c4b11e19de1952dad),(3425,0xbc0c3811e19c61952d93),
(3435,0xbb0c2611e19af1952d78),(3445,0xbb0c1311e19971952d5d),(3455,0xbb0c0011d19801942d43)] = true := by
  decide +kernel

private def c8_25 : run g8 8 65536 4096 cl8 3465 [
(3465,0xbb0bed11c19691952d28),(3475,0xba0bdb11d19511942d0e),(3485,0xba0bc811c193a1942cf3),(3495,0xb90bb611c19231942cd9),
(3505,0xb80ba411c190b1942cbe),(3515,0xb80b9111c18f41932ca4),(3525,0xb80b7f11b18dd1932c8a),(3535,0xb70b6d11b18c61932c6f),
(3545,0xb70b5b11b18af1932c55),(3555,0xb70b4811a18981922c3b),(3565,0xb70b3611a18811932c20),(3575,0xb60b2411a186a1922c06),
(3585,0xb50b1311a18531922bec),(3595,0xb50b0111a183c1922bd2),(3605,0xb40aef11918251922bb7),(3615,0xb40add119180e1922b9d)] = true := by
  decide +kernel

private def c8_26 : run g8 8 65536 4096 cl8 3625 [
(3625,0xb30acc11817f81922b83),(3635,0xb30aba11817e11912b69),(3645,0xb30aa811817ca1912b4f),(3655,0xb20a9711817b31912b35),
(3665,0xb20a85118179d1912b1b),(3675,0xb20a7411817861902b01),(3685,0xb10a6311717701902ae7),(3695,0xb00a5211717591902acd),
(3705,0xb10a4011617431902ab3),(3715,0xb00a2f117172c1902a99),(3725,0xb00a1e11617161902a7f),(3735,0xaf0a0d11517001902a65),
(3745,0xaf09fc11616e918f2a4c),(3755,0xae09eb11516d318f2a32),(3765,0xad09db11516bd18f2a18),(3775,0xad09ca11416a718f29fe)] = true := by
  decide +kernel

private def c8_27 : run g8 8 65536 4096 cl8 3785 [
(3785,0xad09b9114169118e29e5),(3795,0xac09a9114167a18e29cb),(3805,0xac0998114166418f29b1),(3815,0xab0988114164e18e2998),
(3825,0xab0977114163818e297e),(3835,0xaa0967113162218d2965),(3845,0xa90957113160c18d294b),(3855,0xaa094611215f718d2932),
(3865,0xa9093611215e118d2918),(3875,0xa9092611215cb18c28ff),(3885,0xa8091611215b518d28e5),(3895,0xa8090611115a018c28cc),
(3905,0xa708f6111158a18d28b2),(3915,0xa708e6111157418c2899),(3925,0xa708d6110155f18c2880),(3935,0xa508c7110154918b2867)] = true := by
  decide +kernel

private def c8_28 : run g8 8 65536 4096 cl8 3945 [
(3945,0xa508b710f153418c284d),(3955,0xa408a8110151e18b2834),(3965,0xa4089810f150918b281b),(3975,0xa3088910f14f318a2802),
(3985,0xa3087910f14de18b27e8),(3995,0xa3086a10e14c918b27cf),(4005,0xa2085b10d14b418a27b6),(4015,0xa2084b10e149e18a279d),
(4025,0xa1083c10d148918a2784),(4035,0xa1082d10d147418a276b),(4045,0xa0081e10c145f1892752),(4055,0xa0080f10c144a1892739),
(4065,0xa0080010c14351892720),(4075,0x9e07f210b14201892707),(4085,0x9e07e310b140b18926ee),(4095,0x9e07d410b13f618826d6),
(4105,0x9d07c610b13e118826bd)] = true := by
  decide +kernel

private def c8_29 : run g8 8 65536 4096 cl8 4115 [
(4115,0x9d07b710b13cc18826a4),(4125,0x9c07a910a13b8188268b),(4135,0x9c079a10a13a31882672),(4145,0x9b078c10a138e187265a),
(4155,0x9b077d109137a1872641),(4165,0x9a076f10913651872628),(4175,0x9a076110813511862610),(4185,0x990753108133c18625f7),
(4195,0x990745107132818725de),(4205,0x980737107131318625c6),(4215,0x98072910712ff18625ad),(4225,0x97071b10712ea1852595),
(4235,0x96070e10612d6186257c),(4245,0x96070010612c21852564),(4255,0x9606f210512ae184254c),(4265,0x9506e510612991852533),
(4275,0x9506d71051285184251b)] = true := by
  decide +kernel

private def c8_30 : run g8 8 65536 4096 cl8 4285 [
(4285,0x9406ca10512711852502),(4295,0x9306bd104125d18424ea),(4305,0x9306af104124918324d2),(4315,0x9206a2104123518324ba),
(4325,0x910695103122118424a1),(4335,0x910688103120d1832489),(4345,0x90067b10211fa1832471),(4355,0x90066e10211e61822459),
(4365,0x8f066110211d21822441),(4375,0x8f065410211be1822429),(4385,0x8e064810111ab1812411),(4395,0x8d063b101119718123f9),
(4405,0x8d062e100118418123e1),(4415,0x8c0622100117018123c9),(4425,0x8c0615100115c18123b1),(4435,0x8b06090ff11491802399),
(4445,0x8b05fc0ff11361802381)] = true := by
  decide +kernel

private def c8_31 : run g8 8 65536 4096 cl8 4455 [
(4455,0x8a05f00ff11221802369),(4465,0x8a05e40fe110f1802351),(4475,0x8905d80fd10fc17f233a),(4485,0x8805cc0fe10e817f2322),
(4495,0x8805c00fd10d517f230a),(4505,0x8705b40fd10c217f22f2),(4515,0x8705a80fc10af17e22db),(4525,0x86059c0fc109c17e22c3),
(4535,0x8505910fc108917e22ab),(4545,0x8505850fb107617e2294),(4555,0x8505790fb106317e227c),(4565,0x83056e0fb105017d2265),
(4575,0x8305620fa103d17d224d),(4585,0x8205570f9102b17c2236),(4595,0x82054c0f9101817d221e),(4605,0x8205400f9100517c2207),
(4615,0x8105350f80ff317c21ef),(4625,0x80052a0f80fe017c21d8)] = true := by
  decide +kernel

private def c8_32 : run g8 8 65536 4096 cl8 4635 [
(4635,0x80051f0f80fcd17b21c1),(4645,0x7f05140f70fbb17c21a9),(4655,0x7e05090f70fa817b2192),(4665,0x7e04fe0f60f9617b217b),
(4675,0x7e04f30f60f8417a2164),(4685,0x7c04e90f60f7117b214c),(4695,0x7c04de0f50f5f17a2135),(4705,0x7c04d30f50f4d17a211e),
(4715,0x7b04c90f40f3b1792107),(4725,0x7b04be0f40f2817920f0),(4735,0x7a04b40f40f1617920d9),(4745,0x7904aa0f30f0417920c2),
(4755,0x79049f0f30ef217820ab),(4765,0x7804950f30ee01782094),(4775,0x77048b0f20ece178207d),(4785,0x7704810f20ebc1782066),
(4795,0x7604770f10eab178204f),(4805,0x76046d0f10e991772038)] = true := by
  decide +kernel

private def c8_33 : run g8 8 65536 4096 cl8 4815 [
(4815,0x7504630f00e871772021),(4825,0x74045a0f00e75176200b),(4835,0x7304500ef0e641761ff4),(4845,0x7304460ef0e521761fdd),
(4855,0x72043d0ef0e401761fc6),(4865,0x7204330ee0e2f1751fb0),(4875,0x71042a0ee0e1d1751f99),(4885,0x7104200ed0e0c1751f82),
(4895,0x7004170ed0dfb1751f6c),(4905,0x6f040e0ed0de91751f55),(4915,0x6f04040ec0dd81741f3f),(4925,0x6e03fb0ec0dc71741f28),
(4935,0x6e03f20eb0db61731f12),(4945,0x6d03e90eb0da41741efb),(4955,0x6c03e00eb0d931731ee5),(4965,0x6c03d70ea0d821721ecf),
(4975,0x6b03ce0ea0d711731eb8),(4985,0x6a03c60e90d601721ea2),(4995,0x6a03bd0e90d4f1721e8c)] = true := by
  decide +kernel

private def c8_34 : run g8 8 65536 4096 cl8 5005 [
(5005,0x6a03b40e80d3f1721e75),(5015,0x6803ac0e70d2e1721e5f),(5025,0x6803a30e70d1d1711e49),(5035,0x67039b0e70d0c1711e33),
(5045,0x6703920e60cfc1701e1d),(5055,0x66038a0e60ceb1711e06),(5065,0x6503820e60cda1701df0),(5075,0x65037a0e50cca1701dda),
(5085,0x6503710e50cb91701dc4),(5095,0x6403690e40ca916f1dae),(5105,0x6403610e30c9916f1d98),(5115,0x6303590e30c8816f1d82),
(5125,0x6103520e30c7816f1d6c),(5135,0x61034a0e20c6816e1d57),(5145,0x6103420e20c5716d1d41),(5155,0x60033a0e20c4716d1d2b),
(5165,0x5f03330e10c3716d1d15),(5175,0x5f032b0e00c2716d1cff),(5185,0x5f03230e00c1716c1cea)] = true := by
  decide +kernel

private def c8_35 : run g8 8 65536 4096 cl8 5195 [
(5195,0x5e031c0e00c0716c1cd4),(5205,0x5d03150df0bf716c1cbe),(5215,0x5d030d0df0be716b1ca9),(5225,0x5c03060de0bd816b1c93),
(5235,0x5b02ff0dd0bc816c1c7d),(5245,0x5b02f70dd0bb816b1c68),(5255,0x5a02f00dd0ba816b1c52),(5265,0x5a02e90dc0b9916a1c3d),
(5275,0x5902e20dc0b891691c28),(5285,0x5902db0db0b7a16a1c12),(5295,0x5802d40db0b6a1691bfd),(5305,0x5702ce0da0b5b1691be7),
(5315,0x5602c70da0b4b1691bd2),(5325,0x5602c00d90b3c1681bbd),(5335,0x5602b90d80b2d1681ba7),(5345,0x5502b30d80b1e1681b92),
(5355,0x5502ac0d80b0e1671b7d),(5365,0x5302a60d70aff1671b68),(5375,0x53029f0d70af01661b53),(5385,0x5202990d60ae11661b3e)] = true := by
  decide +kernel

private def c8_36 : run g8 8 65536 4096 cl8 5395 [
(5395,0x5302920d60ad21671b28),(5405,0x52028c0d50ac31661b13),(5415,0x5102860d50ab41661afe),(5425,0x5002800d50aa51661ae9),
(5435,0x4f027a0d30a971651ad4),(5445,0x4f02740d30a881641ac0),(5455,0x4f026d0d30a791641aab),(5465,0x4e02680d20a6b1641a96),
(5475,0x4d02620d10a5c1631a81),(5485,0x4d025c0d10a4d1631a6c),(5495,0x4c02560d00a3f1631a57),(5505,0x4c02500d00a301621a43),
(5515,0x4c024a0d00a221621a2e),(5525,0x4b02450cf0a141621a19),(5535,0x4a023f0cf0a051611a05),(5545,0x49023a0ce09f716119f0),
(5555,0x4902340cd09e916119db),(5565,0x48022f0cd09db16019c7),(5575,0x4802290cc09cd16119b2),(5585,0x4702240cb09bf160199e),
(5595,0x48021e0cb09b11601989)] = true := by
  decide +kernel

private def c8_37 : run g8 8 65536 4096 cl8 5605 [
(5605,0x4702190ca09a315f1975),(5615,0x4602140ca099515e1961),(5625,0x45020f0ca098715f194c),(5635,0x45020a0c9097915e1938),
(5645,0x4402050c9096b15d1924),(5655,0x4302000c8095e15e190f),(5665,0x4301fb0c8095015d18fb),(5675,0x4301f60c7094215d18e7),
(5685,0x4201f10c6093515c18d3),(5695,0x4201ec0c6092715d18be),(5705,0x4101e70c5091a15c18aa),(5715,0x4101e20c4090d15c1896),
(5725,0x4001de0c408ff15b1882),(5735,0x4001d90c408f215b186e),(5745,0x4001d40c308e515b185a),(5755,0x3f01d00c308d715a1846),
(5765,0x3f01cb0c208ca15a1832),(5775,0x3e01c70c208bd15a181e),(5785,0x3e01c20c108b0159180b),(5795,0x3d01be0c108a315817f7),
(5805,0x3d01b90c0089615817e3),(5815,0x3c01b50c0088915817cf)] = true := by
  decide +kernel

private def c8_38 : run g8 8 65536 4096 cl8 5825 [
(5825,0x3b01b10be087d15717bc),(5835,0x3b01ac0be087015717a8),(5845,0x3b01a80be08631571794),(5855,0x3a01a40bd08561561781),
(5865,0x3a01a00bc084a156176d),(5875,0x39019c0bc083d1561759),(5885,0x3801980bb08311551746),(5895,0x3801940bb08241551732),
(5905,0x3801900ba0818155171f),(5915,0x37018c0ba080b155170b),(5925,0x3701880b907ff15416f8),(5935,0x3701840b807f315316e5),
(5945,0x3601800b807e615416d1),(5955,0x36017c0b707da15316be),(5965,0x3501790b707ce15216ab),(5975,0x3501750b607c21521698),
(5985,0x3501710b607b61521684),(5995,0x33016e0b507aa1521671),(6005,0x33016a0b4079e151165e),(6015,0x3301660b40792151164b),
(6025,0x3301630b407861501638),(6035,0x33015f0b3077a1501625),(6045,0x32015c0b2076f14f1612)] = true := by
  decide +kernel

private def c8_39 : run g8 8 65536 4096 cl8 6055 [
(6055,0x3201580b2076314f15ff),(6065,0x3101550b1075714f15ec),(6075,0x3001520b0074c14e15d9),(6085,0x31014e0b0074014e15c6),
(6095,0x30014b0af073514e15b3),(6105,0x2f01480af072914e15a0),(6115,0x2f01450ae071e14c158e),(6125,0x2f01410ad071314c157b),
(6135,0x2e013e0ad070714c1568),(6145,0x2e013b0ac06fc14b1556),(6155,0x2d01380ac06f114b1543),(6165,0x2d01350ab06e614b1530),
(6175,0x2c01320aa06db14a151e),(6185,0x2c012f0aa06d014a150b),(6195,0x2c012c0a906c514914f9),(6205,0x2b01290a906ba14914e6),
(6215,0x2b01260a806af14914d4),(6225,0x2b01230a806a414914c1),(6235,0x2b01200a7069914814af),(6245,0x2a011d0a6068f147149d),
(6255,0x29011b0a60684148148a),(6265,0x2901180a506791471478),(6275,0x2901150a4066f1461466),(6285,0x2901120a406641461454)] = true := by
  decide +kernel

private def c8_40 : run g8 8 65536 4096 cl8 6295 [
(6295,0x2801100a3065a1461441),(6305,0x28010d0a3064f146142f),(6315,0x28010a0a20645145141d),(6325,0x2701080a1063b145140b),
(6335,0x2701050a1063014413f9),(6345,0x2701020a0062614413e7),(6355,0x2601000a0061c14313d5),(6365,0x2600fd09f061214313c3),
(6375,0x2600fb09e060814313b1),(6385,0x2600f809e05fe142139f),(6395,0x2500f609d05f4141138e),(6405,0x2400f409d05ea141137c),
(6415,0x2500f109c05e0141136a),(6425,0x2400ef09c05d61411358),(6435,0x2300ed09b05cc1401347),(6445,0x2400ea09a05c313f1335),
(6455,0x2300e809a05b913f1323),(6465,0x2200e609905af13e1312),(6475,0x2300e309805a613e1300),(6485,0x2200e1098059c13d12ef),
(6495,0x2200df097059313e12dd),(6505,0x2100dd097058913d12cc),(6515,0x2100db096058013d12ba),(6525,0x2000d9095057713c12a9),
(6535,0x2100d6095056d13b1298),(6545,0x2100d4094056413c1286)] = true := by
  decide +kernel

private def c8_41 : run g8 8 65536 4096 cl8 6555 [
(6555,0x2000d2093055b13b1275),(6565,0x2000d0093055213a1264),(6575,0x2000ce09205491391253),(6585,0x1f00cc092053f13a1241),
(6595,0x1f00ca09205361391230),(6605,0x1f00c8090052e139121f),(6615,0x1f00c608f0525138120e),(6625,0x1f00c408f051c13811fd),
(6635,0x1e00c208f051313711ec),(6645,0x1d00c108e050a13711db),(6655,0x1d00bf08e050113711ca),(6665,0x1d00bd08d04f913611b9),
(6675,0x1d00bb08c04f013611a8),(6685,0x1d00b908b04e81351198),(6695,0x1d00b708b04df1341187),(6705,0x1c00b608a04d71341176),
(6715,0x1c00b408a04ce1341165),(6725,0x1c00b208904c61331155),(6735,0x1b00b108904bd1331144),(6745,0x1b00af08804b51331133),
(6755,0x1b00ad08704ad1321123),(6765,0x1b00ab08604a51321112),(6775,0x1a00aa087049c1311102),(6785,0x1a00a8086049413110f1),
(6795,0x1a00a7085048c13010e1),(6805,0x1a00a5085048413010d0),(6815,0x1a00a3084047c12f10c0),(6825,0x1900a2084047412e10b0)] = true := by
  decide +kernel

private def c8_42 : run g8 8 65536 4096 cl8 6835 [
(6835,0x1900a0083046c12f109f),(6845,0x19009f082046512e108f),(6855,0x19009d081045d12d107f),(6865,0x18009c081045512d106f),
(6875,0x18009a081044d12c105f),(6885,0x18009907f044612c104f),(6895,0x18009707f043e12c103e),(6905,0x17009607e043712b102e),
(6915,0x18009407e042f12b101e),(6925,0x17009307d042812b100e),(6935,0x17009207d04201290fff),(6945,0x17009007c04191290fef),
(6955,0x16008f07c04111280fdf),(6965,0x16008e07b040a1280fcf),(6975,0x16008c07a04031280fbf),(6985,0x16008b07903fc1280faf),
(6995,0x15008a07903f41260fa0),(7005,0x16008807903ed1260f90),(7015,0x15008707803e61260f80),(7025,0x15008607703df1250f71),
(7035,0x15008407703d81250f61),(7045,0x15008307603d11240f52),(7055,0x15008207603ca1240f42),(7065,0x14008107503c31230f33),
(7075,0x14008007403bd1230f23),(7085,0x14007e07403b61220f14),(7095,0x14007d07303af1210f05),(7105,0x14007c07303a81220ef5),
(7115,0x13007b07203a21210ee6),(7125,0x13007a071039b1200ed7)] = true := by
  decide +kernel

private def c8_43 : run g8 8 65536 4096 cl8 7135 [
(7135,0x130079071039411f0ec8),(7145,0x130077070038e1200eb8),(7155,0x130076070038711f0ea9),(7165,0x13007506f038111f0e9a),
(7175,0x13007406e037b11e0e8b),(7185,0x12007306e037411d0e7c),(7195,0x12007206d036e11d0e6d),(7205,0x12007106c036811d0e5e),
(7215,0x12007006d036111c0e4f),(7225,0x12006f06c035b11c0e40),(7235,0x11006e06b035511a0e32),(7245,0x11006d06a034f11a0e23),
(7255,0x11006c06a034911a0e14),(7265,0x11006b069034311a0e05),(7275,0x11006a068033d1180df7),(7285,0x11006906803371180de8),
(7295,0x11006806703311180dd9),(7305,0x100067067032b1170dcb),(7315,0x10006606703251170dbc),(7325,0x100065066031f1160dae),
(7335,0x10006406603191160d9f),(7345,0x10006306503141150d91),(7355,0x100062064030e1150d82),(7365,0x10006106403081140d74),
(7375,0x10006006303031130d66),(7385,0xf006006302fd1130d58),(7395,0xf005f06302f71130d49),(7405,0xf005e06202f21120d3b),
(7415,0xf005d06202ec1110d2d),(7425,0xf005c06102e71110d1f),(7435,0xf005b06002e21100d11),(7445,0xf005a06002dc1100d03)] = true := by
  decide +kernel

private def c8_44 : run g8 8 65536 4096 cl8 7455 [
(7455,0xe005a05f02d710f0cf5),(7465,0xe005905f02d110f0ce7),(7475,0xe005805e02cc10e0cd9),(7485,0xe005705e02c710e0ccb),
(7495,0xe005605d02c210d0cbd),(7505,0xe005605c02bd10d0caf),(7515,0xe005505b02b810d0ca1),(7525,0xe005405c02b210b0c94),
(7535,0xe005305b02ad10b0c86),(7545,0xd005305b02a810b0c78),(7555,0xd005205a02a310a0c6b),(7565,0xd005105a029e1090c5d),
(7575,0xd005005902991090c4f),(7585,0xd005005802951080c42),(7595,0xd004f05802901080c34),(7605,0xd004e057028b1070c27),
(7615,0xc004e05702861070c19),(7625,0xc004d05702811060c0c),(7635,0xd004c056027d1050bff),(7645,0xc004c05502781060bf1),
(7655,0xc004b05502731050be4),(7665,0xc004a054026f1040bd7),(7675,0xc004a054026a1030bca),(7685,0xc004905302661030bbd),
(7695,0xc004805302611020bb0),(7705,0xb0048052025d1020ba2),(7715,0xc004705202581020b95),(7725,0xc004605102541010b88),
(7735,0xb0046051024f1010b7b)] = true := by
  decide +kernel

private def c8_45 : run g8 8 4096 256 cl8 7745 [
(7745,0xb0455024bffb6f),(7755,0xc04450247ffb62),(7765,0xb04450242feb55),(7775,0xb0434f23efeb48),
(7785,0xb0434e23afeb3b),(7795,0xb0424e236fdb2e),(7805,0xa0424e231fcb22),(7815,0xb0414d22dfcb15),
(7825,0xb0404d229fbb09),(7835,0xa0404c225faafc),(7845,0xb03f4c221faaef),(7855,0xa03f4b21df9ae3),
(7865,0xa03e4b219f9ad6),(7875,0xa03e4a215f8aca),(7885,0xa03d4a211f7abe),(7895,0x903d4a20df7ab1),
(7905,0xa03c49209f6aa5),(7915,0xa03b49205f6a99),(7925,0xa03b48202f6a8c),(7935,0xa03a481fef5a80),
(7945,0x903a471faf4a74),(7955,0xa039471f6f4a68),(7965,0x9039461f3f3a5c),(7975,0xa038461eff2a50),
(7985,0x9038461ebf2a44),(7995,0xa037451e8f1a38),(8005,0x9037451e4f1a2c),(8015,0x9037451e0f0a20),
(8025,0x9036441ddf0a14),(8035,0x8036441d9efa08),(8045,0x9035431d6ef9fc),(8055,0x8035431d2ee9f1),
(8065,0x9034421cfed9e5),(8075,0x8034421cbed9d9),(8085,0x9033411c8ec9ce),(8095,0x8033411c5ec9c2),
(8105,0x9032411c1eb9b7),(8115,0x8032401beea9ab),(8125,0x80323f1bbe99a0)] = true := by
  decide +kernel

private def c8_46 : run g8 8 4096 256 cl8 8135 [
(8135,0x8031401b7e9994),(8145,0x80313f1b4e8989),(8155,0x80303e1b1e897d),(8165,0x80303e1aee7972),
(8175,0x70303e1aae7967),(8185,0x802f3e1a7e795b),(8195,0x702f3d1a4e6950),(8205,0x802e3d1a1e5945),
(8215,0x802e3c19ee493a),(8225,0x702e3c19be492f),(8235,0x802d3b198e3924),(8245,0x702d3b195e2919),
(8255,0x802c3b192e290e),(8265,0x702c3a18fe1903),(8275,0x702c3a18ce18f8),(8285,0x802b3a189e08ed),
(8295,0x702b39186e08e2),(8305,0x702b39183df8d7),(8315,0x702a39180de8cd),(8325,0x702a3917dde8c2),
(8335,0x602a3717bdd8b7),(8345,0x702937178dd8ac),(8355,0x702937175dc8a2),(8365,0x602937172dc897),
(8375,0x702836170db88d),(8385,0x60283616ddb882),(8395,0x60283616ad9878),(8405,0x702735168d986d),
(8415,0x602735165d8863),(8425,0x602735162d7859),(8435,0x702634160d884e),(8445,0x60263415dd7844),
(8455,0x60263415ad683a),(8465,0x602533158d682f),(8475,0x602533155d5825),(8485,0x602532153d581b),
(8495,0x602433150d4811),(8505,0x60243214ed3807),(8515,0x60243214bd37fd),(8525,0x602331149d27f3),
(8535,0x602331147d17e9),(8545,0x602331144d17df),(8555,0x502330142d07d5),(8565,0x60223013fd07cb)] = true := by
  decide +kernel

private def c8_47 : run g8 8 4096 256 cl8 8575 [
(8575,0x60223013dcf7c2),(8585,0x50222f13bce7b8),(8595,0x502230138ce7ae),(8605,0x60212f136ce7a4),
(8615,0x50212e134cc79b),(8625,0x50212e132cc791),(8635,0x60202e12fcb788),(8645,0x60202e12dcb77e),
(8655,0x50202d12bca775),(8665,0x50202d129ca76b),(8675,0x601f2c127c8762),(8685,0x501f2d124c8758),
(8695,0x501f2c122c874f),(8705,0x501f2c120c7746),(8715,0x501e2c11ec773c),(8725,0x501e2b11cc6733),
(8735,0x501e2b11ac572a),(8745,0x501e2a118c4721),(8755,0x501d2a116c3718),(8765,0x501d2a114c470e),
(8775,0x501d2a112c3705),(8785,0x501d29110c26fc),(8795,0x501c2910ec26f3),(8805,0x501c2910cc16ea),
(8815,0x501c2910ac16e1),(8825,0x401c28108bf6d9),(8835,0x401c28106bf6d0),(8845,0x501b28104be6c7),
(8855,0x501b28102be6be),(8865,0x401b28100be6b5),(8875,0x401b280febc6ad),(8885,0x401b270fdbc6a4),
(8895,0x501a260fbbc69b),(8905,0x401a260f9ba693),(8915,0x401a260f7ba68a),(8925,0x401a260f5b9682),
(8935,0x5019250f4b9679),(8945,0x5019250f2b8671),(8955,0x4019250f0b8668),(8965,0x4019250eeb7660),
(8975,0x4019240edb7657),(8985,0x4019240ebb664f),(8995,0x4018240e9b5647),(9005,0x4018230e8b463f),
(9015,0x4018240e6b4636),(9025,0x4018240e4b462e),(9035,0x4018230e3b3626),(9045,0x4017230e1b261e),
(9055,0x4017230dfb2616),(9065,0x4017220deb160e),(9075,0x4017220dcb0606)] = true := by
  decide +kernel

private def c8_48 : run g8 8 4096 256 cl8 9085 [
(9085,0x3017220dbb05fe),(9095,0x4016220d9af5f6),(9105,0x4016220d7af5ee),(9115,0x4016210d6ae5e6),
(9125,0x4016210d4ae5de),(9135,0x3016210d3ad5d6),(9145,0x3016210d1ac5cf),(9155,0x4015200d0ac5c7),
(9165,0x4015210ceab5bf),(9175,0x4015200cdab5b7),(9185,0x4015200cbaa5b0),(9195,0x3015200caaa5a8),
(9205,0x3015200c8a85a1),(9215,0x40141f0c7a8599),(9225,0x40141f0c6a7592),(9235,0x40141f0c4a758a),
(9245,0x30141e0c3a6583),(9255,0x30141f0c1a657b),(9265,0x30141e0c0a5574),(9275,0x30141e0bfa456d),
(9285,0x40131e0bda4565),(9295,0x40131e0bca355e),(9305,0x30131d0bba2557),(9315,0x30131e0b9a2550),
(9325,0x30131d0b8a2548),(9335,0x30131d0b7a1541),(9345,0x30131d0b5a053a),(9355,0x40121d0b4a0533),
(9365,0x30121c0b39f52c),(9375,0x30121c0b29f525),(9385,0x30121c0b09e51e),(9395,0x30121c0af9d517),
(9405,0x30121b0ae9d510),(9415,0x30121b0ad9c509),(9425,0x30111c0ab9c502),(9435,0x30111b0aa9c4fb),
(9445,0x30111b0a99a4f5),(9455,0x30111a0a89a4ee),(9465,0x30111a0a79a4e7),(9475,0x30111b0a5984e1),
(9485,0x30111a0a4984da),(9495,0x20111a0a3984d3),(9505,0x30101a0a2974cd),(9515,0x3010190a1974c6),
(9525,0x3010190a0964bf),(9535,0x30101909f954b9),(9545,0x30101909e954b2),(9555,0x30101909c944ac),
(9565,0x20101909b934a6),(9575,0x20101909a9349f),(9585,0x300f1909992499),(9595,0x300f1809891493),
(9605,0x300f180979248c),(9615,0x300f1809691486),(9625,0x300f1809590480),(9635,0x200f180948f47a),
(9645,0x200f170938f473),(9655,0x200f170928f46d),(9665,0x200f170918e467),(9675,0x300e170908d461),
(9685,0x300e1708f8d45b)] = true := by
  decide +kernel

private def c8_49 : run g8 8 4096 256 cl8 9695 [
(9695,0x300e1708e8c455),(9705,0x300e1608d8c44f),(9715,0x200e1608c8b449),(9725,0x200e1608b8b443),
(9735,0x200e1608a8a43d),(9745,0x200e160898a437),(9755,0x200e1608889431),(9765,0x200e160878842c),
(9775,0x300d1608688426),(9785,0x300d1608587420),(9795,0x200d160848741a),(9805,0x200d1608387414),
(9815,0x200d150838540f),(9825,0x200d1508285409),(9835,0x200d1508184404),(9845,0x200d15080843fe),
(9855,0x200d1407f843f8),(9865,0x200d1407e833f3),(9875,0x300c1407d833ed),(9885,0x300c1507c823e8),
(9895,0x200c1407c823e2),(9905,0x200c1407b813dd),(9915,0x200c1407a813d7),(9925,0x200c14079803d2),
(9935,0x200c140787f3cd),(9945,0x200c140777f3c7),(9955,0x200c130777e3c2),(9965,0x200c130767d3bd),
(9975,0x200c130757d3b8),(9985,0x200b130747d3b2),(9995,0x200b130737c3ad),(10005,0x200b120737c3a8),
(10015,0x200b120727b3a3),(10025,0x200b120717a39e),(10035,0x200b130707a399),(10045,0x200b1207079394),
(10055,0x200b1206f7938f),(10065,0x200b1206e7838a),(10075,0x200b1206d78385),(10085,0x200b1106d77380),
(10095,0x100b1106c7737b),(10105,0x100b1206b76376),(10115,0x200a1206a76371),(10125,0x200a1106a7536c),
(10135,0x200a1106975367),(10145,0x200a1106875362),(10155,0x200a100687435e),(10165,0x200a1106773359),
(10175,0x200a1106673354),(10185,0x200a1006672350),(10195,0x200a100657234b),(10205,0x200a1006472346),
(10215,0x100a1006470342),(10225,0x100a100637033d),(10235,0x100a1006270338),(10245,0x100a0f0626f334),
(10255,0x2009100616f32f),(10265,0x2009100606e32b),(10275,0x20090f0606e326),(10285,0x20090f05f6d322),
(10295,0x20091005e6d31d),(10305,0x20090f05e6c319),(10315,0x20090f05d6c315),(10325,0x20091005c6c310)] = true := by
  decide +kernel

private def c8_50 : run g8 8 4096 256 cl8 10335 [
(10335,0x10090f05c6b30c),(10345,0x10090f05b6a308),(10355,0x10090e05b6a303),(10365,0x10090f05a6a2ff),
(10375,0x10090f059692fb),(10385,0x10090e059682f7),(10395,0x10090f058682f2),(10405,0x20080e058682ee),
(10415,0x20080e057672ea),(10425,0x20080e057672e6),(10435,0x20080e056662e2),(10445,0x20080e055652de),
(10455,0x20080e055652da),(10465,0x20080e054642d6),(10475,0x20080d054652d1),(10485,0x10080e053652cd),
(10495,0x10080d053632ca),(10505,0x10080e052632c6),(10515,0x10080d052622c2),(10525,0x10080d051622be),
(10535,0x10080d051622ba),(10545,0x10080d050612b6),(10555,0x10080e04f612b2),(10565,0x10080d04f612ae),
(10575,0x10080d04e602aa),(10585,0x20070d04e5f2a7),(10595,0x20070d04d5f2a3),(10605,0x20070d04d5f29f),
(10615,0x20070d04c5f29b),(10625,0x20070c04c5d298),(10635,0x20070d04b5d294),(10645,0x10070c04b5d290),
(10655,0x10070d04a5c28d),(10665,0x10070c04a5c289),(10675,0x10070c04a5c285),(10685,0x10070c0495b282),
(10695,0x10070c0495b27e),(10705,0x10070c0485a27b),(10715,0x10070b0485a277),(10725,0x10070c04759274),
(10735,0x10070b04759270),(10745,0x10070c0465826d),(10755,0x10070b04659269),(10765,0x10070c04558266),
(10775,0x10070b04558262),(10785,0x10070c0445725f),(10795,0x20060b0445625c),(10805,0x20060b04457258),
(10815,0x20060b04356255),(10825,0x10060b04355252),(10835,0x10060b0425524e),(10845,0x10060b0425524b),
(10855,0x10060b04154248),(10865,0x10060b04153245),(10875,0x10060a04154241),(10885,0x10060b0405323e),
(10895,0x10060a0405323b),(10905,0x10060b03f52238),(10915,0x10060a03f51235),(10925,0x10060a03f52231),
(10935,0x10060b03e5122e),(10945,0x10060a03e5122b),(10955,0x10060b03d50228),(10965,0x10060a03d50225)] = true := by
  decide +kernel

private def c8_51 : run g8 8 4096 256 cl8 10975 [
(10975,0x10060a03d50222),(10985,0x10060a03c4f21f),(10995,0x10060a03c4f21c),(11005,0x10060903c4e219),
(11015,0x10060a03b4e216),(11025,0x10060a03b4e213),(11035,0x10050a03a4d210),(11045,0x10050a03a4d20d),
(11055,0x10050903a4d20a),(11065,0x10050a0394d207),(11075,0x1005090394c204),(11085,0x1005090394b202),
(11095,0x10050a0384b1ff),(11105,0x1005090384b1fc),(11115,0x1005090384a1f9),(11125,0x1005090374a1f6),
(11135,0x100509037491f4),(11145,0x100509037491f1),(11155,0x100509036491ee),(11165,0x100509036491eb),
(11175,0x100508036481e9),(11185,0x100509035481e6),(11195,0x100509035481e3),(11205,0x100508035481e0),
(11215,0x100509034471de),(11225,0x100508034471db),(11235,0x100508034461d9),(11245,0x100509033461d6),
(11255,0x100508033461d3),(11265,0x100508033451d1),(11275,0x509032451ce),(11285,0x508032441cc),
(11295,0x508032441c9),(11305,0x509031431c7),(11315,0x508031441c4),(11325,0x100408031431c2),
(11335,0x100409030431bf),(11345,0x100408030421bd),(11355,0x100408030421ba),(11365,0x100407030421b8),
(11375,0x10040802f421b5),(11385,0x10040802f411b3),(11395,0x10040702f411b0),(11405,0x10040802e411ae),
(11415,0x10040802e401ac),(11425,0x10040702e401a9),(11435,0x10040702e401a7),(11445,0x10040802d3f1a5),
(11455,0x10040802d3f1a2),(11465,0x10040702d3f1a0),(11475,0x10040802c3e19e),(11485,0x10040802c3f19b),
(11495,0x10040702c3e199),(11505,0x10040702c3d197),(11515,0x10040802b3d195),(11525,0x10040702b3d192),
(11535,0x10040702b3d190),(11545,0x10040702b3c18e),(11555,0x10040702a3c18c),(11565,0x10040702a3b18a),
(11575,0x40702a3b188),(11585,0x40702a3b185),(11595,0x4070293b183),(11605,0x4070293b181)] = true := by
  decide +kernel

private def c8_52 : run g8 8 4096 256 cl8 11615 [
(11615,0x4070293a17f),(11625,0x4060293a17d),(11635,0x4070283917b),(11645,0x40702839179),
(11655,0x40702839177),(11665,0x40602838175),(11675,0x40702738173),(11685,0x10030702738171),
(11695,0x1003060273816f),(11705,0x1003060273716d),(11715,0x1003070263716b),(11725,0x10030702637169),
(11735,0x10030602636167),(11745,0x10030602636165),(11755,0x10030602636163),(11765,0x10030702536161),
(11775,0x1003060253615f),(11785,0x1003060253515d),(11795,0x1003060253515b),(11805,0x10030702435159),
(11815,0x10030602435157),(11825,0x10030602435155),(11835,0x10030602435153),(11845,0x10030602434152),
(11855,0x10030602334150),(11865,0x1003060233314e),(11875,0x1003060233314c),(11885,0x1003060233314a),
(11895,0x10030502332149),(11905,0x10030602232147),(11915,0x10030602232145),(11925,0x10030602232143),
(11935,0x10030502232141),(11945,0x30502231140),(11955,0x3060213113e),(11965,0x3060213113c),
(11975,0x3060213013b),(11985,0x30502130139),(11995,0x30502130137),(12005,0x30602030135),
(12015,0x30602030134),(12025,0x30502030132),(12035,0x30502030130),(12045,0x3050202f12f),
(12055,0x30601f2f12d),(12065,0x30601f2e12c),(12075,0x30501f2e12a),(12085,0x30501f2e128),
(12095,0x30501f2e127),(12105,0x30501f2e125),(12115,0x30501e2d124),(12125,0x30501e2d122),
(12135,0x30501e2d120),(12145,0x30501e2d11f),(12155,0x30501e2d11d),(12165,0x30401e2c11c),
(12175,0x30501d2c11a),(12185,0x10020501d2c119),(12195,0x10020501d2c117),(12205,0x10020501d2b116),
(12215,0x10020401d2b114),(12225,0x10020501c2b113),(12235,0x10020501c2b111),(12245,0x10020501c2a110)] = true := by
  decide +kernel

private def c8_53 : run g8 8 4096 256 cl8 12255 [
(12255,0x10020501c2b10e),(12265,0x10020501c2a10d),(12275,0x10020401c2910c),(12285,0x10020401c2a10a),
(12295,0x10020501b29109),(12305,0x10020501b2a107),(12315,0x10020501b29106),(12325,0x10020401b29104),
(12335,0x10020401b29103),(12345,0x10020401b28102),(12355,0x10020501a29100),(12365,0x10020501a280ff),
(12375,0x10020501a270fe),(12385,0x10020401a280fc),(12395,0x10020401a270fb),(12405,0x10020401a270fa),
(12415,0x10020401a270f8),(12425,0x100205019270f7),(12435,0x100205019260f6),(12445,0x100204019270f4),
(12455,0x204019260f3),(12465,0x204019260f2),(12475,0x204019260f0),(12485,0x204019260ef),
(12495,0x205018250ee),(12505,0x204018250ed),(12515,0x204018260eb),(12525,0x204018250ea),
(12535,0x204018250e9),(12545,0x204018240e8),(12555,0x204018250e6),(12565,0x204017240e5),
(12575,0x204017240e4),(12585,0x204017240e3),(12595,0x204017230e2),(12605,0x204017240e0),
(12615,0x204017240df),(12625,0x204017230de),(12635,0x203017230dd),(12645,0x204016230dc),
(12655,0x204016220db),(12665,0x204016230d9),(12675,0x204016230d8),(12685,0x204016220d7),
(12695,0x203016220d6),(12705,0x203016220d5),(12715,0x203016210d4),(12725,0x204015210d3),
(12735,0x204015210d2),(12745,0x204015220d0),(12755,0x204015210cf),(12765,0x204015210ce),
(12775,0x203015210cd),(12785,0x203015210cc),(12795,0x203015200cb),(12805,0x204014200ca),
(12815,0x204014200c9),(12825,0x204014200c8),(12835,0x204014200c7),(12845,0x2030141f0c6),
(12855,0x2030141f0c5),(12865,0x2030141f0c4),(12875,0x2030141f0c3),(12885,0x2030141f0c2)] = true := by
  decide +kernel

private def c8_54 : run g8 8 4096 256 cl8 12895 [
(12895,0x2040131f0c1),(12905,0x1001040131e0c0),(12915,0x1001040131e0bf),(12925,0x1001030131e0be),
(12935,0x1001030131e0bd),(12945,0x1001030131e0bc),(12955,0x1001030131e0bb),(12965,0x1001030131e0ba),
(12975,0x1001030131d0b9),(12985,0x1001030131d0b8),(12995,0x1001040121d0b7),(13005,0x1001030121d0b6),
(13015,0x1001030121d0b5),(13025,0x1001030121d0b4),(13035,0x1001030121d0b3),(13045,0x1001030121d0b2),
(13055,0x1001030121d0b1),(13065,0x1001030121d0b0),(13075,0x1001030121c0b0),(13085,0x1001030121c0af),
(13095,0x1001030111c0ae),(13105,0x1001030111c0ad),(13115,0x1001030111c0ac),(13125,0x1001030111c0ab),
(13135,0x1001030111c0aa),(13145,0x1001030111c0a9),(13155,0x1001030111c0a8),(13165,0x1001030111b0a8),
(13175,0x1001030111b0a7),(13185,0x1001020111b0a6),(13195,0x1020111b0a5),(13205,0x1030101b0a4),
(13215,0x1030101b0a3),(13225,0x1030101b0a2),(13235,0x1030101a0a2),(13245,0x1030101a0a1),
(13255,0x1030101a0a0),(13265,0x1030101a09f),(13275,0x1030101a09e),(13285,0x1020101909e),
(13295,0x1020101909d),(13305,0x1020101909c),(13315,0x10300f1909b),(13325,0x10300f1909a),
(13335,0x10300f1809a),(13345,0x10300f19099),(13355,0x10300f19098),(13365,0x10300f19097),
(13375,0x10300f18097),(13385,0x10200f18096),(13395,0x10200f18095),(13405,0x10200f18094),
(13415,0x10200f18093),(13425,0x10200f17093),(13435,0x10200f18092),(13445,0x10300e18091),
(13455,0x10300e17091),(13465,0x10300e17090),(13475,0x10300e1708f),(13485,0x10300e1708e),
(13495,0x10200e1708e),(13505,0x10200e1708d),(13515,0x10200e1708c),(13525,0x10200e1608c)] = true := by
  decide +kernel

private def c8_55 : run g8 8 4096 256 cl8 13535 [
(13535,0x10200e1608b),(13545,0x10200e1708a),(13555,0x10200e17089),(13565,0x10200e16089),
(13575,0x10300d16088),(13585,0x10300d16087),(13595,0x10300d16087),(13605,0x10300d16086),
(13615,0x10200d16085),(13625,0x10200d15085),(13635,0x10200d15084),(13645,0x10200d16083),
(13655,0x10200d15083),(13665,0x10200d15082),(13675,0x10200d15081),(13685,0x10200d15081),
(13695,0x10200d15080),(13705,0x10200d1507f),(13715,0x10200d1407f),(13725,0x10300c1507e),
(13735,0x10300c1407e),(13745,0x10200c1407d),(13755,0x10200c1507c),(13765,0x10200c1407c),
(13775,0x10200c1407b),(13785,0x10200c1407a),(13795,0x10200c1407a),(13805,0x10200c14079),
(13815,0x10200c13079),(13825,0x10200c14078),(13835,0x10200c14077),(13845,0x10200c13077),
(13855,0x10200c14076),(13865,0x10200c13076),(13875,0x10200b13075),(13885,0x10200b13075),
(13895,0x10200b13074),(13905,0x10200b13073),(13915,0x10200b13073),(13925,0x10200b13072),
(13935,0x10200b12072),(13945,0x10200b13071),(13955,0x10200b12071),(13965,0x10200b12070),
(13975,0x10200b12070),(13985,0x10200b1206f),(13995,0x10200b1206e),(14005,0x10200b1206e),
(14015,0x10200b1206d),(14025,0x10100b1206d),(14035,0x10100b1206c),(14045,0x10100b1106c),
(14055,0x10200a1206b),(14065,0x10200a1106b),(14075,0x10200a1206a),(14085,0x10200a1106a),
(14095,0x10200a11069),(14105,0x10200a11069),(14115,0x10200a11068),(14125,0x10200a11068),
(14135,0x10200a11067),(14145,0x10200a10067),(14155,0x10200a11066),(14165,0x10200a10066)] = true := by
  decide +kernel

private def c8_56 : run g8 8 4096 256 cl8 14175 [
(14175,0x10200a11065),(14185,0x10100a10065),(14195,0x10100a11064),(14205,0x10100a10064),
(14215,0x10100a10063),(14225,0x10100a10063),(14235,0x10100a10062),(14245,0x10200910062),
(14255,0x10000200910061),(14265,0x10000200910061),(14275,0x10000200910060),(14285,0x10000200910060),
(14295,0x1000020091005f),(14305,0x1000020091005f),(14315,0x1000020091005e),(14325,0x1000020090f05e),
(14335,0x1000020090f05e),(14345,0x1000020090f05d),(14355,0x1000020090f05d),(14365,0x1000010090f05c),
(14375,0x1000010090f05c),(14385,0x1000010090f05b),(14395,0x1000010090f05b),(14405,0x1000010090f05a),
(14415,0x1000010090f05a),(14425,0x1000010090e05a),(14435,0x1000010090f059),(14445,0x1000010090e059),
(14455,0x1000010090f058),(14465,0x1000020080e058),(14475,0x1000020080e058),(14485,0x1000020080e057),
(14495,0x1000020080e057),(14505,0x1000020080e056),(14515,0x1000020080e056),(14525,0x1000020080f055),
(14535,0x1000020080e055),(14545,0x1000020080e055),(14555,0x1000020080e054),(14565,0x10080e054),
(14575,0x10080e053),(14585,0x10080e053),(14595,0x10080d053),(14605,0x10080e052),
(14615,0x10080d052),(14625,0x10080e051),(14635,0x10080d051),(14645,0x10080d051),
(14655,0x10080e050),(14665,0x10080d050),(14675,0x10080d050),(14685,0x10080d04f),
(14695,0x10080d04f),(14705,0x20070d04e),(14715,0x20070d04e),(14725,0x20070d04e),
(14735,0x20070d04d),(14745,0x20070d04d),(14755,0x20070c04d),(14765,0x20070d04c),
(14775,0x20070c04c),(14785,0x10070c04c),(14795,0x10070d04b),(14805,0x10070c04b)] = true := by
  decide +kernel

private def c8_57 : run g8 8 4096 256 cl8 14815 [
(14815,0x10070c04b),(14825,0x10070c04a),(14835,0x10070c04a),(14845,0x10070d049),
(14855,0x10070c049),(14865,0x10070c049),(14875,0x10070c048),(14885,0x10070c048),
(14895,0x10070c048),(14905,0x10070c047),(14915,0x10070c047),(14925,0x10070b047),
(14935,0x10070c046),(14945,0x10070c046),(14955,0x10070b046),(14965,0x10070c045),
(14975,0x10070c045),(14985,0x10070b045),(14995,0x20060b045),(15005,0x20060b044),
(15015,0x20060b044),(15025,0x20060b044),(15035,0x10060b043),(15045,0x10060b043),
(15055,0x10060b043),(15065,0x10060b042),(15075,0x10060b042),(15085,0x10060b042),
(15095,0x10060b041),(15105,0x10060b041),(15115,0x10060b041),(15125,0x10060a041),
(15135,0x10060b040),(15145,0x10060b040),(15155,0x10060a040),(15165,0x10060b03f),
(15175,0x10060b03f),(15185,0x10060a03f),(15195,0x10060b03e),(15205,0x10060b03e),
(15215,0x10060a03e),(15225,0x10060a03e),(15235,0x10060b03d),(15245,0x10060a03d),
(15255,0x10060a03d),(15265,0x10060a03d),(15275,0x10060a03c),(15285,0x10060a03c),
(15295,0x10060a03c),(15305,0x10060a03b),(15315,0x10060a03b),(15325,0x10050a03b),
(15335,0x10050903b),(15345,0x10050a03a),(15355,0x10050a03a),(15365,0x10050903a),
(15375,0x10050903a),(15385,0x10050a039),(15395,0x10050a039),(15405,0x100509039),
(15415,0x100509039),(15425,0x10050a038),(15435,0x100509038),(15445,0x100509038)] = true := by
  decide +kernel

private def c8_58 : run g8 8 4096 256 cl8 15455 [
(15455,0x10050a037),(15465,0x100509037),(15475,0x100509037),(15485,0x100509037),
(15495,0x100509037),(15505,0x100509036),(15515,0x100509036),(15525,0x100509036),
(15535,0x100508036),(15545,0x100509035),(15555,0x100509035),(15565,0x100509035),
(15575,0x100508035),(15585,0x100509034),(15595,0x100509034),(15605,0x100509034),
(15615,0x100508034),(15625,0x100509033),(15635,0x100509033),(15645,0x100508033),
(15655,0x100508033),(15665,0x509032),(15675,0x509032),(15685,0x508032),
(15695,0x508032),(15705,0x508032),(15715,0x509031),(15725,0x508031),
(15735,0x100408031),(15745,0x100408031),(15755,0x100408031),(15765,0x100408030),
(15775,0x100408030),(15785,0x100408030),(15795,0x100408030),(15805,0x10040802f),
(15815,0x10040802f),(15825,0x10040802f),(15835,0x10040802f),(15845,0x10040702f),
(15855,0x10040802e),(15865,0x10040802e),(15875,0x10040802e),(15885,0x10040702e),
(15895,0x10040702e),(15905,0x10040802d),(15915,0x10040802d),(15925,0x10040802d),
(15935,0x10040702d),(15945,0x10040702d),(15955,0x10040802c),(15965,0x10040802c),
(15975,0x10040702c),(15985,0x10040702c),(15995,0x10040702c),(16005,0x10040802b),
(16015,0x10040702b),(16025,0x10040702b),(16035,0x10040702b),(16045,0x10040702b),
(16055,0x10040802a),(16065,0x10040702a),(16075,0x10040702a),(16085,0x40702a)] = true := by
  decide +kernel

private def c8_59 : run g8 8 4096 256 cl8 16095 [
(16095,0x40702a),(16105,0x40702a),(16115,0x407029),(16125,0x407029),
(16135,0x407029),(16145,0x407029),(16155,0x406029),(16165,0x406029),
(16175,0x407028),(16185,0x407028),(16195,0x407028),(16205,0x406028),
(16215,0x406028),(16225,0x407027),(16235,0x407027),(16245,0x100307027),
(16255,0x100306027),(16265,0x100306027),(16275,0x100306027),(16285,0x100307026),
(16295,0x100307026),(16305,0x100307026),(16315,0x100306026),(16325,0x100306026),
(16335,0x100306026),(16345,0x100307025),(16355,0x100307025),(16365,0x100306025),
(16375,0x100306025),(16385,0x100306025),(16395,0x100306025),(16405,0x100306025),
(16415,0x100306024),(16425,0x100306024),(16435,0x100306024),(16445,0x100306024),
(16455,0x100306024),(16465,0x100306024),(16475,0x100306023),(16485,0x100306023),
(16495,0x100306023),(16505,0x100306023),(16515,0x100306023),(16525,0x100306023),
(16535,0x100305023),(16545,0x100306022),(16555,0x100306022),(16565,0x100306022),
(16575,0x100306022),(16585,0x100305022),(16595,0x100305022),(16605,0x305022),
(16615,0x306021),(16625,0x306021),(16635,0x306021),(16645,0x305021),
(16655,0x305021),(16665,0x305021),(16675,0x305021),(16685,0x306020),
(16695,0x306020),(16705,0x306020),(16715,0x305020),(16725,0x305020)] = true := by
  decide +kernel

private def c8_60 : run g8 8 4096 256 cl8 16735 [
(16735,0x305020),(16745,0x305020),(16755,0x30601f),(16765,0x30601f),
(16775,0x30501f),(16785,0x30501f),(16795,0x30501f),(16805,0x30501f),
(16815,0x30501f),(16825,0x30501f),(16835,0x30601e),(16845,0x30501e),
(16855,0x30501e),(16865,0x30501e),(16875,0x30501e),(16885,0x30501e),
(16895,0x30501e),(16905,0x30501e),(16915,0x30501d),(16925,0x10020501d),
(16935,0x10020501d),(16945,0x10020501d),(16955,0x10020501d),(16965,0x10020501d),
(16975,0x10020501d),(16985,0x10020401d),(16995,0x10020501c),(17005,0x10020501c),
(17015,0x10020501c),(17025,0x10020501c),(17035,0x10020501c),(17045,0x10020501c),
(17055,0x10020401c),(17065,0x10020401c),(17075,0x10020401c),(17085,0x10020501b),
(17095,0x10020501b),(17105,0x10020501b),(17115,0x10020501b),(17125,0x10020501b),
(17135,0x10020401b),(17145,0x10020401b),(17155,0x10020401b),(17165,0x10020401b),
(17175,0x10020501a),(17185,0x10020501a),(17195,0x10020501a),(17205,0x10020401a),
(17215,0x10020401a),(17225,0x10020401a),(17235,0x10020401a),(17245,0x10020401a),
(17255,0x10020401a),(17265,0x100205019),(17275,0x100205019),(17285,0x100204019),
(17295,0x204019),(17305,0x204019),(17315,0x204019),(17325,0x204019),
(17335,0x204019),(17345,0x204019),(17355,0x204019),(17365,0x205018)] = true := by
  decide +kernel

private def c8_61 : run g8 8 4096 256 cl8 17375 [
(17375,0x204018),(17385,0x204018),(17395,0x204018),(17405,0x204018),
(17415,0x204018),(17425,0x204018),(17435,0x204018),(17445,0x204018),
(17455,0x204018),(17465,0x204017),(17475,0x204017),(17485,0x204017),
(17495,0x204017),(17505,0x204017),(17515,0x204017),(17525,0x204017),
(17535,0x204017),(17545,0x204017),(17555,0x203017),(17565,0x204016),
(17575,0x204016),(17585,0x204016),(17595,0x204016),(17605,0x204016),
(17615,0x204016),(17625,0x204016),(17635,0x204016),(17645,0x203016),
(17655,0x203016),(17665,0x203016),(17675,0x203016),(17685,0x204015),
(17695,0x204015),(17705,0x204015),(17715,0x204015),(17725,0x204015),
(17735,0x204015),(17745,0x203015),(17755,0x203015),(17765,0x203015),
(17775,0x203015),(17785,0x203015),(17795,0x203015),(17805,0x204014),
(17815,0x204014),(17825,0x204014),(17835,0x204014),(17845,0x204014),
(17855,0x203014),(17865,0x203014),(17875,0x203014),(17885,0x203014),
(17895,0x203014),(17905,0x203014),(17915,0x203014),(17925,0x204013),
(17935,0x100104013),(17945,0x100104013),(17955,0x100104013),(17965,0x100103013),
(17975,0x100103013),(17985,0x100103013),(17995,0x100103013),(18005,0x100103013)] = true := by
  decide +kernel

private def c8_62 : run g8 8 4096 256 cl8 18015 [
(18015,0x100103013),(18025,0x100103013),(18035,0x100103013),(18045,0x100103013),
(18055,0x100104012),(18065,0x100104012),(18075,0x100103012),(18085,0x100103012),
(18095,0x100103012),(18105,0x100103012),(18115,0x100103012),(18125,0x100103012),
(18135,0x100103012),(18145,0x100103012),(18155,0x100103012),(18165,0x100103012),
(18175,0x100103012),(18185,0x100103012),(18195,0x100103011),(18205,0x100103011),
(18215,0x100103011),(18225,0x100103011),(18235,0x100103011),(18245,0x100103011),
(18255,0x100103011),(18265,0x100103011),(18275,0x100103011),(18285,0x100103011),
(18295,0x100103011),(18305,0x100103011),(18315,0x100103011),(18325,0x100102011),
(18335,0x102011),(18345,0x103010),(18355,0x103010),(18365,0x103010),
(18375,0x103010),(18385,0x103010),(18395,0x103010),(18405,0x103010),
(18415,0x103010),(18425,0x103010),(18435,0x103010),(18445,0x103010),
(18455,0x102010),(18465,0x102010),(18475,0x102010),(18485,0x102010),
(18495,0x102010),(18505,0x10300f),(18515,0x10300f),(18525,0x10300f),
(18535,0x10300f),(18545,0x10300f),(18555,0x10300f),(18565,0x10300f),
(18575,0x10300f),(18585,0x10300f),(18595,0x10300f),(18605,0x10200f),
(18615,0x10200f),(18625,0x10200f),(18635,0x10200f),(18645,0x10200f)] = true := by
  decide +kernel

private def c8_63 : run g8 8 4096 256 cl8 18655 [
(18655,0x10200f),(18665,0x10200f),(18675,0x10300e),(18685,0x10300e),
(18695,0x10300e),(18705,0x10300e),(18715,0x10300e),(18725,0x10300e),
(18735,0x10300e),(18745,0x10300e),(18755,0x10200e),(18765,0x10200e),
(18775,0x10200e),(18785,0x10200e),(18795,0x10200e),(18805,0x10200e),
(18815,0x10200e),(18825,0x10200e),(18835,0x10200e),(18845,0x10200e),
(18855,0x10200e),(18865,0x10300d),(18875,0x10300d),(18885,0x10300d),
(18895,0x10300d),(18905,0x10300d),(18915,0x10200d),(18925,0x10200d),
(18935,0x10200d),(18945,0x10200d),(18955,0x10200d),(18965,0x10200d),
(18975,0x10200d),(18985,0x10200d),(18995,0x10200d),(19005,0x10200d),
(19015,0x10200d),(19025,0x10200d),(19035,0x10200d),(19045,0x10200d),
(19055,0x10200d),(19065,0x10300c),(19075,0x10300c),(19085,0x10300c),
(19095,0x10200c),(19105,0x10200c),(19115,0x10200c),(19125,0x10200c),
(19135,0x10200c),(19145,0x10200c),(19155,0x10200c),(19165,0x10200c),
(19175,0x10200c),(19185,0x10200c),(19195,0x10200c),(19205,0x10200c),
(19215,0x10200c),(19225,0x10200c),(19235,0x10200c),(19245,0x10200c),
(19255,0x10200c),(19265,0x10200c),(19275,0x10200c),(19285,0x10200b)] = true := by
  decide +kernel

private def c8_64 : run g8 8 4096 256 cl8 19295 [
(19295,0x10200b),(19305,0x10200b),(19315,0x10200b),(19325,0x10200b),
(19335,0x10200b),(19345,0x10200b),(19355,0x10200b),(19365,0x10200b),
(19375,0x10200b),(19385,0x10200b),(19395,0x10200b),(19405,0x10200b),
(19415,0x10200b),(19425,0x10200b),(19435,0x10200b),(19445,0x10200b),
(19455,0x10200b),(19465,0x10200b),(19475,0x10200b),(19485,0x10200b),
(19495,0x10100b),(19505,0x10100b),(19515,0x10100b),(19525,0x10200a),
(19535,0x10200a),(19545,0x10200a),(19555,0x10200a),(19565,0x10200a),
(19575,0x10200a),(19585,0x10200a),(19595,0x10200a),(19605,0x10200a),
(19615,0x10200a),(19625,0x10200a),(19635,0x10200a),(19645,0x10200a),
(19655,0x10200a),(19665,0x10200a),(19675,0x10200a),(19685,0x10200a),
(19695,0x10200a),(19705,0x10200a),(19715,0x10100a),(19725,0x10100a),
(19735,0x10100a),(19745,0x10100a),(19755,0x10100a),(19765,0x10100a),
(19775,0x10100a),(19785,0x10100a),(19795,0x100002009),(19805,0x100002009),
(19815,0x100002009),(19825,0x100002009),(19835,0x100002009),(19845,0x100002009),
(19855,0x100002009),(19865,0x100002009),(19875,0x100002009),(19885,0x100002009),
(19895,0x100002009),(19905,0x100002009),(19915,0x100002009),(19925,0x100002009)] = true := by
  decide +kernel

private def c8_65 : run g8 8 4096 256 cl8 19935 [
(19935,0x100002009),(19945,0x100002009),(19955,0x100002009),(19965,0x100001009),
(19975,0x100001009),(19985,0x100001009),(19995,0x100001009),(20005,0x100001009),
(20015,0x100001009),(20025,0x100001009),(20035,0x100001009),(20045,0x100001009),
(20055,0x100001009),(20065,0x100001009),(20075,0x100001009),(20085,0x100001009),
(20095,0x100002008),(20105,0x100002008),(20115,0x100002008),(20125,0x100002008),
(20135,0x100002008),(20145,0x100002008),(20155,0x100002008),(20165,0x100002008),
(20175,0x100002008),(20185,0x100002008),(20195,0x100002008),(20205,0x100002008),
(20215,0x100002008),(20225,0x100002008),(20235,0x1008),(20245,0x1008),
(20255,0x1008),(20265,0x1008),(20275,0x1008),(20285,0x1008),
(20295,0x1008),(20305,0x1008),(20315,0x1008),(20325,0x1008),
(20335,0x1008),(20345,0x1008),(20355,0x1008),(20365,0x1008),
(20375,0x1008),(20385,0x1008),(20395,0x1008),(20405,0x1008),
(20415,0x1008),(20425,0x1008),(20435,0x2007),(20445,0x2007),
(20455,0x2007),(20465,0x2007),(20475,0x2007),(20485,0x2007),
(20495,0x2007),(20505,0x2007),(20515,0x2007),(20525,0x2007),
(20535,0x2007),(20545,0x1007),(20555,0x1007),(20565,0x1007)] = true := by
  decide +kernel

private def c8_66 : run g8 8 4096 256 cl8 20575 [
(20575,0x1007),(20585,0x1007),(20595,0x1007),(20605,0x1007),
(20615,0x1007),(20625,0x1007),(20635,0x1007),(20645,0x1007),
(20655,0x1007),(20665,0x1007),(20675,0x1007),(20685,0x1007),
(20695,0x1007),(20705,0x1007),(20715,0x1007),(20725,0x1007),
(20735,0x1007),(20745,0x1007),(20755,0x1007),(20765,0x1007),
(20775,0x1007),(20785,0x1007),(20795,0x1007),(20805,0x1007),
(20815,0x1007),(20825,0x1007),(20835,0x2006),(20845,0x2006),
(20855,0x2006),(20865,0x2006),(20875,0x2006),(20885,0x2006),
(20895,0x1006),(20905,0x1006),(20915,0x1006),(20925,0x1006),
(20935,0x1006),(20945,0x1006),(20955,0x1006),(20965,0x1006),
(20975,0x1006),(20985,0x1006),(20995,0x1006),(21005,0x1006),
(21015,0x1006),(21025,0x1006),(21035,0x1006),(21045,0x1006),
(21055,0x1006),(21065,0x1006),(21075,0x1006),(21085,0x1006),
(21095,0x1006),(21105,0x1006),(21115,0x1006),(21125,0x1006),
(21135,0x1006),(21145,0x1006),(21155,0x1006),(21165,0x1006),
(21175,0x1006),(21185,0x1006),(21195,0x1006),(21205,0x1006)] = true := by
  decide +kernel

private def c8_67 : run g8 8 4096 256 cl8 21215 [
(21215,0x1006),(21225,0x1006),(21235,0x1006),(21245,0x1006),
(21255,0x1006),(21265,0x1006),(21275,0x1006),(21285,0x1006),
(21295,0x1005),(21305,0x1005),(21315,0x1005),(21325,0x1005),
(21335,0x1005),(21345,0x1005),(21355,0x1005),(21365,0x1005),
(21375,0x1005),(21385,0x1005),(21395,0x1005),(21405,0x1005),
(21415,0x1005),(21425,0x1005),(21435,0x1005),(21445,0x1005),
(21455,0x1005),(21465,0x1005),(21475,0x1005),(21485,0x1005),
(21495,0x1005),(21505,0x1005),(21515,0x1005),(21525,0x1005),
(21535,0x1005),(21545,0x1005),(21555,0x1005),(21565,0x1005),
(21575,0x1005),(21585,0x1005),(21595,0x1005),(21605,0x1005),
(21615,0x1005),(21625,0x1005),(21635,0x1005),(21645,0x1005),
(21655,0x1005),(21665,0x1005),(21675,0x1005),(21685,0x1005),
(21695,0x1005),(21705,0x1005),(21715,0x1005),(21725,0x1005),
(21735,0x1005),(21745,0x1005),(21755,0x1005),(21765,0x5),
(21775,0x5),(21785,0x5),(21795,0x5),(21805,0x5),
(21815,0x5),(21825,0x5),(21835,0x5),(21845,0x5)] = true := by
  decide +kernel

private def c8_68 : run g8 8 4096 256 cl8 21855 [
(21855,0x1004),(21865,0x1004),(21875,0x1004),(21885,0x1004),
(21895,0x1004),(21905,0x1004),(21915,0x1004),(21925,0x1004),
(21935,0x1004),(21945,0x1004),(21955,0x1004),(21965,0x1004),
(21975,0x1004),(21985,0x1004),(21995,0x1004),(22005,0x1004),
(22015,0x1004),(22025,0x1004),(22035,0x1004),(22045,0x1004),
(22055,0x1004),(22065,0x1004),(22075,0x1004),(22085,0x1004),
(22095,0x1004),(22105,0x1004),(22115,0x1004),(22125,0x1004),
(22135,0x1004),(22145,0x1004),(22155,0x1004),(22165,0x1004),
(22175,0x1004),(22185,0x1004),(22195,0x1004),(22205,0x1004),
(22215,0x1004),(22225,0x1004),(22235,0x1004),(22245,0x1004),
(22255,0x1004),(22265,0x1004),(22275,0x1004),(22285,0x1004),
(22295,0x1004),(22305,0x1004),(22315,0x1004),(22325,0x1004),
(22335,0x1004),(22345,0x4),(22355,0x4),(22365,0x4),
(22375,0x4),(22385,0x4),(22395,0x4),(22405,0x4),
(22415,0x4),(22425,0x4),(22435,0x4),(22445,0x4),
(22455,0x4),(22465,0x4),(22475,0x4),(22485,0x4)] = true := by
  decide +kernel

private def c8_69 : run g8 8 4096 256 cl8 22495 [
(22495,0x4),(22505,0x4),(22515,0x4),(22525,0x4),
(22535,0x4),(22545,0x4),(22555,0x4),(22565,0x1003),
(22575,0x1003),(22585,0x1003),(22595,0x1003),(22605,0x1003),
(22615,0x1003),(22625,0x1003),(22635,0x1003),(22645,0x1003),
(22655,0x1003),(22665,0x1003),(22675,0x1003),(22685,0x1003),
(22695,0x1003),(22705,0x1003),(22715,0x1003),(22725,0x1003),
(22735,0x1003),(22745,0x1003),(22755,0x1003),(22765,0x1003),
(22775,0x1003),(22785,0x1003),(22795,0x1003),(22805,0x1003),
(22815,0x1003),(22825,0x1003),(22835,0x1003),(22845,0x1003),
(22855,0x1003),(22865,0x1003),(22875,0x1003),(22885,0x1003),
(22895,0x1003),(22905,0x1003),(22915,0x1003),(22925,0x1003),
(22935,0x1003),(22945,0x1003),(22955,0x1003),(22965,0x1003),
(22975,0x1003),(22985,0x1003),(22995,0x1003),(23005,0x1003),
(23015,0x1003),(23025,0x1003),(23035,0x1003),(23045,0x1003),
(23055,0x1003),(23065,0x3),(23075,0x3),(23085,0x3),
(23095,0x3),(23105,0x3),(23115,0x3),(23125,0x3)] = true := by
  decide +kernel

private def c8_70 : run g8 8 4096 256 cl8 23135 [
(23135,0x3),(23145,0x3),(23155,0x3),(23165,0x3),
(23175,0x3),(23185,0x3),(23195,0x3),(23205,0x3),
(23215,0x3),(23225,0x3),(23235,0x3),(23245,0x3),
(23255,0x3),(23265,0x3),(23275,0x3),(23285,0x3),
(23295,0x3),(23305,0x3),(23315,0x3),(23325,0x3),
(23335,0x3),(23345,0x3),(23355,0x3),(23365,0x3),
(23375,0x3),(23385,0x3),(23395,0x3),(23405,0x3),
(23415,0x3),(23425,0x3),(23435,0x3),(23445,0x3),
(23455,0x3),(23465,0x3),(23475,0x3),(23485,0x3),
(23495,0x3),(23505,0x3),(23515,0x1002),(23525,0x1002),
(23535,0x1002),(23545,0x1002),(23555,0x1002),(23565,0x1002),
(23575,0x1002),(23585,0x1002),(23595,0x1002),(23605,0x1002),
(23615,0x1002),(23625,0x1002),(23635,0x1002),(23645,0x1002),
(23655,0x1002),(23665,0x1002),(23675,0x1002),(23685,0x1002),
(23695,0x1002),(23705,0x1002),(23715,0x1002),(23725,0x1002),
(23735,0x1002),(23745,0x1002),(23755,0x1002),(23765,0x1002)] = true := by
  decide +kernel

private def c8_71 : run g8 8 4096 256 cl8 23775 [
(23775,0x1002),(23785,0x1002),(23795,0x1002),(23805,0x1002),
(23815,0x1002),(23825,0x1002),(23835,0x1002),(23845,0x1002),
(23855,0x1002),(23865,0x1002),(23875,0x1002),(23885,0x1002),
(23895,0x1002),(23905,0x1002),(23915,0x1002),(23925,0x1002),
(23935,0x1002),(23945,0x1002),(23955,0x1002),(23965,0x1002),
(23975,0x1002),(23985,0x1002),(23995,0x1002),(24005,0x1002),
(24015,0x1002),(24025,0x1002),(24035,0x2),(24045,0x2),
(24055,0x2),(24065,0x2),(24075,0x2),(24085,0x2),
(24095,0x2),(24105,0x2),(24115,0x2),(24125,0x2),
(24135,0x2),(24145,0x2),(24155,0x2),(24165,0x2),
(24175,0x2),(24185,0x2),(24195,0x2),(24205,0x2),
(24215,0x2),(24225,0x2),(24235,0x2),(24245,0x2),
(24255,0x2),(24265,0x2),(24275,0x2),(24285,0x2),
(24295,0x2),(24305,0x2),(24315,0x2),(24325,0x2),
(24335,0x2),(24345,0x2),(24355,0x2),(24365,0x2),
(24375,0x2),(24385,0x2),(24395,0x2),(24405,0x2)] = true := by
  decide +kernel

private def c8_72 : run g8 8 4096 256 cl8 24415 [
(24415,0x2),(24425,0x2),(24435,0x2),(24445,0x2),
(24455,0x2),(24465,0x2),(24475,0x2),(24485,0x2),
(24495,0x2),(24505,0x2),(24515,0x2),(24525,0x2),
(24535,0x2),(24545,0x2),(24555,0x2),(24565,0x2),
(24575,0x2),(24585,0x2),(24595,0x2),(24605,0x2),
(24615,0x2),(24625,0x2),(24635,0x2),(24645,0x2),
(24655,0x2),(24665,0x2),(24675,0x2),(24685,0x2),
(24695,0x2),(24705,0x2),(24715,0x2),(24725,0x2),
(24735,0x2),(24745,0x2),(24755,0x2),(24765,0x2),
(24775,0x2),(24785,0x2),(24795,0x2),(24805,0x2),
(24815,0x2),(24825,0x2),(24835,0x2),(24845,0x2),
(24855,0x2),(24865,0x2),(24875,0x2),(24885,0x2),
(24895,0x2),(24905,0x2),(24915,0x1001),(24925,0x1001),
(24935,0x1001),(24945,0x1001),(24955,0x1001),(24965,0x1001),
(24975,0x1001),(24985,0x1001),(24995,0x1001),(25005,0x1001),
(25015,0x1001),(25025,0x1001),(25035,0x1001),(25045,0x1001)] = true := by
  decide +kernel

private def c8_73 : run g8 8 4096 256 cl8 25055 [
(25055,0x1001),(25065,0x1001),(25075,0x1001),(25085,0x1001),
(25095,0x1001),(25105,0x1001),(25115,0x1001),(25125,0x1001),
(25135,0x1001),(25145,0x1001),(25155,0x1001),(25165,0x1001),
(25175,0x1001),(25185,0x1001),(25195,0x1001),(25205,0x1001),
(25215,0x1001),(25225,0x1001),(25235,0x1001),(25245,0x1001),
(25255,0x1001),(25265,0x1001),(25275,0x1001),(25285,0x1001),
(25295,0x1001),(25305,0x1001),(25315,0x1001),(25325,0x1001),
(25335,0x1001),(25345,0x1001),(25355,0x1001),(25365,0x1001),
(25375,0x1001),(25385,0x1001),(25395,0x1001),(25405,0x1001),
(25415,0x1001),(25425,0x1001),(25435,0x1001),(25445,0x1001),
(25455,0x1001),(25465,0x1),(25475,0x1),(25485,0x1),
(25495,0x1),(25505,0x1),(25515,0x1),(25525,0x1),
(25535,0x1),(25545,0x1),(25555,0x1),(25565,0x1),
(25575,0x1),(25585,0x1),(25595,0x1),(25605,0x1),
(25615,0x1),(25625,0x1),(25635,0x1),(25645,0x1),
(25655,0x1),(25665,0x1),(25675,0x1),(25685,0x1)] = true := by
  decide +kernel

private def c8_74 : run g8 8 4096 256 cl8 25695 [
(25695,0x1),(25705,0x1),(25715,0x1),(25725,0x1),
(25735,0x1),(25745,0x1),(25755,0x1),(25765,0x1),
(25775,0x1),(25785,0x1),(25795,0x1),(25805,0x1),
(25815,0x1),(25825,0x1),(25835,0x1),(25845,0x1),
(25855,0x1),(25865,0x1),(25875,0x1),(25885,0x1),
(25895,0x1),(25905,0x1),(25915,0x1),(25925,0x1),
(25935,0x1),(25945,0x1),(25955,0x1),(25965,0x1),
(25975,0x1),(25985,0x1),(25995,0x1),(26005,0x1),
(26015,0x1),(26025,0x1),(26035,0x1),(26045,0x1),
(26055,0x1),(26065,0x1),(26075,0x1),(26085,0x1),
(26095,0x1),(26105,0x1),(26115,0x1),(26125,0x1),
(26135,0x1),(26145,0x1),(26155,0x1),(26165,0x1),
(26175,0x1),(26185,0x1),(26195,0x1),(26205,0x1),
(26215,0x1),(26225,0x1),(26235,0x1),(26245,0x1),
(26255,0x1),(26265,0x1),(26275,0x1),(26285,0x1),
(26295,0x1),(26305,0x1),(26315,0x1),(26325,0x1)] = true := by
  decide +kernel

private def c8_75 : run g8 8 4096 256 cl8 26335 [
(26335,0x1),(26345,0x1),(26355,0x1),(26365,0x1),
(26375,0x1),(26385,0x1),(26395,0x1),(26405,0x1),
(26415,0x1),(26425,0x1),(26435,0x1),(26445,0x1),
(26455,0x1),(26465,0x1),(26475,0x1),(26485,0x1),
(26495,0x1),(26505,0x1),(26515,0x1),(26525,0x1),
(26535,0x1),(26545,0x1),(26555,0x1),(26565,0x1),
(26575,0x1),(26585,0x1),(26595,0x1),(26605,0x1),
(26615,0x1),(26625,0x1),(26635,0x1),(26645,0x1),
(26655,0x1),(26665,0x1),(26675,0x1),(26685,0x1),
(26695,0x1),(26705,0x1),(26715,0x1),(26725,0x1),
(26735,0x1),(26745,0x1),(26755,0x1),(26765,0x1),
(26775,0x1),(26785,0x1),(26795,0x1),(26805,0x1),
(26815,0x1),(26825,0x1),(26835,0x1),(26845,0x1),
(26855,0x1),(26865,0x1),(26875,0x1),(26885,0x1),
(26895,0x1),(26905,0x1),(26915,0x1),(26925,0x1),
(26935,0x1),(26945,0x1),(26955,0x1),(26965,0x1)] = true := by
  decide +kernel

private def c8_76 : run g8 8 4096 256 cl8 26975 [
(26975,0x1),(26985,0x1),(26995,0x1),(27005,0x1),
(27015,0x1),(27025,0x1),(27035,0x1),(27045,0x1),
(27055,0x1),(27065,0x1),(27075,0x1),(27085,0x1),
(27095,0x1),(27105,0x1),(27115,0x1),(27125,0x1),
(27135,0x1),(27145,0x1),(27155,0x1),(27165,0x1),
(27175,0x1),(27185,0x1),(27195,0x1),(27205,0x1),
(27215,0x1),(27225,0x1),(27235,0x1),(27245,0x1),
(27255,0x1),(27265,0x1),(27275,0x1),(27285,0x1),
(27295,0x1),(27305,0x1),(27315,0x1),(27325,0x1),
(27335,0x1),(27345,0x1),(27355,0x1),(27365,0x1),
(27375,0x1),(27385,0x1),(27395,0x1),(27405,0x1),
(27415,0x1),(27425,0x1),(27435,0x1),(27445,0x1),
(27455,0x1),(27465,0x1),(27475,0x1),(27485,0x1),
(27495,0x1),(27505,0x1000),(27515,0x1000),(27525,0x1000),
(27535,0x1000),(27545,0x1000),(27555,0x1000),(27565,0x1000),
(27575,0x1000),(27585,0x1000),(27595,0x1000),(27605,0x1000)] = true := by
  decide +kernel

private def c8_77 : run g8 8 4096 256 cl8 27615 [
(27615,0x1000),(27625,0x1000),(27635,0x1000),(27645,0x1000),
(27655,0x1000),(27665,0x1000),(27675,0x1000),(27685,0x1000),
(27695,0x1000),(27705,0x1000),(27715,0x1000),(27725,0x1000),
(27735,0x1000),(27745,0x1000),(27755,0x1000),(27765,0x1000),
(27775,0x1000),(27785,0x1000),(27795,0x1000),(27805,0x1000),
(27815,0x1000),(27825,0x1000),(27835,0x1000),(27845,0x1000),
(27855,0x1000),(27865,0x1000),(27875,0x1000),(27885,0x1000),
(27895,0x1000),(27905,0x1000),(27915,0x1000),(27925,0x1000),
(27935,0x1000),(27945,0x1000),(27955,0x1000),(27965,0x1000),
(27975,0x1000),(27985,0x1000),(27995,0x1000),(28005,0x1000),
(28015,0x1000),(28025,0x1000),(28035,0x1000),(28045,0x1000),
(28055,0x1000),(28065,0x1000),(28075,0x1000),(28085,0x1000),
(28095,0x1000),(28105,0x1000),(28115,0x1000),(28125,0x0),
(28135,0x0),(28145,0x0),(28155,0x0),(28165,0x0),
(28175,0x0),(28185,0x0),(28195,0x0),(28205,0x0),
(28215,0x0),(28225,0x0),(28235,0x0),(28245,0x0)] = true := by
  decide +kernel

private def c8_78 : run g8 8 4096 256 cl8 28255 [
(28255,0x0),(28265,0x0),(28275,0x0),(28285,0x0),
(28295,0x0),(28305,0x0),(28315,0x0),(28325,0x0),
(28335,0x0),(28345,0x0),(28355,0x0),(28365,0x0),
(28375,0x0),(28385,0x0),(28395,0x0),(28405,0x0),
(28415,0x0),(28425,0x0),(28435,0x0),(28445,0x0),
(28455,0x0),(28465,0x0),(28475,0x0),(28485,0x0),
(28495,0x0),(28505,0x0),(28515,0x0),(28525,0x0),
(28535,0x0),(28545,0x0),(28555,0x0),(28565,0x0),
(28575,0x0),(28585,0x0),(28595,0x0),(28605,0x0),
(28615,0x0),(28625,0x0),(28635,0x0),(28645,0x0),
(28655,0x0),(28665,0x0),(28675,0x0),(28685,0x0),
(28695,0x0),(28705,0x0),(28715,0x0),(28725,0x0),
(28735,0x0),(28745,0x0),(28755,0x0),(28765,0x0),
(28775,0x0),(28785,0x0),(28795,0x0),(28805,0x0),
(28815,0x0),(28825,0x0),(28835,0x0),(28845,0x0),
(28855,0x0),(28865,0x0),(28875,0x0),(28885,0x0)] = true := by
  decide +kernel

private def c8_79 : run g8 8 4096 256 cl8 28895 [
(28895,0x0),(28905,0x0),(28915,0x0),(28925,0x0),
(28935,0x0),(28945,0x0),(28955,0x0),(28965,0x0),
(28975,0x0),(28985,0x0),(28995,0x0),(29005,0x0),
(29015,0x0),(29025,0x0),(29035,0x0),(29045,0x0),
(29055,0x0),(29065,0x0),(29075,0x0),(29085,0x0),
(29095,0x0),(29105,0x0),(29115,0x0),(29125,0x0),
(29135,0x0),(29145,0x0),(29155,0x0),(29165,0x0),
(29175,0x0),(29185,0x0),(29195,0x0),(29205,0x0),
(29215,0x0),(29225,0x0),(29235,0x0),(29245,0x0),
(29255,0x0),(29265,0x0),(29275,0x0),(29285,0x0),
(29295,0x0),(29305,0x0),(29315,0x0),(29325,0x0),
(29335,0x0),(29345,0x0),(29355,0x0),(29365,0x0),
(29375,0x0),(29385,0x0),(29395,0x0),(29405,0x0),
(29415,0x0),(29425,0x0),(29435,0x0),(29445,0x0),
(29455,0x0),(29465,0x0),(29475,0x0),(29485,0x0),
(29495,0x0),(29505,0x0),(29515,0x0),(29525,0x0)] = true := by
  decide +kernel

private def c8_80 : run g8 8 4096 256 cl8 29535 [
(29535,0x0),(29545,0x0),(29555,0x0),(29565,0x0),
(29575,0x0),(29585,0x0)] = true := by
  decide +kernel

private theorem q8_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 1575) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 735 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 315 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 25 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c8_0 hk
      · rcases Nat.lt_or_ge d 175 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 25 + 10 * k := ⟨(d - 25) / 10, by omega, by omega⟩
          exact run_sound _ 25 k c8_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 175 + 10 * k := ⟨(d - 175) / 10, by omega, by omega⟩
          exact run_sound _ 175 k c8_2 hk
    · rcases Nat.lt_or_ge d 455 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 315 + 10 * k := ⟨(d - 315) / 10, by omega, by omega⟩
        exact run_sound _ 315 k c8_3 hk
      · rcases Nat.lt_or_ge d 595 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 455 + 10 * k := ⟨(d - 455) / 10, by omega, by omega⟩
          exact run_sound _ 455 k c8_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 595 + 10 * k := ⟨(d - 595) / 10, by omega, by omega⟩
          exact run_sound _ 595 k c8_5 hk
  · rcases Nat.lt_or_ge d 1155 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 875 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 735 + 10 * k := ⟨(d - 735) / 10, by omega, by omega⟩
        exact run_sound _ 735 k c8_6 hk
      · rcases Nat.lt_or_ge d 1015 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 875 + 10 * k := ⟨(d - 875) / 10, by omega, by omega⟩
          exact run_sound _ 875 k c8_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1015 + 10 * k := ⟨(d - 1015) / 10, by omega, by omega⟩
          exact run_sound _ 1015 k c8_8 hk
    · rcases Nat.lt_or_ge d 1295 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1155 + 10 * k := ⟨(d - 1155) / 10, by omega, by omega⟩
        exact run_sound _ 1155 k c8_9 hk
      · rcases Nat.lt_or_ge d 1435 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1295 + 10 * k := ⟨(d - 1295) / 10, by omega, by omega⟩
          exact run_sound _ 1295 k c8_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1435 + 10 * k := ⟨(d - 1435) / 10, by omega, by omega⟩
          exact run_sound _ 1435 k c8_11 hk

private theorem q8_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 1575 ≤ d) (hd : d < 3315) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 2415 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 1995 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 1715 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1575 + 10 * k := ⟨(d - 1575) / 10, by omega, by omega⟩
        exact run_sound _ 1575 k c8_12 hk
      · rcases Nat.lt_or_ge d 1855 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1715 + 10 * k := ⟨(d - 1715) / 10, by omega, by omega⟩
          exact run_sound _ 1715 k c8_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1855 + 10 * k := ⟨(d - 1855) / 10, by omega, by omega⟩
          exact run_sound _ 1855 k c8_14 hk
    · rcases Nat.lt_or_ge d 2135 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 1995 + 10 * k := ⟨(d - 1995) / 10, by omega, by omega⟩
        exact run_sound _ 1995 k c8_15 hk
      · rcases Nat.lt_or_ge d 2275 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 2135 + 10 * k := ⟨(d - 2135) / 10, by omega, by omega⟩
          exact run_sound _ 2135 k c8_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 2275 + 10 * k := ⟨(d - 2275) / 10, by omega, by omega⟩
          exact run_sound _ 2275 k c8_17 hk
  · rcases Nat.lt_or_ge d 2865 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 2565 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 2415 + 10 * k := ⟨(d - 2415) / 10, by omega, by omega⟩
        exact run_sound _ 2415 k c8_18 hk
      · rcases Nat.lt_or_ge d 2715 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 2565 + 10 * k := ⟨(d - 2565) / 10, by omega, by omega⟩
          exact run_sound _ 2565 k c8_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 2715 + 10 * k := ⟨(d - 2715) / 10, by omega, by omega⟩
          exact run_sound _ 2715 k c8_20 hk
    · rcases Nat.lt_or_ge d 3015 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 2865 + 10 * k := ⟨(d - 2865) / 10, by omega, by omega⟩
        exact run_sound _ 2865 k c8_21 hk
      · rcases Nat.lt_or_ge d 3165 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 3015 + 10 * k := ⟨(d - 3015) / 10, by omega, by omega⟩
          exact run_sound _ 3015 k c8_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 3165 + 10 * k := ⟨(d - 3165) / 10, by omega, by omega⟩
          exact run_sound _ 3165 k c8_23 hk

private theorem q8_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3315 ≤ d) (hd : d < 5395) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 4285 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 3785 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 3465 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 3315 + 10 * k := ⟨(d - 3315) / 10, by omega, by omega⟩
        exact run_sound _ 3315 k c8_24 hk
      · rcases Nat.lt_or_ge d 3625 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 3465 + 10 * k := ⟨(d - 3465) / 10, by omega, by omega⟩
          exact run_sound _ 3465 k c8_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 3625 + 10 * k := ⟨(d - 3625) / 10, by omega, by omega⟩
          exact run_sound _ 3625 k c8_26 hk
    · rcases Nat.lt_or_ge d 3945 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 3785 + 10 * k := ⟨(d - 3785) / 10, by omega, by omega⟩
        exact run_sound _ 3785 k c8_27 hk
      · rcases Nat.lt_or_ge d 4115 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 3945 + 10 * k := ⟨(d - 3945) / 10, by omega, by omega⟩
          exact run_sound _ 3945 k c8_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 4115 + 10 * k := ⟨(d - 4115) / 10, by omega, by omega⟩
          exact run_sound _ 4115 k c8_29 hk
  · rcases Nat.lt_or_ge d 4815 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 4455 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 4285 + 10 * k := ⟨(d - 4285) / 10, by omega, by omega⟩
        exact run_sound _ 4285 k c8_30 hk
      · rcases Nat.lt_or_ge d 4635 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 4455 + 10 * k := ⟨(d - 4455) / 10, by omega, by omega⟩
          exact run_sound _ 4455 k c8_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 4635 + 10 * k := ⟨(d - 4635) / 10, by omega, by omega⟩
          exact run_sound _ 4635 k c8_32 hk
    · rcases Nat.lt_or_ge d 5005 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 4815 + 10 * k := ⟨(d - 4815) / 10, by omega, by omega⟩
        exact run_sound _ 4815 k c8_33 hk
      · rcases Nat.lt_or_ge d 5195 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 5005 + 10 * k := ⟨(d - 5005) / 10, by omega, by omega⟩
          exact run_sound _ 5005 k c8_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 5195 + 10 * k := ⟨(d - 5195) / 10, by omega, by omega⟩
          exact run_sound _ 5195 k c8_35 hk

private theorem q8_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5395 ≤ d) (hd : d < 9085) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 6835 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 6055 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 5605 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 5395 + 10 * k := ⟨(d - 5395) / 10, by omega, by omega⟩
        exact run_sound _ 5395 k c8_36 hk
      · rcases Nat.lt_or_ge d 5825 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 5605 + 10 * k := ⟨(d - 5605) / 10, by omega, by omega⟩
          exact run_sound _ 5605 k c8_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 5825 + 10 * k := ⟨(d - 5825) / 10, by omega, by omega⟩
          exact run_sound _ 5825 k c8_38 hk
    · rcases Nat.lt_or_ge d 6295 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 6055 + 10 * k := ⟨(d - 6055) / 10, by omega, by omega⟩
        exact run_sound _ 6055 k c8_39 hk
      · rcases Nat.lt_or_ge d 6555 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 6295 + 10 * k := ⟨(d - 6295) / 10, by omega, by omega⟩
          exact run_sound _ 6295 k c8_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 28 ∧ d = 6555 + 10 * k := ⟨(d - 6555) / 10, by omega, by omega⟩
          exact run_sound _ 6555 k c8_41 hk
  · rcases Nat.lt_or_ge d 7745 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 7135 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 6835 + 10 * k := ⟨(d - 6835) / 10, by omega, by omega⟩
        exact run_sound _ 6835 k c8_42 hk
      · rcases Nat.lt_or_ge d 7455 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 32 ∧ d = 7135 + 10 * k := ⟨(d - 7135) / 10, by omega, by omega⟩
          exact run_sound _ 7135 k c8_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 29 ∧ d = 7455 + 10 * k := ⟨(d - 7455) / 10, by omega, by omega⟩
          exact run_sound _ 7455 k c8_44 hk
    · rcases Nat.lt_or_ge d 8135 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 39 ∧ d = 7745 + 10 * k := ⟨(d - 7745) / 10, by omega, by omega⟩
        exact run_sound _ 7745 k c8_45 hk
      · rcases Nat.lt_or_ge d 8575 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 44 ∧ d = 8135 + 10 * k := ⟨(d - 8135) / 10, by omega, by omega⟩
          exact run_sound _ 8135 k c8_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 51 ∧ d = 8575 + 10 * k := ⟨(d - 8575) / 10, by omega, by omega⟩
          exact run_sound _ 8575 k c8_47 hk

private theorem q8_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 9085 ≤ d) (hd : d < 16735) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 12895 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 10975 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 9695 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 61 ∧ d = 9085 + 10 * k := ⟨(d - 9085) / 10, by omega, by omega⟩
        exact run_sound _ 9085 k c8_48 hk
      · rcases Nat.lt_or_ge d 10335 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 9695 + 10 * k := ⟨(d - 9695) / 10, by omega, by omega⟩
          exact run_sound _ 9695 k c8_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 10335 + 10 * k := ⟨(d - 10335) / 10, by omega, by omega⟩
          exact run_sound _ 10335 k c8_50 hk
    · rcases Nat.lt_or_ge d 11615 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 10975 + 10 * k := ⟨(d - 10975) / 10, by omega, by omega⟩
        exact run_sound _ 10975 k c8_51 hk
      · rcases Nat.lt_or_ge d 12255 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 11615 + 10 * k := ⟨(d - 11615) / 10, by omega, by omega⟩
          exact run_sound _ 11615 k c8_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 12255 + 10 * k := ⟨(d - 12255) / 10, by omega, by omega⟩
          exact run_sound _ 12255 k c8_53 hk
  · rcases Nat.lt_or_ge d 14815 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 13535 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 12895 + 10 * k := ⟨(d - 12895) / 10, by omega, by omega⟩
        exact run_sound _ 12895 k c8_54 hk
      · rcases Nat.lt_or_ge d 14175 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 13535 + 10 * k := ⟨(d - 13535) / 10, by omega, by omega⟩
          exact run_sound _ 13535 k c8_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 14175 + 10 * k := ⟨(d - 14175) / 10, by omega, by omega⟩
          exact run_sound _ 14175 k c8_56 hk
    · rcases Nat.lt_or_ge d 15455 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 14815 + 10 * k := ⟨(d - 14815) / 10, by omega, by omega⟩
        exact run_sound _ 14815 k c8_57 hk
      · rcases Nat.lt_or_ge d 16095 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 15455 + 10 * k := ⟨(d - 15455) / 10, by omega, by omega⟩
          exact run_sound _ 15455 k c8_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 16095 + 10 * k := ⟨(d - 16095) / 10, by omega, by omega⟩
          exact run_sound _ 16095 k c8_59 hk

private theorem q8_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 16735 ≤ d) (hd : d < 24415) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 20575 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 18655 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 17375 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 16735 + 10 * k := ⟨(d - 16735) / 10, by omega, by omega⟩
        exact run_sound _ 16735 k c8_60 hk
      · rcases Nat.lt_or_ge d 18015 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 17375 + 10 * k := ⟨(d - 17375) / 10, by omega, by omega⟩
          exact run_sound _ 17375 k c8_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 18015 + 10 * k := ⟨(d - 18015) / 10, by omega, by omega⟩
          exact run_sound _ 18015 k c8_62 hk
    · rcases Nat.lt_or_ge d 19295 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 18655 + 10 * k := ⟨(d - 18655) / 10, by omega, by omega⟩
        exact run_sound _ 18655 k c8_63 hk
      · rcases Nat.lt_or_ge d 19935 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 19295 + 10 * k := ⟨(d - 19295) / 10, by omega, by omega⟩
          exact run_sound _ 19295 k c8_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 19935 + 10 * k := ⟨(d - 19935) / 10, by omega, by omega⟩
          exact run_sound _ 19935 k c8_65 hk
  · rcases Nat.lt_or_ge d 22495 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 21215 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 20575 + 10 * k := ⟨(d - 20575) / 10, by omega, by omega⟩
        exact run_sound _ 20575 k c8_66 hk
      · rcases Nat.lt_or_ge d 21855 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 21215 + 10 * k := ⟨(d - 21215) / 10, by omega, by omega⟩
          exact run_sound _ 21215 k c8_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 21855 + 10 * k := ⟨(d - 21855) / 10, by omega, by omega⟩
          exact run_sound _ 21855 k c8_68 hk
    · rcases Nat.lt_or_ge d 23135 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 22495 + 10 * k := ⟨(d - 22495) / 10, by omega, by omega⟩
        exact run_sound _ 22495 k c8_69 hk
      · rcases Nat.lt_or_ge d 23775 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 23135 + 10 * k := ⟨(d - 23135) / 10, by omega, by omega⟩
          exact run_sound _ 23135 k c8_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 23775 + 10 * k := ⟨(d - 23775) / 10, by omega, by omega⟩
          exact run_sound _ 23775 k c8_71 hk

private theorem q8_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 24415 ≤ d) (hd : d < 29595) :
    ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
  rcases Nat.lt_or_ge d 26975 with hx72_81 | hx72_81
  · rcases Nat.lt_or_ge d 25695 with hx72_76 | hx72_76
    · rcases Nat.lt_or_ge d 25055 with hx72_74 | hx72_74
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 24415 + 10 * k := ⟨(d - 24415) / 10, by omega, by omega⟩
        exact run_sound _ 24415 k c8_72 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 25055 + 10 * k := ⟨(d - 25055) / 10, by omega, by omega⟩
        exact run_sound _ 25055 k c8_73 hk
    · rcases Nat.lt_or_ge d 26335 with hx74_76 | hx74_76
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 25695 + 10 * k := ⟨(d - 25695) / 10, by omega, by omega⟩
        exact run_sound _ 25695 k c8_74 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 26335 + 10 * k := ⟨(d - 26335) / 10, by omega, by omega⟩
        exact run_sound _ 26335 k c8_75 hk
  · rcases Nat.lt_or_ge d 28255 with hx76_81 | hx76_81
    · rcases Nat.lt_or_ge d 27615 with hx76_78 | hx76_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 26975 + 10 * k := ⟨(d - 26975) / 10, by omega, by omega⟩
        exact run_sound _ 26975 k c8_76 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 27615 + 10 * k := ⟨(d - 27615) / 10, by omega, by omega⟩
        exact run_sound _ 27615 k c8_77 hk
    · rcases Nat.lt_or_ge d 28895 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 28255 + 10 * k := ⟨(d - 28255) / 10, by omega, by omega⟩
        exact run_sound _ 28255 k c8_78 hk
      · rcases Nat.lt_or_ge d 29535 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 28895 + 10 * k := ⟨(d - 28895) / 10, by omega, by omega⟩
          exact run_sound _ 28895 k c8_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 29535 + 10 * k := ⟨(d - 29535) / 10, by omega, by omega⟩
          exact run_sound _ 29535 k c8_80 hk

theorem r8 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((8 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 8 a d) (h2 : pr 8 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 8 a d) := by
  have hd : d < 29595 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g8 d) 8 S T d cl8 w = true := by
    rcases Nat.lt_or_ge d 5395 with hx0_7 | hx0_7
    · rcases Nat.lt_or_ge d 1575 with hx0_3 | hx0_3
      · exact q8_0 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 3315 with hx1_3 | hx1_3
        · exact q8_1 hd10 (by omega) (by omega)
        · exact q8_2 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 16735 with hx3_7 | hx3_7
      · rcases Nat.lt_or_ge d 9085 with hx3_5 | hx3_5
        · exact q8_3 hd10 (by omega) (by omega)
        · exact q8_4 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 24415 with hx5_7 | hx5_7
        · exact q8_5 hd10 (by omega) (by omega)
        · exact q8_6 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e8 cov8 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g9 (d a : ℕ) : ℕ := ((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))

theorem e9 (d a : ℕ) : g9 d a = pr 9 a d := by
  change _ = (((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl9 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov9 : Cov 9 32 3 cl9 := by
  unfold Cov cl9
  decide +kernel

private def c9_0 : run g9 9 4096 256 cl9 5 [
(5,0x17c0017c0017c0017c0017c0017c0017c0017c0017c0017c0017c0017c),(15,0xdd400dd400dd400dd400dd400dd400dd400dd400dd400dd400dd400dd4)] = true := by
  decide +kernel

private def c9_1 : run g9 9 65536 4096 cl9 25 [
(25,0x3c114c04c10bd06a0ffc0b20ec604d167406215bc08814c20e713310631d1d07f1c2f0b01aed12a18e7),(35,0x3c112404c10960690fd50b30e9e04d164c0621594088149b0e6130a0641cf507f1c070b01ac512a18bf),(45,0x3c10fd04b106f06a0fad0b30e7704d1625062156d08814730e712e20641ccd07e1be00af1a9e12b1897),(55,0x3b10d604c10470690f860b20e5004d15fd0621545088144c0e712bb0631ca607f1bb80b01a7612a1870),
(65,0x3b10af04c10200690f5f0b20e2904d15d6062151e08814250e612940641c7e07e1b910af1a4f12b1848),(75,0x3b108804c0ff90690f380b30e0204d15af06214f708713fe0e7126c0631c5707f1b690b01a2712a1821),(85,0x3b106104c0fd20690f120b30ddb04d158806214d008813d60e712450631c3007f1b420b01a0012a17fa),(95,0x3c103a04b0fac0690eeb0b20db504d156106214a908713b00e6121f0631c0907e1b1b0af19d912a17d3),
(105,0x3b101404c0f850690ec50b20d8f04d153a062148208813890e711f80641be107e1af40af19b212a17ac),(115,0x3c0fed04c0f5f0690e9e0b30d6804d1513062145b08813620e711d10641bba07e1acd0af198b12a1785),(125,0x3b0fc704b0f390690e780b30d4204d14ec0611435087133c0e711ab0641b9307e1aa60af196412a175e),(135,0x3b0fa104b0f130690e520b20d1d04d14c6062140e08813150e611850631b6d07e1a7f0b0193d12a1738),
(145,0x3b0f7b04b0eed0680e2d0b20cf704c14a006213e808812ef0e6115f0631b4607f1a580af191712a1711),(155,0x3c0f5504c0ec70690e070b20cd204d147906113c208712c90e611390631b1f07e1a320af18f012916eb),(165,0x3c0f2f04b0ea20690de10b20cac04d1453061139c08712a30e611130631af907e1a0b0af18ca12a16c4),(175,0x3b0f0a04c0e7c0690dbc0b20c8704d142d0611376087127d0e610ed0631ad207e19e50af18a312a169e),
(185,0x3b0ee504b0e570690d970b20c6204d1407061135008812570e610c70631aac07e19bf0af187d12a1678),(195,0x3c0ebf04b0e320690d720b10c3e04d13e1061132a08812310e610a20641a8507e19980af18571291652),(205,0x3c0e9a04b0e0d0690d4d0b10c1904c13bc0621304087120c0e5107d0631a5f07e19720af1831129162c),(215,0x3b0e7604b0de80680d290b10bf504d139606112df08711e70e610570631a3907e194c0af180b1291606),
(225,0x3b0e5104b0dc40680d040b10bd104d137006212b908711c10e610320631a1307e19260af17e512a15e0),(235,0x3b0e2c04b0d9f0680ce00b00bad04d134b0611294087119c0e6100d06319ed07e19000af17bf12915bb),(245,0x3b0e0804b0d7b0680cbc0b00b8904c1326061126f08711770e50fe906319c707e18da0af17991291595)] = true := by
  decide +kernel

private def c9_2 : run g9 9 65536 4096 cl9 255 [
(255,0x3b0de304a0d570680c980b00b6504c1301061124a08711520e50fc406319a107d18b50ae17741291570),(265,0x3b0dbf04a0d330680c740b00b4204c12dc0611225087112d0e40fa0063197c07e188f0af174e129154a),(275,0x3b0d9b04a0d0f0680c500b00b1e04c12b7061120008611090e50f7b063195607e18690ae17291291525),(285,0x3b0d7704b0ceb0670c2d0b00afb04c129206211db08710e40e40f57063193007e18440af17031291500),
(295,0x3b0d5404b0cc70680c090b00ad804d126d06111b708610c00e40f33063190b07d181f0af16de12914db),(305,0x3b0d3004b0ca40680be60b00ab504c12490611192087109b0e40f0f06318e607e17f90af16b912914b6),(315,0x3a0d0d04a0c810670bc30af0a9304d1224061116e08710770e40eeb06318c007e17d40ae16941291491),(325,0x3a0cea04a0c5e0670ba00af0a7004c1200061114a08710530e40ec7063189b07e17af0ae166f128146d),
(335,0x3b0cc604a0c3b0670b7e0af0a4e04c11dc0611126087102f0e30ea4063187607e178a0ae164a1281448),(345,0x3a0ca404a0c180670b5b0ae0a2c04c11b80601102086100c0e40e80063185107e17650ae16261271424),(355,0x3a0c8104a0bf50660b390ae0a0a04c119406110de0860fe80e30e5d063182c07e17400ae160112813ff),(365,0x3a0c5e04a0bd30670b160ae09e804c117006110ba0860fc40e30e3a063180707d171c0ae15dc12713db),
(375,0x3a0c3c0490bb10670af40ad09c704c114c06010970860fa10e30e1706217e307d16f70ae15b812713b7),(385,0x3a0c1904a0b8e0660ad30ae09a504c112806110730850f7e0e20df406317be07d16d30ad15941271393),(395,0x3a0bf704a0b6c0660ab10ad098404c110506010500850f5b0e20dd1062179a07d16ae0ae156f127136f),(405,0x3a0bd50490b4b0660a8f0ad096304c10e1060102d0850f380e30dae063177507d168a0ae154b127134b),
(415,0x3a0bb30490b290660a6e0ac094304c10be06110090850f150e20d8c062175107d16660ae15271271327),(425,0x3a0b9104a0b070650a4d0ac092204c109b0600fe60850ef20e10d6a063172c07d16410ad15031261304),(435,0x3a0b700490ae60650a2c0ac090104c107805f0fc40850ecf0e20d47063170807d161d0ad14df12612e0),(445,0x390b4f0490ac50650a0b0ab08e104c10550600fa10850ead0e10d2506316e407d15f90ae14bb12512bd),
(455,0x3a0b2d0490aa406509ea0ab08c104c10320600f7e0850e8a0e10d0306216c007c15d60ad14981261299),(465,0x3a0b0c0490a8306509ca0ab08a104c100f05f0f5c0850e680e00ce2063169c07c15b20ad14741261276),(475,0x3a0aeb0490a6206509a90a9088204b0fed0600f390840e460e00cc0063167807d158e0ad14511251253)] = true := by
  decide +kernel

private def c9_3 : run g9 9 65536 4096 cl9 485 [
(485,0x3a0aca0480a4206509890aa086204c0fca05f0f170840e240e00c9e062165507c156b0ad142d1251230),(495,0x390aaa0490a2106409690a9084304b0fa805f0ef50840e020e00c7d062163107c15470ad140a125120d),(505,0x390a890490a0106409490a8082404b0f8605f0ed30840de00df0c5c062160e07c15240ac13e712511ea),(515,0x390a6904809e1064092a0a8080504b0f6405f0eb10840dbf0df0c3b06215ea07d15000ac13c412411c8),
(525,0x390a4904809c1064090a0a807e604b0f4205f0e8f0840d9d0df0c1a06215c707c14dd0ac13a112411a5),(535,0x390a2904709a206308eb0a807c704b0f2005f0e6d0830d7c0de0bf906215a307c14ba0ac137e1231183),(545,0x390a09048098206308cc0a707a904b0efe05f0e4c0830d5b0de0bd8062158007c14970ac135b1241160),(555,0x3909e9047096306308ad0a6078b04a0edd05f0e2a0830d3a0de0bb8062155d07c14740ac1338123113e),
(565,0x3809ca0480943063088e0a6076d04b0ebb05f0e090830d190de0b97062153a07c14510ab1316123111c),(575,0x3809ab0480924063086f0a5074f04a0e9a05e0de80830cf80dd0b77062151707c142e0ac12f312210fa),(585,0x39098b048090506208510a5073104b0e7805e0dc70830cd70dd0b5706214f407b140c0ab12d112210d8),(595,0x38096c04708e706208330a4071404b0e5705e0da60830cb60dc0b3706114d207c13e90ab12af12210b6),
(605,0x38094d04708c806108150a406f704a0e3605e0d850820c960dc0b1706114af07b13c70ac128c1221094),(615,0x38092f04608aa06107f70a306da04a0e1505e0d650820c760db0af8062148c07c13a40ab126a1211073),(625,0x380910046088c06107d90a306bd04a0df505e0d440810c560db0ad8061146a07b13820ab12481211051),(635,0x3708f2046086e06107bb0a306a004a0dd405d0d240820c350db0ab9061144807b13600ab12261211030),
(645,0x3708d40460850061079e0a2068404a0db305e0d030810c160da0a9a061142507b133e0aa1205121100e),(655,0x3708b6046083206007810a1066804a0d9305e0ce30810bf60d90a7b061140307b131c0aa11e31210fed),(665,0x370898046081406007640a0064c0490d7305d0cc30810bd60d90a5c06113e107b12fa0aa11c11200fcc),(675,0x37087a04607f706007470a0063004a0d5205d0ca30800bb70d90a3d06113bf07b12d80aa11a01200fab),
(685,0x37085c04507da060072a0a0061404a0d3205d0c830810b970d90a1e061139d07b12b60aa117e1200f8a),(695,0x37083f04507bd05f070e09f05f904a0d1205d0c640800b780d80a00061137b07a12950aa115d11f0f6a),(705,0x36082204507a005f06f209e05de0490cf305d0c440800b590d809e1060135a07b12730a9113c11f0f49),(715,0x360805044078405e06d609d05c30490cd305c0c250800b3a0d709c3060133807a12520a9111b11f0f28)] = true := by
  decide +kernel

private def c9_4 : run g9 9 65536 4096 cl9 725 [
(725,0x3607e8044076705e06ba09d05a80490cb305c0c060800b1b0d709a5061131607a12310a910fa11e0f08),(735,0x3607cb044074b05e069e09d058d0490c9405c0be70800afc0d6098706012f507a120f0a910d911d0ee8),(745,0x3607af044072f05d068309c05730480c7505c0bc807f0ade0d5096a06012d407a11ee0a910b811d0ec8),(755,0x360792043071305d066709b05590480c5605c0ba907f0abf0d5094c06112b207a11cd0a9109711d0ea7),
(765,0x36077604406f705d064c09a053f0490c3605c0b8a07f0aa10d5092e060129107a11ac0a8107711d0e87),(775,0x36075a04406db05d063109a05250480c1805c0b6b07e0a830d40911060127007a118b0a9105611c0e68),(785,0x36073e04306c005c0617099050c0480bf905b0b4d07e0a650d408f4060124f079116b0a8103611c0e48),(795,0x35072304306a505c05fc09804f30480bda05c0b2e07e0a470d308d7060122e079114a0a7101611c0e28),
(805,0x350707042068a05b05e209704da0470bbc05b0b1007e0a290d308ba05f120e079112a0a80ff511b0e09),(815,0x3506ec042066f05b05c809604c10480b9d05b0af207d0a0c0d2089e05f11ed07911090a80fd511b0de9),(825,0x3406d1042065405a05ae09604a80480b7f05b0ad407d09ee0d2088106011cc07910e90a80fb511a0dca),(835,0x3406b6042063a05a059409504900470b6105b0ab607d09d10d1086505f11ac07910c80a80f9511a0dab),
(845,0x34069b0410620059057b09404780470b4305a0a9907c09b40d00849060118b07910a80a70f761190d8c),(855,0x3306810410606059056109304600470b2505a0a7b07c09970d0082c05f116b07910880a70f561190d6d),(865,0x34066604105ec059054809204480470b0705a0a5e07c097a0cf081105f114b07910680a70f361190d4e),(875,0x33064c04105d2059052f09104310470ae905a0a4007c095d0ce07f505f112b07910480a60f171180d2f),
(885,0x33063204005b90570517090041a0470acc05a0a2307b09410ce07d905e110b07810290a60ef81170d11),(895,0x330618040059f05804fe08f04030470aae05a0a0607b09240cd07be05e10eb07810090a60ed81170cf2),(905,0x3305fe040058605704e608f03ec0470a9105909e907a09080cc07a305e10cb0780fe90a60eb91170cd4),(915,0x3305e5040056d05604ce08d03d60460a7405809cd07a08ec0cc078805f10ab0780fca0a50e9a1170cb5),
(925,0x3205cc03f055505604b608d03bf0460a5705909b007a08d00cb076d05f108b0770fab0a50e7b1160c97),(935,0x3205b303f053c056049e08b03aa0460a3a058099407908b40cb075205e106c0780f8b0a50e5c1160c79),(945,0x32059a03e0524055048708a03940460a1d058097707908980ca073705f104c0770f6c0a40e3e1150c5b),(955,0x32058103e050c054047008a037e0460a01058095b078087d0c9071d05e102d0770f4d0a40e1f1140c3e)] = true := by
  decide +kernel

private def c9_5 : run g9 9 65536 4096 cl9 965 [
(965,0x31056903e04f40540459089036904609e4058093f07908610c8070305e100e0770f2e0a40e011140c20),(975,0x31055003e04dc0540442087035404509c8058092307808460c806e905d0fef0770f0f0a40de21140c02),(985,0x31053803d04c5052042c087033f04509ac0580907078082b0c706cf05d0fd00760ef10a30dc41130be5),(995,0x31052003d04ad0530415085032b045099005708ec07708100c606b505d0fb10760ed20a30da61130bc7),
(1005,0x30050903d049605203ff0840317045097405708d007707f50c6069b05d0f920760eb30a30d881120baa),(1015,0x3004f103c048005203e90830303045095805608b507707da0c5068205d0f730760e950a20d6a1120b8d),(1025,0x3004da03c046905003d408202ef045093c056089a07607c00c4066905d0f540750e770a20d4c1110b70),(1035,0x2f04c303b045305103be08002dc0440921056087f07607a50c3065005d0f360760e580a20d2e1110b53),
(1045,0x2f04ac03b043c05003a907f02c904509050560864076078b0c2063705d0f170760e3a0a20d1010f0b37),(1055,0x2f049503b042604f039407e02b604408ea056084907507710c2061e05d0ef90750e1c0a10cf310f0b1a),(1065,0x2e047f03a041104e038007d02a304408cf056082e07507570c1060505c0edb0750dfe0a20cd510f0afd),(1075,0x2f046803a03fb04e036b07c029104408b40550814075073d0c005ed05d0ebc0750de00a10cb810e0ae1),
(1085,0x2e045203903e604d035707a027f044089905407fa07407240bf05d505d0e9e0740dc30a10c9b10d0ac5),(1095,0x2e043c03903d104d0343079026d043087f05507df074070a0be05bd05c0e800740da50a00c7e10d0aa9),(1105,0x2d042703803bc04b0330077025c043086405507c507306f10be05a505c0e620750d870a00c6110c0a8d),(1115,0x2e041103803a704b031c076024b042084a05407ab07306d80bd058d05b0e450740d6a0a00c4410c0a71),
(1125,0x2d03fc037039304a0309075023a043082f053079207206bf0bc057605c0e270740d4d0a00c2710b0a55),(1135,0x2d03e7037037f04a02f607402290430815054077807206a60bb055f05c0e090740d2f0a00c0a10b0a39),(1145,0x2d03d2036036b04902e3072021904207fb053075f071068e0bb054705b0dec0740d1209f0bee10a0a1e),(1155,0x2c03be036035704802d1070020904107e2053074507106750ba053005c0dce0740cf509f0bd110a0a02),
(1165,0x2c03a9036034304702bf06f01f904207c8053072c070065d0b8051a05b0db10740cd809e0bb510909e7),(1175,0x2c0395036033004602ad06d01ea04207ae052071307006450b8050305b0d940730cbc09e0b9910809cc),(1185,0x2b0381035031d046029b06c01db041079505106fb06f062d0b604ed05b0d770730c9f09d0b7d10709b1),(1195,0x2a036e035030a045028a06a01cc041077c05106e206f06150b504d705b0d5a0730c8209d0b611070996),
(1205,0x2b035a03402f8044027906901bd040076305206c906f05fd0b404c105b0d3d0720c6609d0b45106097b),(1215,0x2a034703302e6043026806701af040074a05106b106e05e60b304ab05b0d200720c4a09d0b291050961)] = true := by
  decide +kernel

private def c9_6 : run g9 9 65536 4096 cl9 1225 [
(1225,0x2a033403302d4043025706601a10400731050069906d05cf0b3049505a0d040720c2d09d0b0d1050946),(1235,0x29032203202c2042024706401940400718050068106d05b70b1048005a0ce70720c1109c0af2104092c),(1245,0x29030f03202b0041023706301860400700050066906c05a10b0046b0590ccb0710bf509c0ad61030912),(1255,0x2802fd031029f0400227061017904006e7050065106c058a0af045605a0cae0710bd909b0abb10308f7),
(1265,0x2802eb031028e040021705f016d04006cf04f063a06c05730ae04410590c920710bbd09b0aa010208dd),(1275,0x2802d9031027d03f020805d016003f06b704f062206b055d0ad042c0590c760700ba209a0a8510108c4),(1285,0x2702c8030026d03e01f905c015403f069f04e060b06b05460ac04180590c5a0700b8609a0a6a10008aa),(1295,0x2702b602f025d03e01ea05a014803f068704e05f406a05300aa04040590c3e0710b6a09a0a4f1000890)] = true := by
  decide +kernel

private def c9_7 : run g9 9 4096 256 cl9 1305 [
(1305,0x272a52e24d3c1dc5813d3e6704e5dd6a51aa93f059c2270b4f9aa34ff877),(1315,0x262942e23d3b1ce571313f6584e5c668505a83dc59c066fb3499a1aff85d),(1325,0x252842e22d3a1c0551263e6414d5b0684efa83c858beb6fb19999fffe844),(1335,0x252742d21e3a1b25311c3e62a4d599674daa63b558bcf6fafe989e5fd82b),
(1345,0x242642d20f391a5521113d6134c583664c5a53a258bb46fae3989cbfc812),(1355,0x242542b20138198501073d5fc4c56d664b0a338f58b986eac8989b0fb7f9),(1365,0x242442b1f23718b4d0fe3c5e64b5576549ba237c58b7d6eaad98996fa7e1),(1375,0x232352a1e43617f4c0f43d5cf4b54165486a236958b626fa929697dfa7c8),
(1385,0x232262a1d6351734a0eb3c5b94a52c64472a035757b476ea7896963f87b0),(1395,0x23217291c934167490e23c5a34b5166445d9f34557b2c6da5e96949f8797),(1405,0x22209291bb3315b470d93b58d4a501634499d33357b116ea4395930f777f),(1415,0x221fa281ae32150450d13b577494ec634359c32157af76da2995916f6767),
(1425,0x211ec281a131145430c93b561494d7624229a31057adc6da0f958fdf5750),(1435,0x201df261953013a420c13b54c494c26140e992ff56ac26d9f5948e4f4738),(1445,0x201d1261882f12f3f0ba3a537484ae603fb972ee57aa76d9db948cbf4720),(1455,0x1f1c42617c2e1253e0b23a5214749a603e8962dd56a8d6c9c2938b2f2709),
(1465,0x1f1b7241712d11b3d0ab3a50c484855f3d5952cc56a736c9a893899f16f2),(1475,0x1f1aa241652d1113b0a4394f8474715f3c2932bc56a596b98f93880f16da),(1485,0x1e19e2315a2b1083909e394e34645e5d3b0922ac56a3f6b97592868f06c3),(1495,0x1e1912314f2a0ff38097384cf4644a5d39d9129c56a256b95c9284fee6ad),
(1505,0x1d18622144290f636091394ba454375c38b8f28c55a0c6a94391837ee696),(1515,0x1c17a2113a280ed3508b384a6454235c3798d27d559f26a92a9181fed67f),(1525,0x1c16e20130270e53208638492454105b3678c26e549d96a91190807ec669),(1535,0x1c16320126270dc310803847e443fd5a3568a25f549c06a8f8907efeb653),
(1545,0x1b1581f11c260d43007b3746b433eb5a34489250549a6698e0907d7eb63c),(1555,0x1a14e1e113240cd2e07637457433d859333882415498d698c78f7c0ea626),(1565,0x1a1431e109240c52d07136444423c6583228623354974688af8e7a8e8611),(1575,0x1a1391d101230be2c06c36431423b457312842255495b688978e791e75fb),
(1585,0x1912f1c0f8220b72a0683641e413a25630183217539436887e8d77ae65e5)] = true := by
  decide +kernel

private def c9_8 : run g9 9 4096 256 cl9 1595 [
(1595,0x191251c0ef210b0280643540c41390552f1822095392a688668d762e55d0),(1605,0x1811c1b0e7200aa2805f353f94137e542e1801fc539116884e8d74be45bb),(1615,0x171131b0df200a32505c343e74036d542d17e1ef528f9678378b735e35a6),(1625,0x1710a1a0d71f09d24058343d53f35c532c17c1e2528e16781f8b71ee2591),
(1635,0x17101190d01e09723054333c33f34b522b27b1d5518c9668088b707e157c),(1645,0x160f9180c91c09222051333b13f33a512a3791c9518b1667f08a6f1e0567),(1655,0x160f0180c21c08c2104d3339f3e32a51293771bd51899657d9896dbde553),(1665,0x150e8170bb1b0872004a3238e3e3194f285751b151881657c2896c4dd53f),
(1675,0x140e1170b41a0821f0473237d3d3094f276741a551869657ab896aedd52a),(1685,0x140d9160ae1907d1e0443136c3c2f94d2687219a508526479488698dc516),(1695,0x130d2150a8190781d0413135b3c2e94d2597118e5083a6477d87683da503),(1705,0x130cb150a2180731c03e3134a3b2da4c24b6f18350823647668766dd94ef),
(1715,0x120c41409c1706f1a03c3033a3b2ca4b23e6c1794f80c6375086658d84db),(1725,0x120bd140961606b1a039303293a2bb4a2306b16e4f7f56373986642d74c8),(1735,0x120b6130911506719037303193a2ac49223691644f7de637238562dd54b5),(1745,0x110b01308b15063170352f30a3829e48216681594f7c76270d84618d44a2),
(1755,0x110aa130861405f170322e2fa3828f47209651504f7b0626f784603d348f),(1765,0x100a4120811405b160302f2ea37281471fc641464f799626e1845eed247c),(1775,0x1009e1107d130581602e2e2db36273451f06313c4e783626cb825dad046a),(1785,0xf09911078130541502c2d2cc36265441e4611334d76d616b6825c5cf457),
(1795,0xf09310074120511302b2d2bd35257441d75f12a4e756616a0815b1ce445),(1805,0xf08e1006f1104e130292d2ae35249421cc5d1214e7406068b8059dcd433),(1815,0xe0891006b1004b120272c2a03423c421c05b1194d72a5f67680589cb421),(1825,0xe0840f06710048110262b2923422f411b55a1104c7155f6617f575c9410),
(1835,0xd0800e06410045110242a284332223f1aa581084c6ff5f64c7f561c83fe),(1845,0xd07b0e0600e043100232a276332153e19f561004c6e95e6377e54dc73ed),(1855,0xc0770e05c0e040100212a268322093e194550f84c6d45e6227d53ac53dc),(1865,0xd0720d0590e03d0f0202925b311fd3d189520f14b6bf5d60e7d526c43cb),
(1875,0xc06e0c0560e03b0e01f2924d311f03c17f510e94b6a95d5f97c513c33ba),(1885,0xc06a0d0520d0390e01d292402f1e53b1754f0e24b6945d5e57c500c13a9),(1895,0xb0670c04f0c0370e01c282332f1d93a16b4e0db4b67f5c5d17b4edc1398),(1905,0xb0630c04c0c0350d01b272272f1cd391614c0d44a66b5c5bd7a4dbbf388),
(1915,0xb05f0b04a0b0330c01a2721a2e1c2381584a0ce4a6565c5a9794c8bd378)] = true := by
  decide +kernel

private def c9_9 : run g9 9 4096 256 cl9 1925 [
(1925,0xa05c0b0470b0310c0192620e2d1b73814e490c74a6415a596784b6bc368),(1935,0xa0590b0440b02f0c018262022d1ac37145470c14962d5a582774a4ba358),(1945,0x90560a0420b02d0b017251f62b1a23613c450bb486195a56f78491b8349),(1955,0xa0520a03f0a02b0b016251ea2b19734134440b5486055a55b7747fb7339),
(1965,0x80500903d0902a0b015241df2a18d3412b430af485f1595487546eb632a),(1975,0x804d0903b0a0280a014241d32a18332123400aa485dd595357545cb431b),(1985,0x804a080390902709014241c8291793111b3f0a5475c9575237444bb330c),(1995,0x8047080370902509013231bd2916f301133e09f475b65751074439b12fd),
(2005,0x8045080350802409012221b3281663010b3c09a475a2574fd73428af2ef),(2015,0x8042080330902209011221a82715d2e1043b0954658f564eb72417ae2e0),(2025,0x70400703108021080112119e261542e0fc3a0904657c564d971406ac2d2),(2035,0x703e0702f0702008010211942514b2d0f53808c45569554c7703f6ab2c4),
(2045,0x703b0702d0701f0800f2018a251422c0ee3708745556554b5703e5a92b6),(2055,0x70390702c0801d0700f201802413a2b0e73508345543544a36e3d5a82a8),(2065,0x70370702a0701c0700e20176241312a0e13307f45530544916e3c4a629b),(2075,0x7035060290701b0700e1f16d23129290da3207b4451e534806e3b4a428e),
(2085,0x6033060270701a0700d1e16423121280d4310774350c5346e6c3a5a2281),(2095,0x503206026070190600d1e15b22119270ce30073444f95245d6b395a1274),(2105,0x603006024060180600c1d15221112260c82f06f434e75244c6b3859f267),(2115,0x602e06023050180600c1d1492110a250c22d06c434d55143b6a3769e25a),
(2125,0x502d05022050170600b1c14120103250bc2c068424c45042b693679c24e),(2135,0x502b05021050160500b1c1391f0fc240b72a065424b25041a683589a242),(2145,0x50290501f050150600a1b1311f0f5230b12a061414a14f40a6734998236),(2155,0x50280501e050140500a1b1291e0ee220ac2905e4148f4f3f96633a9722a),
(2165,0x40270501d040140500a1a1211d0e8210a72805b4147e4f3e96632b9521e),(2175,0x50250501c05013050091a1191d0e1210a2270584046d4e3d96531d93213),(2185,0x40240501b0501205009191121c0db2009d260554045c4e3c96430f92207),(2195,0x40230501a04012040091910b1c0d520098240533f44c4c3ba63301901fc),
(2205,0x4022040190401105008181041b0cf1e094230503f43b4c3aa622f38e1f1),(2215,0x4020040180401004008180fd1b0c91e08f2304d3e42b4b39b612e58d1e6),(2225,0x401f030180401004008180f6190c41d08b2104b3e41a4b38c602d88b1dc),(2235,0x401e030170400f04007160f0190be1c087210483e40a4a37d5f2ca891d1),
(2245,0x401d040160300f04007170e9180b91c083200463d3fa4a36e5e2bd871c7),(2255,0x401c040150400e03007160e3190b31b07f1e0443d3ea4935f5d2b0861bd),(2265,0x401b040140300e03007150dd180ae1b07b1d0423c3db483515c2a3841b3),(2275,0x401a030140300d04006150d7180a9190781c0403c3cb483425c296821a9),
(2285,0x4019030130300d03006150d1160a5190741c03e3b3bc473345a28a801a0),(2295,0x3019030120300c03006150cb160a0190701b03c3a3ad463265a27d7f196),(2305,0x3018030120300c03006140c61609b1806d1a03a3a39e46318592717d18d),(2315,0x3017030110300b03005140c0150971706a190383a38f4630a582657b184)] = true := by
  decide +kernel

private def c9_10 : run g9 9 4096 256 cl9 2325 [
(2325,0x3016020110300b03005130bb14093160671903639380442fd572597917b),(2335,0x3015030100200b03005120b61508e160641903439371442ef5624d77173),(2345,0x20150300f0300a03005120b11408a150611703338363432e2552427616a),(2355,0x20140200f0200a02005120ac140861405e1703138355432d55423674162),
(2365,0x30130300e0200a02005120a7120831405b1702f38346422c85322b73159),(2375,0x20130200e0300903004110a31207f140581602e38338422bb5222071151),(2385,0x20120300d02009030041109e1207b140551402d3632b412ae512156f149),(2395,0x30110200d02009020041009a11078130531402b3631d402a25020b6d142),
(2405,0x20110200d02008020040f09611074130501402a3630f3f2964f2006b13a),(2415,0x20100200c020080200410091100711204e14028353023f2894e1f669133),(2425,0x20100200c02008020041008d1006e1104c13027352f53f27d4e1eb6812b),(2435,0x200f0200b02007020030f0890f06b1104912026342e83d2724c1e166124),
(2445,0x200f0200b02007020030e086100671104711025342db3d2664c1d76511d),(2455,0x200e0100b02007020030e0820f0641004511024332ce3d25a4a1ce63116),(2465,0x200e0200a02007020030e07e0e0621004310023332c13c24f491c46210f),(2475,0x200d0200a02006020030d07b0e05f0f04111021322b53b244481bb5f109),
(2485,0x200d0100a02006020030e0770e05c0f03f10020312a93a239481b15e102),(2495,0x100d0200902006010030d0740e0590f03d1001f3129d3922e461a85c0fc),(2505,0x200c0200901006010030c0710d0570e03b0f01e30291392234619f5b0f6),(2515,0x100c0100901006010030c06e0d0540d03a0e01e302853921845196590f0),
(2525,0x200b0200802005020020c06b0c0520d0380e01d302793820e4318e580ea),(2535,0x100b0200802005020020b0680c0500d0360d01c2f26e3720443185560e4),(2545,0x100b0100801005020020b0650c04d0c0350d01b2f262361fa4117d540df),(2555,0x200a0100801005020020b0620c04b0c0330d01a2e257351f041174530d9),
(2565,0x100a0200701005010020b05f0b0490c0320d0192e24c351e64016c510d4),(2575,0x100a0100701005010020a05d0b0470c0300d0182d241351dc3f1644f0cf),(2585,0x20090100702004010020a05a0b0450b02f0b0182d236331d33e15d4e0ca),(2595,0x10090100701004010020a0580a0430b02d0b0172c22c331c93d1554c0c5),
(2605,0x10090200601004010020a0550a0410b02c0b0162c221331c03c14e4b0c0),(2615,0x2008010060100401002090530a03f0a02b0a0162b217321b73b1464a0bb),(2625,0x10080100601004010020a0500a03d0a02a0a0152a20d311ae3a13f490b6),(2635,0x10080100601004010020904e0903c0a0280b0142a203311a539138470b2),
(2645,0x10080100601004010020904c0903a0a0270a0142a1f93019d38131460ad),(2655,0x10070100500004010020904a09038090260a013291ef2f1943812a440a9),(2665,0x100701005010030100108048080370902509013281e62e18c36124430a5),(2675,0x100701005010030100108046090350902409012281dc2e1843611d410a1),
(2685,0x100701005010030100108044080340802308012281d32d17c341174009d),(2695,0x701005010030100108042080320802209011271ca2c174341103f099),(2705,0x100601005010030100108040080310802108011261c12c16c3310a3d095),(2715,0x10060000501003010010703f070300802008010261b82c164321043c091),
(2725,0x10060100401003010010703d0802e0801f07010261af2a15d310fe3c08d),(2735,0x10060100400003010010703b0702d0801e0800f251a729156310f83a08a),(2745,0x60100400003010010603a0702c0801d0700f2519e2a14e2f0f339086),(2755,0x1005010040100201001070380702a0701d0700e24196291472f0ed38083),
(2765,0x100501004010020100106037070290701c0700e2318e281402e0e836080),(2775,0x100500004010020100106035070280701b0700d231862713a2e0e23607c),(2785,0x100500004010020100106034060270701a0700d2317e271332d0dd34079),(2795,0x50100301002000010603206026070190600d221762612c2c0d833076),
(2805,0x50100301002000010603106025060190700c2116f251262b0d332073),(2815,0x50100301002000010503006024060180600c211672511f2a0ce31070)] = true := by
  decide +kernel

private def c9_11 : run g9 9 4096 256 cl9 2825 [
(2825,0x10040100301002000010602e06023060170600c2116025119290ca2f06e),(2835,0x10040100300002000010502d06022050170600b2015924113280c52f06b),(2845,0x10040100300002000010502c05021060160600b1f1522310d280c02e068),(2855,0x10040000300002000010502b05020050160500b1f14b23107270bc2c066),
(2865,0x40000300002000010502a0501f050150600a1f14422102260b82c063),(2875,0x4000030000200001050280501e050140500a1e13d210fc260b32a061),(2885,0x4000030000200001050270501e050140500a1d137200f7250af2a05e),(2895,0x4000030000200001050260501d05013050091d130200f1240ab2905c),
(2905,0x1003010020100101000050250501c04013050091d12a200ec230a729059),(2915,0x1003010020100101000050240501b05012050091c1241f0e7230a327057),(2925,0x1003010020100101000050230401b04012040091c11d1e0e22209f26055),(2935,0x1003010020100101000050220401a05011050081c1171e0dd2109c25053),
(2945,0x3010020100101000050210401904011040081b1121d0d82109825051),(2955,0x3000020100101000040210401904010040081a10c1d0d3200952404f),(2965,0x3000020100101000040200401804010040081a1061d0ce1f0912304d),(2975,0x30000201001010000401f040170400f03008191011c0ca1e08e2204b),
(2985,0x30000200001010000401e030170400f04007190fb1c0c51f08a22049),(2995,0x30000200001010000401d040160300f04007190f61b0c11e08721047),(3005,0x10020000200001010000301d040150400e04007180f11a0bd1d08420046),(3015,0x10020000200001010000301c030150300e03007190eb1a0b81c0811f044),
(3025,0x10020000200001010000301b040140400d03007180e61a0b41c07e1f042),(3035,0x10020000200001010000401a030140300d04006170e2190b01b07b1d041),(3045,0x10020000200001010000301a040130300d03006170dd190ac1b0781d03f),(3055,0x201001000010000003019030130400c03006160d8180a91b0751d03d),
(3065,0x201001000010000003018030120300c03006160d3180a5190731c03c),(3075,0x201001000010000003018030120300c03006150cf170a1190701c03a),(3085,0x201001000010000003017030110300b02006160ca1609e1906d1b039),(3095,0x201001000010000002017030110300b03005150c61609a1806b1a038),
(3105,0x201001000010000003016030100300b03005140c216097180681a036),(3115,0x200001000010000003015030100200b03005140be160931706619035),(3125,0x200001000010000003015020100300a03005130ba150901606418034),(3135,0x2000010000100000030140300f0300a02005130b61508d1606118032),
(3145,0x2000010000100000020140200f0200a02005130b21408a1605f18031),(3155,0x2000010000100000030130300e0200a02005130ae140871505d17030),(3165,0x1001000010100000000020130200e0300903004120aa130841405b1602f),(3175,0x1001000010100000000030120200e0200903004120a613081140591602e),
(3185,0x1001000010100000000020120300d0200902004120a31307e130571502d),(3195,0x1001000010100000000030110200d02009020041209f1207b130551402c),(3205,0x1001000010100000000020110200d03008020041109c12078130531502a),(3215,0x1000010100000000020110300c020080200411098110761205114029),
(3225,0x1000010100000000020100200c020080200411095110731204f14028),(3235,0x1000010100000000020100200c020080200410092110701204d14027),(3245,0x10000101000000000200f0200b02008020041008f1106e1204b12027),(3255,0x10000100000000000200f0200b02007020030f08c1106b1104a12026),
(3265,0x10000100000000000200f0200b02007020030f089100691104812025),(3275,0x10000100000000000200e0100b02007020030f0860f0671104611024),(3285,0x10000100000000000200e0200a02007020030f0830f0651004511023),(3295,0x10000100000000000100e0200a01007020030e0800f0621004311022),
(3305,0x10000100000000000200d0200a02006020030e07d0f0600f04211021),(3315,0x10000100000000000200d0100a02006020030d07b0e05e0f04010021),(3325,0x10100000000000000100d0200902006010030e0780e05c0e03f0f020),(3335,0x10100000000000000200c0200902006010030e0750e05a0f03d0f01f),
(3345,0x10100000000000000200c0100901006010030d0730e0580e03c0f01e),(3355,0x10100000000000000100c0100901006010030d0700d0560e03a0e01e),(3365,0x10100000000000000200b0200801006010030d06e0d0540e0390e01d),(3375,0x10100000000000000200b0200802005020020c06c0d0520d0380e01c),
(3385,0x10100000000000000100b0100802005020020c0690d0500d0370d01c),(3395,0x10000000000000000100b0100801005020020c0670c04f0d0350d01b),(3405,0x10000000000000000200a0100801005020020b0650c04d0d0340d01a)] = true := by
  decide +kernel

private def c9_12 : run g9 9 4096 256 cl9 3415 [
(3415,0x10000000000000000100a0200701005020020b0630c04b0c0330c01a),(3425,0x10000000000000000100a0200701005010020b0610b04a0c0320d019),(3435,0x10000000000000000100a0100701005010020a05f0b0480b0310c019),(3445,0x1000000000000000000020090100702004010020b05c0c0460b0300c018),
(3455,0x1000000000000000000010090100702004010020a05b0b0450b02f0c017),(3465,0x1000000000000000000010090100701004010020a0590b0430b02e0b017),(3475,0x1000000000000000000010090200601004010020a0570a0420a02d0c016),(3485,0x1000000000000000000010090100601004010020a0550a0410a02c0b016),
(3495,0x1000000000000000000010080100601004010020a0530a03f0a02b0b015),(3505,0x10080100601004010020a0510a03e0a02a0a015),(3515,0x1008010060100401002090500a03c0a0290b014),(3525,0x10080100601004010020904e0a03b0a0280a014),
(3535,0x10080100601004010020904c0903a0902709014),(3545,0x10070100501003010010804b09039090260a013),(3555,0x100701005010030100109049090370902509013),(3565,0x100701005010030100108048090360902409012),
(3575,0x100701005010030100108046090350802409012),(3585,0x100701005010030100108045080340802309011),(3595,0x701005010030100108043080330902209011),(3605,0x100601005010030100108042080320902108011),
(3615,0x100600005010030100108040080310802109010),(3625,0x10060100401003010010803f070300802008010),(3635,0x10060100401003010010703e0702f0801f07010),(3645,0x10060100400003010010803c0702e0701f0800f),
(3655,0x60100400003010010703b0702d0701e0700f),(3665,0x60100400003010010703a0702c0801d0700f),(3675,0x1005010040100201001070390702b0701d0800e),(3685,0x1005010040100201001060380702a0701c0700e),
(3695,0x100500004010020100107036070290701b0700e),(3705,0x100500004010020100107035070280701b0700d),(3715,0x100500004010020100106034070270701a0700d),(3725,0x500004010020100106033060270601a0600d),
(3735,0x50100301002000010603206026060190700c),(3745,0x50100301002000010603106025060190600c),(3755,0x50100301002000010603006024060180600c),(3765,0x10040100301002000010602f06023060180600c),
(3775,0x10040100301002000010602e05023060170600b),(3785,0x10040100300002000010602d06022050170600b),(3795,0x10040100300002000010602c06021060160600b),(3805,0x10040000300002000010602b05021050160500b),
(3815,0x40000300002000010602a05020060150600a),(3825,0x40000300002000010502a0501f050150600a),(3835,0x4000030000200001050290501f060140500a),(3845,0x4000030000200001050280501e050140500a),
(3855,0x4000030000200001050270501d040140500a),(3865,0x1003010020100101000050260501d0501305009),(3875,0x1003010020100101000040260501c0401305009),(3885,0x1003010020100101000040250401c0501205009),
(3895,0x1003010020100101000040240501b0501204009),(3905,0x1003010020100101000050230401b0401204009),(3915,0x1003010020100101000040230401a0501105008),(3925,0x301002010010100004022050190401105008),
(3935,0x301002010010100004021040190401104008),(3945,0x300002010010100004021050180401004008),(3955,0x300002010010100004020040180401004008),(3965,0x30000201001010000401f040170401004008),
(3975,0x30000200001010000301f040170400f04007),(3985,0x30000200001010000401e030170400f04007),(3995,0x30000200001010000401d040160300f04007),(4005,0x10020000200001010000301d030160400e04007),
(4015,0x10020000200001010000401c040150400e03007),(4025,0x10020000200001010000301c030150300e03007),(4035,0x10020000200001010000401b040140400d03007),(4045,0x10020000200001010000301b030140400d04006)] = true := by
  decide +kernel

private def c9_13 : run g9 9 4096 256 cl9 4055 [
(4055,0x10020000200001010000301a030140300d04006),(4065,0x20100100001000000301a030130300d03006),(4075,0x201001000010000003019030130400c03006),(4085,0x201001000010000003019040120300c03006),
(4095,0x201001000010000003018030120300c03006),(4105,0x201001000010000003018030120300c03006),(4115,0x201001000010000003017030110300b02006),(4125,0x201001000010000003017030110300b03005),
(4135,0x201001000010000003016030110300b03005),(4145,0x200001000010000003016030100300b03005),(4155,0x200001000010000002016030100200b03005),(4165,0x200001000010000003015020100300a03005),
(4175,0x2000010000100000020150300f0300a03005),(4185,0x2000010000100000030140300f0300a02005),(4195,0x2000010000100000020140200f0200a02005),(4205,0x2000010000100000020140200f0200a02005),
(4215,0x1001000010100000000030130300e0300903004),(4225,0x1001000010100000000020130200e0300903004),(4235,0x1001000010100000000030120200e0200903004),(4245,0x1001000010100000000020120300d0200903004),
(4255,0x1001000010100000000020120200d0200902004),(4265,0x1001000010100000000030110200d0200902004),(4275,0x1000010100000000020110200d0300802004),(4285,0x1000010100000000020110300c0200802004),
(4295,0x1000010100000000030100200c0200802004),(4305,0x1000010100000000020100200c0200802004),(4315,0x1000010100000000020100200c0200802004),(4325,0x1000010100000000020100200c0200802004),
(4335,0x10000100000000000200f0200b0200702003),(4345,0x10000100000000000200f0200b0200702003),(4355,0x10000100000000000200f0200b0200702003),(4365,0x10000100000000000200e0200b0200702003),
(4375,0x10000100000000000200e0100b0200702003),(4385,0x10000100000000000200e0200a0200702003),(4395,0x10000100000000000100e0200a0100702003),(4405,0x10000100000000000200d0200a0200602003),
(4415,0x10000100000000000200d0100a0200602003),(4425,0x10000100000000000200d0100a0200602003),(4435,0x10100000000000000100d020090200601003),(4445,0x10100000000000000200c020090200601003),
(4455,0x10100000000000000200c020090100601003),(4465,0x10100000000000000200c010090100601003),(4475,0x10100000000000000100c010090100601003),(4485,0x10100000000000000100c010090100601003),
(4495,0x10100000000000000200b020080200502002),(4505,0x10100000000000000200b020080200502002),(4515,0x10100000000000000100b010080200502002),(4525,0x10000000000000000100b010080200502002),
(4535,0x10000000000000000100b010080100502002),(4545,0x10000000000000000200a010080100502002),(4555,0x10000000000000000100a020070100502002),(4565,0x10000000000000000100a020070100501002),
(4575,0x10000000000000000100a010070100501002),(4585,0x10000000000000000100a010070100501002),(4595,0x100000000000000000002009010070200401002),(4605,0x100000000000000000001009010070200401002),
(4615,0x100000000000000000001009010070200401002),(4625,0x100000000000000000001009010070100401002),(4635,0x100000000000000000001009020060100401002),(4645,0x100000000000000000001009010060100401002),
(4655,0x100000000000000000002008010060100401002),(4665,0x1008010060100401002),(4675,0x1008010060100401002),(4685,0x1008010060100401002)] = true := by
  decide +kernel

private def c9_14 : run g9 9 4096 256 cl9 4695 [
(4695,0x1008010060100401002),(4705,0x1008010060100401002),(4715,0x1008010060100401002),(4725,0x1007010050100301001),
(4735,0x1007010050100301001),(4745,0x1007010050100301001),(4755,0x1007010050100301001),(4765,0x1007010050100301001),
(4775,0x1007010050100301001),(4785,0x1007010050100301001),(4795,0x7010050100301001),(4805,0x1006010050100301001),
(4815,0x1006000050100301001),(4825,0x1006000050100301001),(4835,0x1006010040100301001),(4845,0x1006010040100301001),
(4855,0x1006010040100301001),(4865,0x1006010040000301001),(4875,0x6010040000301001),(4885,0x6010040000301001),
(4895,0x1005010040000301001),(4905,0x1005010040100201001),(4915,0x1005010040100201001),(4925,0x1005010040100201001),
(4935,0x1005000040100201001),(4945,0x1005000040100201001),(4955,0x1005000040100201001),(4965,0x1005000040100201001),
(4975,0x5010030100200001),(4985,0x5010030100200001),(4995,0x5010030100200001),(5005,0x5010030100200001),
(5015,0x1004010030100200001),(5025,0x1004010030100200001),(5035,0x1004010030000200001),(5045,0x1004010030000200001),
(5055,0x1004010030000200001),(5065,0x1004000030000200001),(5075,0x1004000030000200001),(5085,0x4000030000200001),
(5095,0x4000030000200001),(5105,0x4000030000200001),(5115,0x4000030000200001),(5125,0x4000030000200001),
(5135,0x4000030000200001),(5145,0x4000030000200001),(5155,0x1003010020100101000),(5165,0x1003010020100101000),
(5175,0x1003010020100101000),(5185,0x1003010020100101000),(5195,0x1003010020100101000),(5205,0x1003010020100101000),
(5215,0x1003010020100101000),(5225,0x1003010020100101000),(5235,0x3010020100101000),(5245,0x3010020100101000),
(5255,0x3000020100101000),(5265,0x3000020100101000),(5275,0x3000020100101000),(5285,0x3000020100101000),
(5295,0x3000020100101000),(5305,0x3000020000101000),(5315,0x3000020000101000),(5325,0x3000020000101000)] = true := by
  decide +kernel

private def c9_15 : run g9 9 4096 256 cl9 5335 [
(5335,0x3000020000101000),(5345,0x1002000020000101000),(5355,0x1002000020000101000),(5365,0x1002000020000101000),
(5375,0x1002000020000101000),(5385,0x1002000020000101000),(5395,0x1002000020000101000),(5405,0x1002000020000101000),
(5415,0x1002000020000101000),(5425,0x2010010000100000),(5435,0x2010010000100000),(5445,0x2010010000100000),
(5455,0x2010010000100000),(5465,0x2010010000100000),(5475,0x2010010000100000),(5485,0x2010010000100000),
(5495,0x2010010000100000),(5505,0x2010010000100000),(5515,0x2010010000100000),(5525,0x2000010000100000),
(5535,0x2000010000100000),(5545,0x2000010000100000),(5555,0x2000010000100000),(5565,0x2000010000100000),
(5575,0x2000010000100000),(5585,0x2000010000100000),(5595,0x2000010000100000),(5605,0x2000010000100000),
(5615,0x2000010000100000),(5625,0x1001000010100000000),(5635,0x1001000010100000000),(5645,0x1001000010100000000),
(5655,0x1001000010100000000),(5665,0x1001000010100000000),(5675,0x1001000010100000000),(5685,0x1001000010100000000),
(5695,0x1001000010100000000),(5705,0x1000010100000000),(5715,0x1000010100000000),(5725,0x1000010100000000),
(5735,0x1000010100000000),(5745,0x1000010100000000),(5755,0x1000010100000000),(5765,0x1000010100000000),
(5775,0x1000010100000000),(5785,0x1000010000000000),(5795,0x1000010000000000),(5805,0x1000010000000000),
(5815,0x1000010000000000),(5825,0x1000010000000000),(5835,0x1000010000000000),(5845,0x1000010000000000),
(5855,0x1000010000000000),(5865,0x1000010000000000),(5875,0x1000010000000000),(5885,0x1000010000000000),
(5895,0x1000010000000000),(5905,0x1000010000000000),(5915,0x1010000000000000),(5925,0x1010000000000000),
(5935,0x1010000000000000),(5945,0x1010000000000000),(5955,0x1010000000000000),(5965,0x1010000000000000)] = true := by
  decide +kernel

private def c9_16 : run g9 9 4096 256 cl9 5975 [
(5975,0x1010000000000000),(5985,0x1010000000000000),(5995,0x1010000000000000),(6005,0x1010000000000000),
(6015,0x1010000000000000),(6025,0x1000000000000000),(6035,0x1000000000000000),(6045,0x1000000000000000),
(6055,0x1000000000000000),(6065,0x1000000000000000),(6075,0x1000000000000000),(6085,0x1000000000000000),
(6095,0x1000000000000000),(6105,0x1000000000000000),(6115,0x1000000000000000),(6125,0x1000000000000000),
(6135,0x1000000000000000000),(6145,0x1000000000000000000),(6155,0x1000000000000000000),(6165,0x1000000000000000000),
(6175,0x1000000000000000000),(6185,0x1000000000000000000),(6195,0x1000000000000000000),(6205,0x1000000000000000000),
(6215,0x1000000000000000000),(6225,0x0),(6235,0x0),(6245,0x0),
(6255,0x0),(6265,0x0),(6275,0x0),(6285,0x0),
(6295,0x0)] = true := by
  decide +kernel

private theorem q9_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 3415) :
    ∃ S T w, rowb (g9 d) 9 S T d cl9 w = true := by
  rcases Nat.lt_or_ge d 1225 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 485 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 25 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
        exact run_sound _ 5 k c9_0 hk
      · rcases Nat.lt_or_ge d 255 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 25 + 10 * k := ⟨(d - 25) / 10, by omega, by omega⟩
          exact run_sound _ 25 k c9_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 255 + 10 * k := ⟨(d - 255) / 10, by omega, by omega⟩
          exact run_sound _ 255 k c9_2 hk
    · rcases Nat.lt_or_ge d 725 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 485 + 10 * k := ⟨(d - 485) / 10, by omega, by omega⟩
        exact run_sound _ 485 k c9_3 hk
      · rcases Nat.lt_or_ge d 965 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 725 + 10 * k := ⟨(d - 725) / 10, by omega, by omega⟩
          exact run_sound _ 725 k c9_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 965 + 10 * k := ⟨(d - 965) / 10, by omega, by omega⟩
          exact run_sound _ 965 k c9_5 hk
  · rcases Nat.lt_or_ge d 1925 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 1305 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 1225 + 10 * k := ⟨(d - 1225) / 10, by omega, by omega⟩
        exact run_sound _ 1225 k c9_6 hk
      · rcases Nat.lt_or_ge d 1595 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 29 ∧ d = 1305 + 10 * k := ⟨(d - 1305) / 10, by omega, by omega⟩
          exact run_sound _ 1305 k c9_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 33 ∧ d = 1595 + 10 * k := ⟨(d - 1595) / 10, by omega, by omega⟩
          exact run_sound _ 1595 k c9_8 hk
    · rcases Nat.lt_or_ge d 2325 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 40 ∧ d = 1925 + 10 * k := ⟨(d - 1925) / 10, by omega, by omega⟩
        exact run_sound _ 1925 k c9_9 hk
      · rcases Nat.lt_or_ge d 2825 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 50 ∧ d = 2325 + 10 * k := ⟨(d - 2325) / 10, by omega, by omega⟩
          exact run_sound _ 2325 k c9_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 59 ∧ d = 2825 + 10 * k := ⟨(d - 2825) / 10, by omega, by omega⟩
          exact run_sound _ 2825 k c9_11 hk

private theorem q9_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 3415 ≤ d) (hd : d < 6305) :
    ∃ S T w, rowb (g9 d) 9 S T d cl9 w = true := by
  rcases Nat.lt_or_ge d 4695 with hx12_17 | hx12_17
  · rcases Nat.lt_or_ge d 4055 with hx12_14 | hx12_14
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 3415 + 10 * k := ⟨(d - 3415) / 10, by omega, by omega⟩
      exact run_sound _ 3415 k c9_12 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 4055 + 10 * k := ⟨(d - 4055) / 10, by omega, by omega⟩
      exact run_sound _ 4055 k c9_13 hk
  · rcases Nat.lt_or_ge d 5335 with hx14_17 | hx14_17
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 4695 + 10 * k := ⟨(d - 4695) / 10, by omega, by omega⟩
      exact run_sound _ 4695 k c9_14 hk
    · rcases Nat.lt_or_ge d 5975 with hx15_17 | hx15_17
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 5335 + 10 * k := ⟨(d - 5335) / 10, by omega, by omega⟩
        exact run_sound _ 5335 k c9_15 hk
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 33 ∧ d = 5975 + 10 * k := ⟨(d - 5975) / 10, by omega, by omega⟩
        exact run_sound _ 5975 k c9_16 hk

theorem r9 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((9 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 9 a d) (h2 : pr 9 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 9 a d) := by
  have hd : d < 6305 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g9 d) 9 S T d cl9 w = true := by
    rcases Nat.lt_or_ge d 3415 with hx0_2 | hx0_2
    · exact q9_0 hd10 (by omega) (by omega)
    · exact q9_1 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e9 cov9 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g10 (d a : ℕ) : ℕ := (((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))

theorem e10 (d a : ℕ) : g10 d a = pr 10 a d := by
  change _ = ((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl10 : List (ℕ × ℕ) := [(35, 4), (35, 6), (34, 4), (34, 6), (33, 4), (33, 6)]

theorem cov10 : Cov 10 32 3 cl10 := by
  unfold Cov cl10
  decide +kernel

private def c10_0 : run g10 10 4096 256 cl10 5 [
(5,0x1e4001e4001e4001e4001e4001e4),(15,0x1e724296d92590f348b02fb7941b02),(25,0x1e6f8296ad258e3348842eb4d41ad5),(35,0x1d6cd29681258b7348582fb2041aa9),
(45,0x1e6a1296562588b3382d2eaf541a7d),(55,0x1e6762962b25860348012fac941a52),(65,0x1d64c2960125835337d72ea9e41a26),(75,0x1d622295d72480b347ac2ea73419fb),
(85,0x1d5f9295ae257e0337822ea48419d1),(95,0x1d5d029585257b6347582fa1d419a6),(105,0x1d5a72855d2578d3372f2e9f34197c),(115,0x1d57f2853524764337062e9c941952),
(125,0x1d5572850d2573b336dd2f99f40929),(135,0x1d530284e625712336b52e97640900),(145,0x1d509284c0256ea3368d2e94d408d7),(155,0x1c4e328499246c3336652e924408ae),
(165,0x1c4bd284742469b3363e2e8fb41885),(175,0x1d4972744f24674336172e8d34085d),(185,0x1c4722742a2564d325f12e8ab40836),(195,0x1c44e2740624627325cb2e8834080e),
(205,0x1c42a273e224601325a52e85c407e7),(215,0x1c406273bf245db325802d835407c0),(225,0x1c3e32739c245b63255b2d80e40799),(235,0x1c3c02637a24591315372e7e73f773),
(245,0x1b39e253592356d325122d7c13f74d),(255,0x1c37c2633723549314ef2d79b3f727),(265,0x1b35b2531723525314cb2d7753f702),(275,0x1a33b252f723502314a82d7503e6dd),
(285,0x1a31b252d7224df304862d72a3e6b8),(295,0x1a2fb242b8234bc304642c7063f693),(305,0x1a2dc2429a2249a304422d6e13e66f),(315,0x1a2bd2327c224782f4212c6bd3e64b),
(325,0x1a29f2325f234562f4002c6993d628),(335,0x1928223242224352f3df2c6753e604),(345,0x1926522226214152f3bf2c6523e5e1),(355,0x182492220a213f52e3a02c62f3d5bf),
(365,0x1822d221ef213d52e3802c60c3c59d),(375,0x18212211d5213b52d3622c5e93c57b),(385,0x181f7201bc213962d3432c5c73c559),(395,0x171dd1f1a3203782d3252c5a53b538),
(405,0x171c41f18a2035a2c3082b5843b517),(415,0x161ab1e1732033c2c2eb2b5633b4f6),(425,0x161931e15c1f31f2c2ce2a5423a4d6),(435,0x1517c1d1461f3022b2b22b5213b4b5),
(445,0x151651d1301f2e52a2972a5013a496),(455,0x1514f1b11c1f2c92a27c2a4e139477),(465,0x1413a1b1081e2ae2a2612a4c139458),(475,0x141251a0f51e293292472a4a239439),
(485,0x13111190e21d2792822e294833841b),(495,0x130fe180d11d25f2821529465383fd),(505,0x120ec180c01d245281fc29446383df),(515,0x120da170b01d22c271e429428383c2),
(525,0x100ca160a11d213261cd2840b373a5),(535,0x100ba150931c1fb261b6283ee37389),(545,0xf0ab140861b1e4251a0273d13636d),(555,0xf09c1207a1b1cd2418a283b436351),
(565,0xe08f1206e1a1b7241752739835336),(575,0xe082100641a1a1221612737c3531b),(585,0xc0770f05a1918c2214d2636135300),(595,0xc06c0e051191772113a26346342e6),
(605,0xb0620e04818163201272632b342cc),(615,0xb0580c0411814f1f11525311332b3),(625,0x90500b03a1713d1e104252f73229a),(635,0x90480a0341712a1e0f3252dd31282)] = true := by
  decide +kernel

private def c10_1 : run g10 10 4096 256 cl10 645 [
(645,0x90400a02e161191d0e3252c43126a),(655,0x703a09029151081c0d4232ac31252),(665,0x703407025150f71a0c6242933023b),(675,0x702e07021140e8190b82227c2f224),
(685,0x60290601d130d9190aa232642f20e),(695,0x50250601a130ca1709e2224d2e1f8),(705,0x502105017120bd17092222362d1e3),(715,0x401e05014120af15087212202d1ce),
(725,0x401a04012110a31507c2020b2b1ba),(735,0x3018040101009713073201f52b1a6),(745,0x30150400e0f08c130691f1e12a193),(755,0x30130300d0e082110611f1cc29180),
(765,0x20110300b0d078100591f1b82816e),(775,0x200f0300a0d06e0f0511e1a52715c),(785,0x300d020090c0660f04a1d1922714a),(795,0x200c020080b05e0d0441c1802513a),
(805,0x100b020070b0560d03e1c16e25129),(815,0x100a020060a04f0b0391c15c2311a),(825,0x100901006090490a0341b14b2210b),(835,0x100801005090430a02f1a13b220fc),
(845,0x1007020040803d0902b1a12b210ee),(855,0x10060100408038090271911c200e0),(865,0x10050100407033080241810d1f0d3),(875,0x1005010030702f08020170ff1e0c7),
(885,0x1004010030602b0601e170f11d0bb),(895,0x100401002060270601b160e41b0b0),(905,0x4010020502405019150d71a0a5),(915,0x1003010020502106016140cb1a09a),
(925,0x3000020401e05014140bf18091),(935,0x3000020501b04013130b418087),(945,0x1002010010401904011120a91607f),(955,0x201001030170400f1209f15076),
(965,0x200001030150400e110951506e),(975,0x200001030130300d1008c13067),(985,0x100100001030110300c1008312060),(995,0x100100001030100200b0f07b12059),
(1005,0x1000010200f0200a0e07311053),(1015,0x1010000300d020090e06b1004d),(1025,0x1010000200c020080d0640f048),(1035,0x1010000200b020070c05e0e043),
(1045,0x1000000200a020070b0580d03e),(1055,0x10000002009020060b0520c03a),(1065,0x10000000001009010060b04c0b036),(1075,0x10000000001008020050a0470b032),
(1085,0x2007010050a0420b02e),(1095,0x1007010040903e0a02b),(1105,0x1006010040803a09028),(1115,0x1006010040803609025),
(1125,0x1005010030703208022),(1135,0x1005010030702f07020),(1145,0x1004010030702b0701e),(1155,0x100401002070280601c),
(1165,0x401002050260601a),(1175,0x1003010020502306018),(1185,0x1003000020502105016),(1195,0x3000020501e05015),
(1205,0x3000020501c05013),(1215,0x1002010010501a04012),(1225,0x1002010010401904011),(1235,0x201001040170400f),
(1245,0x200001040150400e),(1255,0x200001030140400d),(1265,0x100100001030130400c),(1275,0x100100001030110200c)] = true := by
  decide +kernel

private def c10_2 : run g10 10 4096 256 cl10 1285 [
(1285,0x100100001030100200b),(1295,0x1000010300f0300a),(1305,0x1000010200e03009),(1315,0x1010000200d02009),
(1325,0x1010000200c02008),(1335,0x1010000200b02008),(1345,0x1000000200b02007),(1355,0x1000000200a01007),
(1365,0x1000000200902006),(1375,0x1000000000100901006),(1385,0x1000000000200802005),(1395,0x100801005),
(1405,0x100701005),(1415,0x100701004),(1425,0x100601004),(1435,0x100601004),
(1445,0x100501003),(1455,0x100501003),(1465,0x100501003),(1475,0x100401003),
(1485,0x100400003),(1495,0x100401002),(1505,0x401002),(1515,0x100301002),
(1525,0x100301002),(1535,0x100300002),(1545,0x300002),(1555,0x300002),
(1565,0x100201001),(1575,0x100201001),(1585,0x100201001),(1595,0x201001),
(1605,0x200001),(1615,0x200001),(1625,0x200001),(1635,0x100100001),
(1645,0x100100001),(1655,0x100100001),(1665,0x100001),(1675,0x100001),
(1685,0x100001),(1695,0x101000),(1705,0x101000),(1715,0x101000),
(1725,0x101000),(1735,0x100000),(1745,0x100000),(1755,0x100000),
(1765,0x100000000),(1775,0x100000000),(1785,0x100000000),(1795,0x0),
(1805,0x0),(1815,0x0),(1825,0x0),(1835,0x0),
(1845,0x0),(1855,0x0),(1865,0x0)] = true := by
  decide +kernel

private theorem q10_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 1875) :
    ∃ S T w, rowb (g10 d) 10 S T d cl10 w = true := by
  rcases Nat.lt_or_ge d 645 with hx0_3 | hx0_3
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
    exact run_sound _ 5 k c10_0 hk
  · rcases Nat.lt_or_ge d 1285 with hx1_3 | hx1_3
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 645 + 10 * k := ⟨(d - 645) / 10, by omega, by omega⟩
      exact run_sound _ 645 k c10_1 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 59 ∧ d = 1285 + 10 * k := ⟨(d - 1285) / 10, by omega, by omega⟩
      exact run_sound _ 1285 k c10_2 hk

theorem r10 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((10 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 10 a d) (h2 : pr 10 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 10 a d) := by
  have hd : d < 1875 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g10 d) 10 S T d cl10 w = true := by
    exact q10_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e10 cov10 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g11 (d a : ℕ) : ℕ := ((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))

theorem e11 (d a : ℕ) : g11 d a = pr 11 a d := by
  change _ = (((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl11 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov11 : Cov 11 32 3 cl11 := by
  unfold Cov cl11
  decide +kernel

private def c11_0 : run g11 11 4096 256 cl11 5 [
(5,0x2580025800258002580025800258002580025800258002580025800258),(15,0xa38a0e3701334e203160d46e1144e17424283df10587155601c52c324d6),(25,0xa35a0e3401331e202e60d43d1141e173f4283ae10556145301d4fb314a6),(35,0xa32b0d312132ef212b70d40e103ef173c42837f10526145001d4cb31476),
(45,0xa2fd0d2e4122c22028a0d3df113c01739628351104f7154d01d49c31447),(55,0xa2d00d2b7132952025e0d3b1113921736827324104c8144a21c46e31419),(65,0xa2a40e28b1226a202330d384113651633c282f71049a144741c440303ec),(75,0xb2790d2611323f202090d3581133917310272cc1046d144471c413313bf),
(85,0xa2500d237122161f1e10c32d1130e172e5272a2104401541a1c3e730393),(95,0xa2270d20f121ee1e1ba0d302102e4162bb2727810414143ef1c3bb30368),(105,0xa2000d1e8111c81e1940c2d9102bb1629226250103e9143c41c3913033e),(115,0xa1d90c1c2111a21d16f0c2b0102921626a252290f3bf143991b36730314),
(125,0xa1b40c19d1117e1d14c0d2881026b16243262020f395143701c33d2f2ec),(135,0xa1900c17a1115b1c12a0d261102441521d251dd0f36c143471b3152f2c4),(145,0xa16d0c157111391b10a0c23b0f21f151f8241b9103431331f1b2ed2e29d),(155,0x914c0c136101191a0eb0c2160f1fa151d4241960f31c132f81b2c62e277),
(165,0x812c0b117100fa190ce0c1f20e1d7141b1231740f2f5132d11b2a02d252),(175,0x810d0b0f80f0dd190b20c1cf0f1b41418f231530f2cf132ab1a27b2d22d),(185,0x90ef0a0dc0f0c1180980c1ad0f1921416e211340f2a9132861a2572c20a),(195,0x80d30a0c10e0a7160810c18c0e1721414e201160e285132621a2332c1e7),
(205,0x80b90a0a70d08f1406b0a16d0d153131301f0f90e2611223f1a2102a1c6),(215,0x80a00908f0c079130570a14e0d135121131e0de0e23e1221c191ee2a1a5),(225,0x7089090790b065110460a1300d118120f71d0c40e21c121fa191cd2a185),(235,0x7074080650b0520f0370a1140c0fc110dc1c0ab0d1fb111da181ad28167),
(245,0x6061070540a0420d02b0a0f80d0e1110c31b0940e1da111ba1818e28149),(255,0x505006044080350b020090df0c0c8100ab1907f0e1ba1119b171702612d),(265,0x5041060360702909018090c60b0b10f0951706c0d19c1017d1715325112),(275,0x40340402b0502007012080af0a09b0e0811605a0d17e1016016137250f7),
(285,0x302904021050180600d080990a0860d06e1304b0d1610f1441511c230df),(295,0x302004019040120400a080850a0730c05d1203d0d1450f12915102220c7),(305,0x2019030130300d0300707073090620b04e100310c12b0e10f150e9200b1),(315,0x20130300e0200a0200506062080530a0400e0270b1110e0f6130d21e09c),
(325,0x200e0200b02007010040605307045080350c01f0b0f80e0de120bc1d088),(335,0x100b01008020050100305045060390702b0a0180b0e10d0c8120a71c076),(345,0x1008010060100401002050390502f07022080130a0cb0d0b21109319066),(355,0x10060100401003010010402f050260601b0600f0a0b50c09f1008118057),
(365,0x5010030100200001040260401e040160600b090a20b08c0e0711504a),(375,0x10030100201001010000301f0401804011040090908f0a07b0e0611303e),(385,0x300002000010100003019030130300d030070807e0a06b0c05411034),(395,0x2010010000100000020140300f0300a030050806e0905d0c0470f02b),
(405,0x1001000010100000000020100200c020080200407060080500a03c0e023),(415,0x10000100000000000100d0100a02006020030605308044090330c01d),(425,0x10000000000000000100a010080100502002060470703a0802a0a018),(435,0x1000000000000000000010080100601004010020503d060310702309013),
(445,0x100601005010030100105033050290601d07010),(455,0x10050000401002010010502b05022050180600d),(465,0x1004000030000200001030250401d040140500a),(475,0x10030100201001010000301f030180401005008),
(485,0x30000200001010000201a030140300e03007),(495,0x201001000010000003015030100300b02006),(505,0x2000010000100000020120200e0200903004),(515,0x10000101000000000200f0200b0100802004),
(525,0x10000100000000000200c020090200602003),(535,0x10000000000000000200a010080100502002),(545,0x100000000000000000001009010060100401002),(555,0x1007010050100301001),
(565,0x1006010040100301001)] = true := by
  decide +kernel

private def c11_1 : run g11 11 4096 256 cl11 575 [
(575,0x1005000040100201001),(585,0x1004010030000200001),(595,0x1003010020100101000),(605,0x3000020100101000),
(615,0x1002000020000101000),(625,0x2010010000100000),(635,0x2000010000100000),(645,0x1000010100000000),
(655,0x1000010000000000),(665,0x1010000000000000),(675,0x1000000000000000),(685,0x1000000000000000000),
(695,0x0)] = true := by
  decide +kernel

private theorem q11_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 705) :
    ∃ S T w, rowb (g11 d) 11 S T d cl11 w = true := by
  rcases Nat.lt_or_ge d 575 with hx0_2 | hx0_2
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 57 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
    exact run_sound _ 5 k c11_0 hk
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 575 + 10 * k := ⟨(d - 575) / 10, by omega, by omega⟩
    exact run_sound _ 575 k c11_1 hk

theorem r11 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((11 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 11 a d) (h2 : pr 11 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 11 a d) := by
  have hd : d < 705 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g11 d) 11 S T d cl11 w = true := by
    exact q11_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e11 cov11 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g12 (d a : ℕ) : ℕ := (((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))

theorem e12 (d a : ℕ) : g12 d a = pr 12 a d := by
  change _ = ((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl12 : List (ℕ × ℕ) := [(35, 6), (34, 6), (33, 6)]

theorem cov12 : Cov 12 32 3 cl12 := by
  unfold Cov cl12
  decide +kernel

private def c12_0 : run g12 12 4096 256 cl12 5 [
(5,0x71ff09271002d9),(15,0x71ca0823c0a2c6),(25,0x7198082090a292),(35,0x6168081d70a25f),
(45,0x613a081a80a22e),(55,0x610e0817a0a1ff),(65,0x60e50814e0a1d1),(75,0x60be081240a1a5),
(85,0x509b070fd0917b),(95,0x507a070d809152),(105,0x505d070b50912b),(115,0x50430709408106),
(125,0x302e06077090e2),(135,0x301d0605c080c1),(145,0x201105045080a2),(155,0x100a0403107086),
(165,0x1005040210706c),(175,0x30201606055),(185,0x10200d05041),(195,0x10000100804030),
(205,0x504022),(215,0x303017),(225,0x100102010),(235,0x10200a),
(245,0x1007),(255,0x1004),(265,0x3),(275,0x2),
(285,0x1),(295,0x1),(305,0x0)] = true := by
  decide +kernel

private theorem q12_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 315) :
    ∃ S T w, rowb (g12 d) 12 S T d cl12 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 31 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c12_0 hk

theorem r12 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((12 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 12 a d) (h2 : pr 12 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 12 a d) := by
  have hd : d < 315 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g12 d) 12 S T d cl12 w = true := by
    exact q12_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e12 cov12 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g13 (d a : ℕ) : ℕ := ((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))

theorem e13 (d a : ℕ) : g13 d a = pr 13 a d := by
  change _ = (((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl13 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov13 : Cov 13 32 3 cl13 := by
  unfold Cov cl13
  decide +kernel

private def c13_0 : run g13 13 4096 256 cl13 5 [
(5,0x31360412e061240a113041770416f071620c14e041c6061bb081ad0e195),(15,0x30fe040f6060ec090dc0313f051360712a0c1160418d06182081740e15c),(25,0x30ca040c3060b90a0a90310a05101070f50b0e2041570614c0813e0d127),(35,0x309b040940508b0807c040d8050d0060c50b0b205123061190810b0d0f5),
(45,0x20710406a0506108054030ab040a3060980a086040f3060e9070dc0d0c6),(55,0x304b030460403e07032040810407a050700a05f040c6050bd070b00c09b),(65,0x202d0202803022060180305c030560504c0803e0409d05094060880b074),(75,0x1016020120200e030090203d030370402f07023030780506f060640a052),
(85,0x1008010060100401002020230201f0301905010030560404f0604409035),(95,0x1002000020000101000020110200e0200a020060203a040330402b0701e),(105,0x100000000000000000001007010050100401002020230201e040170400f),(115,0x1002000020000101000010130200f0200b03006),
(125,0x100000000000000001009010070100501002),(135,0x4000030000200001),(145,0x1001000010100000000),(155,0x0)] = true := by
  decide +kernel

private theorem q13_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 165) :
    ∃ S T w, rowb (g13 d) 13 S T d cl13 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c13_0 hk

theorem r13 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((13 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 13 a d) (h2 : pr 13 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 13 a d) := by
  have hd : d < 165 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g13 d) 13 S T d cl13 w = true := by
    exact q13_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e13 cov13 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g14 (d a : ℕ) : ℕ := (((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))

theorem e14 (d a : ℕ) : g14 d a = pr 14 a d := by
  change _ = ((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl14 : List (ℕ × ℕ) := [(35, 4), (35, 6), (34, 4), (34, 6), (33, 4), (33, 6)]

theorem cov14 : Cov 14 32 3 cl14 := by
  unfold Cov cl14
  decide +kernel

private def c14_0 : run g14 14 4096 256 cl14 5 [
(5,0x30bb040b5030e2040db0311105108),(15,0x20820307c030a8040a1030d5050cc),(25,0x30500304b020740406d0309f04097),(35,0x20280202402047030410306f04067),
(45,0x100d0100a020230301e030450403e),(55,0x2000010200b01009020240301e),(65,0x2000010200d0200a),(75,0x100300002),
(85,0x0)] = true := by
  decide +kernel

private theorem q14_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 95) :
    ∃ S T w, rowb (g14 d) 14 S T d cl14 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 9 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c14_0 hk

theorem r14 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((14 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 14 a d) (h2 : pr 14 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 14 a d) := by
  have hd : d < 95 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g14 d) 14 S T d cl14 w = true := by
    exact q14_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e14 cov14 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g15 (d a : ℕ) : ℕ := ((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))

theorem e15 (d a : ℕ) : g15 d a = pr 15 a d := by
  change _ = (((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl15 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov15 : Cov 15 32 3 cl15 := by
  unfold Cov cl15
  decide +kernel

private def c15_0 : run g15 15 4096 256 cl15 5 [
(5,0x107a02077020730306d01094020900208c04084020b2020ae030a80609f),(15,0x20400103e0203a040340205802055020510504901075020710306c05063),(25,0x101501013010110200d0102901026020220401c020410203e0303904032),(35,0x1001000010000100000010090000801006020030101a02017020140300f),
(45,0x1004010030100201001)] = true := by
  decide +kernel

private theorem q15_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 55) :
    ∃ S T w, rowb (g15 d) 15 S T d cl15 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c15_0 hk

theorem r15 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((15 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 15 a d) (h2 : pr 15 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 15 a d) := by
  have hd : d < 55 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g15 d) 15 S T d cl15 w = true := by
    exact q15_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e15 cov15 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g16 (d a : ℕ) : ℕ := (((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))

theorem e16 (d a : ℕ) : g16 d a = pr 16 a d := by
  change _ = ((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl16 : List (ℕ × ℕ) := [(35, 6), (34, 6), (33, 6)]

theorem cov16 : Cov 16 32 3 cl16 := by
  unfold Cov cl16
  decide +kernel

private def c16_0 : run g16 16 4096 256 cl16 5 [
(5,0x104c0105d01071),(15,0x10160102401035),(25,0x30100b)] = true := by
  decide +kernel

private theorem q16_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 35) :
    ∃ S T w, rowb (g16 d) 16 S T d cl16 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 3 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c16_0 hk

theorem r16 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((16 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 16 a d) (h2 : pr 16 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 16 a d) := by
  have hd : d < 35 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g16 d) 16 S T d cl16 w = true := by
    exact q16_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e16 cov16 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g17 (d a : ℕ) : ℕ := ((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))

theorem e17 (d a : ℕ) : g17 d a = pr 17 a d := by
  change _ = (((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl17 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov17 : Cov 17 32 3 cl17 := by
  unfold Cov cl17
  decide +kernel

private def c17_0 : run g17 17 4096 256 cl17 5 [
(5,0x1031010300102e0202b0103d0103c02039020360104b010490104702043),(15,0x30000201001000010000900008010060100501012010110100f0200c)] = true := by
  decide +kernel

private theorem q17_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 25) :
    ∃ S T w, rowb (g17 d) 17 S T d cl17 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c17_0 hk

theorem r17 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((17 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 17 a d) (h2 : pr 17 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 17 a d) := by
  have hd : d < 25 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g17 d) 17 S T d cl17 w = true := by
    exact q17_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e17 cov17 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g18 (d a : ℕ) : ℕ := (((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))).mul (a.add (Nat.mul 17 d))

theorem e18 (d a : ℕ) : g18 d a = pr 18 a d := by
  change _ = ((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl18 : List (ℕ × ℕ) := [(35, 4), (35, 6), (34, 4), (34, 6), (33, 4), (33, 6)]

theorem cov18 : Cov 18 32 3 cl18 := by
  unfold Cov cl18
  decide +kernel

private def c18_0 : run g18 18 4096 256 cl18 5 [
(5,0x101c0101b00025010230002f0102d),(15,0x101000)] = true := by
  decide +kernel

private theorem q18_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 25) :
    ∃ S T w, rowb (g18 d) 18 S T d cl18 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c18_0 hk

theorem r18 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((18 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 18 a d) (h2 : pr 18 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 18 a d) := by
  have hd : d < 25 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g18 d) 18 S T d cl18 w = true := by
    exact q18_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e18 cov18 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g19 (d a : ℕ) : ℕ := ((((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))).mul (a.add (Nat.mul 17 d))).mul (a.add (Nat.mul 18 d))

theorem e19 (d a : ℕ) : g19 d a = pr 19 a d := by
  change _ = (((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl19 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov19 : Cov 19 32 3 cl19 := by
  unfold Cov cl19
  decide +kernel

private def c19_0 : run g19 19 4096 256 cl19 5 [
(5,0x100000f0100e0100c000160001500014010120001d0001c0001b02018)] = true := by
  decide +kernel

private theorem q19_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 15) :
    ∃ S T w, rowb (g19 d) 19 S T d cl19 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 1 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c19_0 hk

theorem r19 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((19 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 19 a d) (h2 : pr 19 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 19 a d) := by
  have hd : d < 15 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g19 d) 19 S T d cl19 w = true := by
    exact q19_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e19 cov19 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g20 (d a : ℕ) : ℕ := (((((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))).mul (a.add (Nat.mul 17 d))).mul (a.add (Nat.mul 18 d))).mul (a.add (Nat.mul 19 d))

theorem e20 (d a : ℕ) : g20 d a = pr 20 a d := by
  change _ = ((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl20 : List (ℕ × ℕ) := [(35, 6), (34, 6), (33, 6)]

theorem cov20 : Cov 20 32 3 cl20 := by
  unfold Cov cl20
  decide +kernel

private def c20_0 : run g20 20 4096 256 cl20 5 [
(5,0x60000a0000f)] = true := by
  decide +kernel

private theorem q20_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 15) :
    ∃ S T w, rowb (g20 d) 20 S T d cl20 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 1 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c20_0 hk

theorem r20 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((20 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 20 a d) (h2 : pr 20 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 20 a d) := by
  have hd : d < 15 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g20 d) 20 S T d cl20 w = true := by
    exact q20_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e20 cov20 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g21 (d a : ℕ) : ℕ := ((((((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))).mul (a.add (Nat.mul 17 d))).mul (a.add (Nat.mul 18 d))).mul (a.add (Nat.mul 19 d))).mul (a.add (Nat.mul 20 d))

theorem e21 (d a : ℕ) : g21 d a = pr 21 a d := by
  change _ = (((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl21 : List (ℕ × ℕ) := [(35, 2), (35, 4), (35, 6), (35, 8), (34, 2), (34, 4), (34, 6), (34, 8), (33, 2), (33, 4), (33, 6), (33, 8)]

theorem cov21 : Cov 21 32 3 cl21 := by
  unfold Cov cl21
  decide +kernel

private def c21_0 : run g21 21 4096 256 cl21 5 [
(5,0x10000101000000000000300003010020000200006000060100501004)] = true := by
  decide +kernel

private theorem q21_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 15) :
    ∃ S T w, rowb (g21 d) 21 S T d cl21 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 1 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c21_0 hk

theorem r21 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((21 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 21 a d) (h2 : pr 21 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 21 a d) := by
  have hd : d < 15 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g21 d) 21 S T d cl21 w = true := by
    exact q21_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e21 cov21 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

def g22 (d a : ℕ) : ℕ := (((((((((((((((((((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))).mul (a.add (Nat.mul 6 d))).mul (a.add (Nat.mul 7 d))).mul (a.add (Nat.mul 8 d))).mul (a.add (Nat.mul 9 d))).mul (a.add (Nat.mul 10 d))).mul (a.add (Nat.mul 11 d))).mul (a.add (Nat.mul 12 d))).mul (a.add (Nat.mul 13 d))).mul (a.add (Nat.mul 14 d))).mul (a.add (Nat.mul 15 d))).mul (a.add (Nat.mul 16 d))).mul (a.add (Nat.mul 17 d))).mul (a.add (Nat.mul 18 d))).mul (a.add (Nat.mul 19 d))).mul (a.add (Nat.mul 20 d))).mul (a.add (Nat.mul 21 d))

theorem e22 (d a : ℕ) : g22 d a = pr 22 a d := by
  change _ = ((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl22 : List (ℕ × ℕ) := [(35, 4), (35, 6), (34, 4), (34, 6), (33, 4), (33, 6)]

theorem cov22 : Cov 22 32 3 cl22 := by
  unfold Cov cl22
  decide +kernel

private def c22_0 : run g22 22 4096 256 cl22 5 [
(5,0x101000)] = true := by
  decide +kernel

private theorem q22_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 5 ≤ d) (hd : d < 15) :
    ∃ S T w, rowb (g22 d) 22 S T d cl22 w = true := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 1 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
  exact run_sound _ 5 k c22_0 hk

theorem r22 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((22 - 1) * d - 1) ^ 2) (h1 : 10 ^ 32 ≤ pr 22 a d) (h2 : pr 22 a d < 10 ^ 35) :
    ¬ IsPalindrome (pr 22 a d) := by
  have hd : d < 15 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g22 d) 22 S T d cl22 w = true := by
    exact q22_0 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e22 cov22 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro n a d hn ha hd10 ha5 hw P h1 h2 hpal
  change 10 ^ 32 ≤ ∏ i ∈ range n, (a + i * d) at h1
  change ∏ i ∈ range n, (a + i * d) < 10 ^ 35 at h2
  change IsPalindrome (∏ i ∈ range n, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  have hN : n < 23 := by
    by_contra hc
    have h3 : 10 ^ 35 ≤ pr 23 1 5 := by decide +kernel
    have h4 := (pr_mono_d 23 1 (show 5 ≤ d by omega)).trans
      ((pr_mono 23 d ha).trans (pr_mono_n a d ha (not_lt.mp hc)))
    omega
  have hn' : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r8 ha hd10 ha5 hw h1 h2 hpal
  · exact r9 ha hd10 ha5 hw h1 h2 hpal
  · exact r10 ha hd10 ha5 hw h1 h2 hpal
  · exact r11 ha hd10 ha5 hw h1 h2 hpal
  · exact r12 ha hd10 ha5 hw h1 h2 hpal
  · exact r13 ha hd10 ha5 hw h1 h2 hpal
  · exact r14 ha hd10 ha5 hw h1 h2 hpal
  · exact r15 ha hd10 ha5 hw h1 h2 hpal
  · exact r16 ha hd10 ha5 hw h1 h2 hpal
  · exact r17 ha hd10 ha5 hw h1 h2 hpal
  · exact r18 ha hd10 ha5 hw h1 h2 hpal
  · exact r19 ha hd10 ha5 hw h1 h2 hpal
  · exact r20 ha hd10 ha5 hw h1 h2 hpal
  · exact r21 ha hd10 ha5 hw h1 h2 hpal
  · exact r22 ha hd10 ha5 hw h1 h2 hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.result
