import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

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

def g6 (d a : ℕ) : ℕ := (((((a).mul (a.add (Nat.mul 1 d))).mul (a.add (Nat.mul 2 d))).mul (a.add (Nat.mul 3 d))).mul (a.add (Nat.mul 4 d))).mul (a.add (Nat.mul 5 d))

theorem e6 (d a : ℕ) : g6 d a = pr 6 a d := by
  change _ = ((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

def cl6 : List (ℕ × ℕ) := [(28, 4), (28, 6)]

theorem cov6 : Cov 6 27 1 cl6 := by
  unfold Cov cl6
  decide +kernel

private def c6_0 : run g6 6 65536 4096 cl6 10005 [
(10005,0x3f95271558488d),(10015,0x3f9525f557487c),(10025,0x3f9524d556486b),(10035,0x3f9523b5574859),
(10045,0x3f952295564848),(10055,0x3f952175564837),(10065,0x3f952055564825),(10075,0x3f951f35554814),
(10085,0x3f851e25554803),(10095,0x3f851d055447f2),(10105,0x3f851be55547e0),(10115,0x3f851ac55447cf)] = true := by
  decide +kernel

private def c6_1 : run g6 6 65536 4096 cl6 10125 [
(10125,0x3f8519a55347be),(10135,0x3f7518955347ad),(10145,0x3f75177553479b),(10155,0x3f75165553478a),
(10165,0x3f751535524779),(10175,0x3f651425524768),(10185,0x3f651305524756),(10195,0x3f6511e5524745),
(10205,0x3f6510c5514734),(10215,0x3f550fb5514723),(10225,0x3f550e95504712),(10235,0x3f550d75514700)] = true := by
  decide +kernel

private def c6_2 : run g6 6 65536 4096 cl6 10245 [
(10245,0x3f550c555046ef),(10255,0x3f450b455046de),(10265,0x3f450a254f46cd),(10275,0x3f5509054f46bc),
(10285,0x3f4507f54f46ab),(10295,0x3f4506d54e469a),(10305,0x3f4505b54e4689),(10315,0x3f3504a54e4677),
(10325,0x3f3503854e4666),(10335,0x3f3502654d4655),(10345,0x3f3501554d4644),(10355,0x3f3500354d4633)] = true := by
  decide +kernel

private def c6_3 : run g6 6 65536 4096 cl6 10365 [
(10365,0x3f34ff154c4622),(10375,0x3f24fe054c4611),(10385,0x3f24fce54c4600),(10395,0x3f24fbd54b45ef),
(10405,0x3f24fab54b45de),(10415,0x3f24f9954b45cd),(10425,0x3f14f8854a45bc),(10435,0x3f14f7654a45ab),
(10445,0x3f14f6554a459a),(10455,0x3f14f535494589),(10465,0x3f04f425494578),(10475,0x3f04f305494567)] = true := by
  decide +kernel

private def c6_4 : run g6 6 65536 4096 cl6 10485 [
(10485,0x3f04f1f5484556),(10495,0x3f04f0d5484545),(10505,0x3ef4efc5484534),(10515,0x3f04eea5484523),
(10525,0x3ef4ed95474512),(10535,0x3ef4ec75474501),(10545,0x3ee4eb654644f1),(10555,0x3ef4ea454644e0),
(10565,0x3ee4e9354644cf),(10575,0x3ee4e8154544be),(10585,0x3ee4e7054544ad),(10595,0x3ee4e5e545449c)] = true := by
  decide +kernel

private def c6_5 : run g6 6 65536 4096 cl6 10605 [
(10605,0x3ee4e4d545448b),(10615,0x3ed4e3c545447a),(10625,0x3ed4e2a543446a),(10635,0x3ed4e195434459),
(10645,0x3ed4e075434448),(10655,0x3ec4df65434437),(10665,0x3ec4de55434426),(10675,0x3ec4dd35424416),
(10685,0x3ec4dc25424405),(10695,0x3ec4db054243f4),(10705,0x3ec4d9f54143e3),(10715,0x3eb4d8e54143d2)] = true := by
  decide +kernel

private def c6_6 : run g6 6 65536 4096 cl6 10725 [
(10725,0x3eb4d7c54043c2),(10735,0x3eb4d6b54043b1),(10745,0x3ea4d5a54043a0),(10755,0x3eb4d4853f4390),
(10765,0x3ea4d3753f437f),(10775,0x3ea4d2653f436e),(10785,0x3ea4d1453f435d),(10795,0x3ea4d0353e434d),
(10805,0x3e94cf253e433c),(10815,0x3e94ce153e432b),(10825,0x3e94ccf53d431b),(10835,0x3e94cbe53d430a)] = true := by
  decide +kernel

private def c6_7 : run g6 6 65536 4096 cl6 10845 [
(10845,0x3e84cad53d42f9),(10855,0x3e84c9c53c42e9),(10865,0x3e84c8a53c42d8),(10875,0x3e84c7953c42c7),
(10885,0x3e84c6853b42b7),(10895,0x3e74c5753b42a6),(10905,0x3e74c4653a4296),(10915,0x3e74c3453a4285),
(10925,0x3e74c2353a4274),(10935,0x3e74c125394264),(10945,0x3e64c0153a4253),(10955,0x3e64bf05394243)] = true := by
  decide +kernel

private def c6_8 : run g6 6 65536 4096 cl6 10965 [
(10965,0x3e54bdf5394232),(10975,0x3e64bcd5384222),(10985,0x3e64bbc5384211),(10995,0x3e54bab5374201),
(11005,0x3e54b9a53741f0),(11015,0x3e54b8953641e0),(11025,0x3e44b7853741cf),(11035,0x3e44b6753641bf),
(11045,0x3e44b5653641ae),(11055,0x3e34b45535419e),(11065,0x3e44b33535418d),(11075,0x3e44b22535417d)] = true := by
  decide +kernel

private def c6_9 : run g6 6 65536 4096 cl6 11085 [
(11085,0x3e44b11535416c),(11095,0x3e34b00534415c),(11105,0x3e34aef534414b),(11115,0x3e34ade533413b),
(11125,0x3e34acd533412b),(11135,0x3e24abc533411a),(11145,0x3e24aab532410a),(11155,0x3e24a9a53240f9),
(11165,0x3e24a8953240e9),(11175,0x3e14a7853140d9),(11185,0x3e14a6753140c8),(11195,0x3e14a5653140b8)] = true := by
  decide +kernel

private def c6_10 : run g6 6 65536 4096 cl6 11205 [
(11205,0x3e14a4553040a8),(11215,0x3e14a345304097),(11225,0x3e14a235304087),(11235,0x3e04a1252f4077),
(11245,0x3e04a0152f4066),(11255,0x3df49f152f4056),(11265,0x3df49e052e4046),(11275,0x3df49cf52e4035),
(11285,0x3df49be52e4025),(11295,0x3df49ad52d4015),(11305,0x3de499c52c4005),(11315,0x3de498b52d3ff4)] = true := by
  decide +kernel

private def c6_11 : run g6 6 65536 4096 cl6 11325 [
(11325,0x3de497a52c3fe4),(11335,0x3de496952c3fd4),(11345,0x3dd495952b3fc4),(11355,0x3dd494852c3fb3),
(11365,0x3dd493752b3fa3),(11375,0x3dd492652a3f93),(11385,0x3dd491552a3f83),(11395,0x3dd49045293f73),
(11405,0x3dc48f45293f63),(11415,0x3dc48e35293f52),(11425,0x3dc48d25293f42),(11435,0x3dc48c15283f32)] = true := by
  decide +kernel

private def c6_12 : run g6 6 65536 4096 cl6 11445 [
(11445,0x3dc48b05283f22),(11455,0x3db48a05273f12),(11465,0x3db488f5273f02),(11475,0x3db487e5263ef2),
(11485,0x3db486d5273ee1),(11495,0x3da485d5263ed1),(11505,0x3da484c5263ec1),(11515,0x3da483b5263eb1),
(11525,0x3d9482b5253ea1),(11535,0x3d9481a5253e91),(11545,0x3d948095243e81),(11555,0x3d947f85243e71)] = true := by
  decide +kernel

private def c6_13 : run g6 6 65536 4096 cl6 11565 [
(11565,0x3d847e85233e61),(11575,0x3d847d75233e51),(11585,0x3d847c65233e41),(11595,0x3d847b65223e31),
(11605,0x3d847a55223e21),(11615,0x3d847945223e11),(11625,0x3d747845213e01),(11635,0x3d747735213df1),
(11645,0x3d647635213de1),(11655,0x3d647525203dd1),(11665,0x3d747415203dc1),(11675,0x3d647315203db1)] = true := by
  decide +kernel

private def c6_14 : run g6 6 65536 4096 cl6 11685 [
(11685,0x3d6472051f3da1),(11695,0x3d5471051f3d91),(11705,0x3d546ff51f3d81),(11715,0x3d546ee51e3d71),
(11725,0x3d546de51d3d62),(11735,0x3d546cd51d3d52),(11745,0x3d446bd51d3d42),(11755,0x3d446ac51c3d32),
(11765,0x3d4469c51c3d22),(11775,0x3d4468b51c3d12),(11785,0x3d3467b51c3d02),(11795,0x3d3466a51b3cf3)] = true := by
  decide +kernel

private def c6_15 : run g6 6 65536 4096 cl6 11805 [
(11805,0x3d3465a51a3ce3),(11815,0x3d3464951a3cd3),(11825,0x3d2463951a3cc3),(11835,0x3d3462851a3cb3),
(11845,0x3d246185193ca4),(11855,0x3d246075193c94),(11865,0x3d145f75183c84),(11875,0x3d145e75183c74),
(11885,0x3d145d65183c64),(11895,0x3d045c65173c55),(11905,0x3d145b55173c45),(11915,0x3d045a55173c35)] = true := by
  decide +kernel

private def c6_16 : run g6 6 65536 4096 cl6 11925 [
(11925,0x3d045955173c25),(11935,0x3d045845163c16),(11945,0x3cf45745153c06),(11955,0x3d045635153bf6),
(11965,0x3cf45535143be7),(11975,0x3ce45435143bd7),(11985,0x3cf45325143bc7),(11995,0x3ce45225133bb8),
(12005,0x3ce45125133ba8),(12015,0x3ce45015133b98),(12025,0x3ce44f15123b89),(12035,0x3cd44e15123b79)] = true := by
  decide +kernel

private def c6_17 : run g6 6 65536 4096 cl6 12045 [
(12045,0x3ce44d05113b6a),(12055,0x3cd44c05113b5a),(12065,0x3cc44b05113b4a),(12075,0x3cc44a05103b3b),
(12085,0x3cc448f5103b2b),(12095,0x3cc447f50f3b1c),(12105,0x3cb446f50f3b0c),(12115,0x3cb445f50f3afc),
(12125,0x3cb444e50e3aed),(12135,0x3cb443e50f3add),(12145,0x3cb442e50e3ace),(12155,0x3ca441e50e3abe)] = true := by
  decide +kernel

private def c6_18 : run g6 6 65536 4096 cl6 12165 [
(12165,0x3cb440d50d3aaf),(12175,0x3ca43fd50d3a9f),(12185,0x3ca43ed50c3a90),(12195,0x3c943dd50c3a80),
(12205,0x3c943cd50b3a71),(12215,0x3c843bd50b3a61),(12225,0x3c943ac50b3a52),(12235,0x3c9439c50b3a42),
(12245,0x3c8438c50a3a33),(12255,0x3c8437c5093a24),(12265,0x3c8436c5093a14),(12275,0x3c7435c5083a05)] = true := by
  decide +kernel

private def c6_19 : run g6 6 65536 4096 cl6 12285 [
(12285,0x3c7434c50939f5),(12295,0x3c6433c50839e6),(12305,0x3c7432b50739d7),(12315,0x3c7431b50739c7),
(12325,0x3c6430b50739b8),(12335,0x3c642fb50739a8),(12345,0x3c642eb5063999),(12355,0x3c642db505398a),
(12365,0x3c542cb506397a),(12375,0x3c542bb505396b),(12385,0x3c542ab504395c),(12395,0x3c4429b504394c)] = true := by
  decide +kernel

private def c6_20 : run g6 6 65536 4096 cl6 12405 [
(12405,0x3c4428b504393d),(12415,0x3c4427b503392e),(12425,0x3c4426b502391f),(12435,0x3c3425b503390f),
(12445,0x3c3424b5023900),(12455,0x3c3423b50138f1),(12465,0x3c3422b50138e2),(12475,0x3c3421b50138d2),
(12485,0x3c2420b50038c3),(12495,0x3c241fb50038b4),(12505,0x3c241eb4ff38a5),(12515,0x3c241db5003895)] = true := by
  decide +kernel

private def c6_21 : run g6 6 65536 4096 cl6 12525 [
(12525,0x3c141cc4ff3886),(12535,0x3c041bc4fe3877),(12545,0x3c041ac4fe3868),(12555,0x3c0419c4fd3859),
(12565,0x3c0418c4fd384a),(12575,0x3c0417c4fd383a),(12585,0x3c0416c4fd382b),(12595,0x3c0415c4fc381c),
(12605,0x3bf414d4fc380d),(12615,0x3be413d4fb37fe),(12625,0x3be412d4fa37ef),(12635,0x3be411d4fa37e0)] = true := by
  decide +kernel

private def c6_22 : run g6 6 65536 4096 cl6 12645 [
(12645,0x3be410d4f937d1),(12655,0x3be40fd4fa37c1),(12665,0x3bd40ee4fa37b2),(12675,0x3bd40de4f937a3),
(12685,0x3bd40ce4f93794),(12695,0x3bd40be4f83785),(12705,0x3bc40af4f83776),(12715,0x3bc409f4f73767),
(12725,0x3bc408f4f73758),(12735,0x3bc407f4f63749),(12745,0x3bb40704f6373a),(12755,0x3bb40604f6372b),
(12765,0x3bb40504f5371c)] = true := by
  decide +kernel

private def c6_23 : run g6 6 65536 4096 cl6 12775 [
(12775,0x3bb40404f5370d),(12785,0x3ba40314f436fe),(12795,0x3ba40214f436ef),(12805,0x3ba40114f436e0),
(12815,0x3b940024f336d1),(12825,0x3b93ff24f336c2),(12835,0x3b93fe24f236b4),(12845,0x3b83fd34f136a5),
(12855,0x3b93fc34f13696),(12865,0x3b93fb34f13687),(12875,0x3b83fa44f03678),(12885,0x3b83f944f03669),
(12895,0x3b73f854f0365a)] = true := by
  decide +kernel

private def c6_24 : run g6 6 65536 4096 cl6 12905 [
(12905,0x3b73f754f0364b),(12915,0x3b73f654ee363d),(12925,0x3b63f564ee362e),(12935,0x3b73f464ee361f),
(12945,0x3b63f374ee3610),(12955,0x3b63f274ed3601),(12965,0x3b53f184ed35f2),(12975,0x3b53f084ec35e4),
(12985,0x3b53ef84ec35d5),(12995,0x3b53ee94eb35c6),(13005,0x3b53ed94eb35b7),(13015,0x3b43eca4ea35a9),
(13025,0x3b43eba4ea359a)] = true := by
  decide +kernel

private def c6_25 : run g6 6 65536 4096 cl6 13035 [
(13035,0x3b43eab4ea358b),(13045,0x3b43e9b4ea357c),(13055,0x3b33e8c4e8356e),(13065,0x3b33e7c4e8355f),
(13075,0x3b33e6d4e83550),(13085,0x3b23e5e4e73542),(13095,0x3b23e4e4e73533),(13105,0x3b13e3f4e73524),
(13115,0x3b23e2f4e73515),(13125,0x3b13e204e63507),(13135,0x3b13e104e634f8),(13145,0x3b13e014e534ea),
(13155,0x3b03df24e434db)] = true := by
  decide +kernel

private def c6_26 : run g6 6 65536 4096 cl6 13165 [
(13165,0x3b03de24e434cc),(13175,0x3b03dd34e334be),(13185,0x3b03dc34e334af),(13195,0x3af3db44e334a0),
(13205,0x3af3da54e23492),(13215,0x3af3d954e23483),(13225,0x3ae3d864e13475),(13235,0x3ae3d774e13466),
(13245,0x3ae3d674e03458),(13255,0x3ae3d584e03449),(13265,0x3ad3d494df343b),(13275,0x3ae3d394df342c),
(13285,0x3ad3d2a4df341d)] = true := by
  decide +kernel

private def c6_27 : run g6 6 65536 4096 cl6 13295 [
(13295,0x3ac3d1b4df340f),(13305,0x3ac3d0c4df3400),(13315,0x3ac3cfc4de33f2),(13325,0x3ac3ced4dd33e4),
(13335,0x3ab3cde4dd33d5),(13345,0x3ab3ccf4dc33c7),(13355,0x3ab3cbf4dc33b8),(13365,0x3ab3cb04db33aa),
(13375,0x3aa3ca14db339b),(13385,0x3aa3c924da338d),(13395,0x3a93c834db337e),(13405,0x3aa3c734da3370),
(13415,0x3a93c644d93362)] = true := by
  decide +kernel

private def c6_28 : run g6 6 65536 4096 cl6 13425 [
(13425,0x3a93c554d93353),(13435,0x3a83c464d83345),(13445,0x3a83c374d83336),(13455,0x3a93c274d83328),
(13465,0x3a83c184d7331a),(13475,0x3a83c094d7330b),(13485,0x3a73bfa4d632fd),(13495,0x3a73beb4d532ef),
(13505,0x3a63bdc4d632e0),(13515,0x3a63bcd4d532d2),(13525,0x3a63bbe4d432c4),(13535,0x3a53baf4d332b6),
(13545,0x3a53ba04d432a7)] = true := by
  decide +kernel

private def c6_29 : run g6 6 65536 4096 cl6 13555 [
(13555,0x3a63b904d33299),(13565,0x3a53b814d2328b),(13575,0x3a53b724d3327c),(13585,0x3a53b634d2326e),
(13595,0x3a43b544d13260),(13605,0x3a43b454d13252),(13615,0x3a43b364d03244),(13625,0x3a33b274d03235),
(13635,0x3a33b184d03227),(13645,0x3a33b094cf3219),(13655,0x3a33afa4ce320b),(13665,0x3a23aeb4ce31fd),
(13675,0x3a23adc4ce31ee)] = true := by
  decide +kernel

private def c6_30 : run g6 6 65536 4096 cl6 13685 [
(13685,0x3a23acd4ce31e0),(13695,0x3a23abe4cd31d2),(13705,0x3a13aaf4cc31c4),(13715,0x3a03aa14cc31b6),
(13725,0x3a03a924cb31a8),(13735,0x3a03a834cb319a),(13745,0x3a03a744ca318c),(13755,0x39f3a654cb317d),
(13765,0x39f3a564ca316f),(13775,0x39f3a474c93161),(13785,0x39f3a384c93153),(13795,0x39f3a294c83145),
(13805,0x39f3a1a4c83137)] = true := by
  decide +kernel

private def c6_31 : run g6 6 65536 4096 cl6 13815 [
(13815,0x39d3a0c4c73129),(13825,0x39d39fd4c7311b),(13835,0x39d39ee4c6310d),(13845,0x39d39df4c630ff),
(13855,0x39d39d04c630f1),(13865,0x39c39c24c530e3),(13875,0x39c39b34c530d5),(13885,0x39c39a44c430c7),
(13895,0x39c39954c430b9),(13905,0x39b39864c330ab),(13915,0x39a39784c3309d),(13925,0x39a39694c3308f),
(13935,0x39a395a4c23081)] = true := by
  decide +kernel

private def c6_32 : run g6 6 65536 4096 cl6 13945 [
(13945,0x39a394b4c13074),(13955,0x399393d4c03066),(13965,0x399392e4c03058),(13975,0x399391f4c0304a),
(13985,0x39939104bf303c),(13995,0x39839024bf302e),(14005,0x39838f34bf3020),(14015,0x39838e44be3012),
(14025,0x39738d64bd3005),(14035,0x39738c74bd2ff7),(14045,0x39738b84bd2fe9),(14055,0x39638aa4bc2fdb),
(14065,0x396389b4bc2fcd)] = true := by
  decide +kernel

private def c6_33 : run g6 6 65536 4096 cl6 14075 [
(14075,0x397388c4bc2fbf),(14085,0x396387e4ba2fb2),(14095,0x396386f4ba2fa4),(14105,0x39538614ba2f96),
(14115,0x39538524ba2f88),(14125,0x39538434b92f7b),(14135,0x39438354b82f6d),(14145,0x39438264b82f5f),
(14155,0x39338184b82f51),(14165,0x39438094b72f44),(14175,0x39337fb4b72f36),(14185,0x39337ec4b62f28),
(14195,0x39237de4b52f1b)] = true := by
  decide +kernel

private def c6_34 : run g6 6 65536 4096 cl6 14205 [
(14205,0x39237cf4b52f0d),(14215,0x39137c14b52eff),(14225,0x39237b24b42ef2),(14235,0x39137a44b42ee4),
(14245,0x39137954b42ed6),(14255,0x39037874b22ec9),(14265,0x39037784b22ebb),(14275,0x390376a4b12eae),
(14285,0x390375b4b12ea0),(14295,0x38f374d4b12e92),(14305,0x38f373e4b02e85),(14315,0x38f37304b02e77),
(14325,0x38f37214af2e6a)] = true := by
  decide +kernel

private def c6_35 : run g6 6 65536 4096 cl6 14335 [
(14335,0x38e37134af2e5c),(14345,0x38d37054af2e4e),(14355,0x38e36f64ae2e41),(14365,0x38d36e84ae2e33),
(14375,0x38d36d94ad2e26),(14385,0x38d36cb4ad2e18),(14395,0x38c36bd4ac2e0b),(14405,0x38c36ae4ac2dfd),
(14415,0x38c36a04ab2df0),(14425,0x38b36924ab2de2),(14435,0x38b36834aa2dd5),(14445,0x38b36754a92dc8),
(14455,0x38a36674a92dba)] = true := by
  decide +kernel

private def c6_36 : run g6 6 65536 4096 cl6 14465 [
(14465,0x38b36584a82dad),(14475,0x38a364a4a82d9f),(14485,0x389363c4a72d92),(14495,0x389362e4a72d84),
(14505,0x389361f4a72d77),(14515,0x38936114a62d6a),(14525,0x38836034a62d5c),(14535,0x38835f54a52d4f),
(14545,0x38835e64a52d41),(14555,0x38735d84a42d34),(14565,0x38735ca4a32d27),(14575,0x38635bc4a42d19),
(14585,0x38735ad4a32d0c)] = true := by
  decide +kernel

private def c6_37 : run g6 6 65536 4096 cl6 14595 [
(14595,0x386359f4a22cff),(14605,0x38635914a12cf2),(14615,0x38535834a12ce4),(14625,0x38535754a12cd7),
(14635,0x38435674a02cca),(14645,0x38535584a02cbc),(14655,0x385354a49f2caf),(14665,0x384353c49f2ca2),
(14675,0x384352e49e2c95),(14685,0x383352049e2c87),(14695,0x383351249d2c7a),(14705,0x382350449d2c6d),
(14715,0x38234f649c2c60)] = true := by
  decide +kernel

private def c6_38 : run g6 6 65536 4096 cl6 14725 [
(14725,0x38234e849b2c53),(14735,0x38234d949c2c45),(14745,0x38234cb49b2c38),(14755,0x38134bd49a2c2b),
(14765,0x38134af49a2c1e),(14775,0x38134a14992c11),(14785,0x38034934982c04),(14795,0x38034854992bf6),
(14805,0x38034774982be9),(14815,0x37f34694982bdc),(14825,0x37f345b4972bcf),(14835,0x37f344d4962bc2),
(14845,0x37e343f4962bb5)] = true := by
  decide +kernel

private def c6_39 : run g6 6 65536 4096 cl6 14855 [
(14855,0x37e34314952ba8),(14865,0x37e34234952b9b),(14875,0x37e34154942b8e),(14885,0x37d34074932b81),
(14895,0x37d33f94932b74),(14905,0x37c33ec4922b67),(14915,0x37c33de4922b5a),(14925,0x37b33d04912b4d),
(14935,0x37b33c24912b40),(14945,0x37b33b44902b33),(14955,0x37b33a64902b26),(14965,0x37a339848f2b19),
(14975,0x37a338a48f2b0c),(14985,0x37a337c48e2aff)] = true := by
  decide +kernel

private def c6_40 : run g6 6 65536 4096 cl6 14995 [
(14995,0x379336f48e2af2),(15005,0x379336148e2ae5),(15015,0x379335348d2ad8),(15025,0x378334548d2acb),
(15035,0x378333748c2abe),(15045,0x378332948c2ab1),(15055,0x377331c48c2aa4),(15065,0x377330e48a2a98),
(15075,0x377330048a2a8b),(15085,0x37732f24892a7e),(15095,0x37632e54892a71),(15105,0x37632d74892a64),
(15115,0x37532c94882a57),(15125,0x37532bb4872a4b)] = true := by
  decide +kernel

private def c6_41 : run g6 6 65536 4096 cl6 15135 [
(15135,0x37432ae4872a3e),(15145,0x37432a04862a31),(15155,0x37432924862a24),(15165,0x37432844862a17),
(15175,0x37332774842a0b),(15185,0x373326948429fe),(15195,0x373325b48429f1),(15205,0x372324e48429e4),
(15215,0x372324048229d8),(15225,0x372323248229cb),(15235,0x371322548229be),(15245,0x371321748229b1),
(15255,0x371320948029a5),(15265,0x37031fc4802998)] = true := by
  decide +kernel

private def c6_42 : run g6 6 65536 4096 cl6 15275 [
(15275,0x37031ee480298b),(15285,0x36f31e147f297f),(15295,0x37031d347f2972),(15305,0x37031c547e2965),
(15315,0x36f31b847d2959),(15325,0x36f31aa47d294c),(15335,0x36e319d47d293f),(15345,0x36e318f47c2933),
(15355,0x36d318247c2926),(15365,0x36d317447b291a),(15375,0x36c316747b290d),(15385,0x36d31594792901),
(15395,0x36c314c47928f4),(15405,0x36c313e47928e7)] = true := by
  decide +kernel

private def c6_43 : run g6 6 65536 4096 cl6 15415 [
(15415,0x36b313147828db),(15425,0x36b312347828ce),(15435,0x36a311647728c2),(15445,0x36b310847728b5),
(15455,0x36a30fb47628a9),(15465,0x36a30ed476289c),(15475,0x36930e04752890),(15485,0x36a30d24752883),
(15495,0x36930c54742877),(15505,0x36830b8474286a),(15515,0x36830aa473285e),(15525,0x368309d4732851),
(15535,0x368308f4722845),(15545,0x36730824712839)] = true := by
  decide +kernel

private def c6_44 : run g6 6 65536 4096 cl6 15555 [
(15555,0x3663075471282c),(15565,0x36730674702820),(15575,0x366305a4702813),(15585,0x365304d46f2807),
(15595,0x366303f46e27fb),(15605,0x365303246e27ee),(15615,0x364302546e27e2),(15625,0x365301746d27d6),
(15635,0x364300a46d27c9),(15645,0x3632ffd46c27bd),(15655,0x3632ff046b27b1),(15665,0x3632fe246b27a4),
(15675,0x3632fd546a2798),(15685,0x3622fc846a278c)] = true := by
  decide +kernel

private def c6_45 : run g6 6 65536 4096 cl6 15695 [
(15695,0x3622fba46a277f),(15705,0x3622fad4692773),(15715,0x3612fa04682767),(15725,0x3612f93467275b),
(15735,0x3602f86468274e),(15745,0x3612f784672742),(15755,0x3602f6b4662736),(15765,0x35f2f5e465272a),
(15775,0x35f2f51464271e),(15785,0x35e2f444652711),(15795,0x35e2f374642705),(15805,0x35e2f2946326f9),
(15815,0x35e2f1c46326ed),(15825,0x35d2f0f46226e1)] = true := by
  decide +kernel

private def c6_46 : run g6 6 65536 4096 cl6 15835 [
(15835,0x35d2f0246226d4),(15845,0x35d2ef546126c8),(15855,0x35c2ee846126bc),(15865,0x35c2edb46026b0),
(15875,0x35b2ece45f26a4),(15885,0x35c2ec045f2698),(15895,0x35b2eb345e268c),(15905,0x35b2ea645e2680),
(15915,0x35b2e9945d2674),(15925,0x35a2e8c45c2668),(15935,0x35a2e7f45c265c),(15945,0x3592e7245c264f),
(15955,0x3592e6545c2643),(15965,0x3592e5845b2637)] = true := by
  decide +kernel

private def c6_47 : run g6 6 65536 4096 cl6 15975 [
(15975,0x3582e4b45a262b),(15985,0x3582e3e45a261f),(15995,0x3582e314592613),(16005,0x3572e244592607),
(16015,0x3572e1745825fb),(16025,0x3572e0a45825ef),(16035,0x3562dfd45625e4),(16045,0x3562df045625d8),
(16055,0x3562de345525cc),(16065,0x3542dd745525c0),(16075,0x3542dca45425b4),(16085,0x3542dbd45425a8),
(16095,0x3542db0453259c),(16105,0x3532da34532590)] = true := by
  decide +kernel

private def c6_48 : run g6 6 65536 4096 cl6 16115 [
(16115,0x3532d964522584),(16125,0x3532d894522578),(16135,0x3532d7c452256c),(16145,0x3522d704502561),
(16155,0x3512d634502555),(16165,0x3512d5644f2549),(16175,0x3512d4944f253d),(16185,0x3512d3c44f2531),
(16195,0x3512d2f44d2526),(16205,0x34f2d2344d251a),(16215,0x34f2d1644d250e),(16225,0x34f2d0944c2502),
(16235,0x34f2cfc44c24f6),(16245,0x34f2cef44b24eb)] = true := by
  decide +kernel

private def c6_49 : run g6 6 65536 4096 cl6 16255 [
(16255,0x34e2ce344a24df),(16265,0x34e2cd644a24d3),(16275,0x34e2cc944a24c7),(16285,0x34d2cbd44824bc),
(16295,0x34c2cb044824b0),(16305,0x34c2ca344824a4),(16315,0x34c2c964472499),(16325,0x34b2c8a446248d),
(16335,0x34b2c7d4462481),(16345,0x34b2c704452476),(16355,0x34a2c64445246a),(16365,0x34a2c57444245e),
(16375,0x34a2c4a4432453),(16385,0x3492c3e4432447)] = true := by
  decide +kernel

private def c6_50 : run g6 6 65536 4096 cl6 16395 [
(16395,0x3492c31443243b),(16405,0x3492c244422430),(16415,0x3482c184412424),(16425,0x3482c0b4402419),
(16435,0x3472bff440240d),(16445,0x3472bf243f2402),(16455,0x3472be543f23f6),(16465,0x3462bd943f23ea),
(16475,0x3462bcc43e23df),(16485,0x3452bc043e23d3),(16495,0x3462bb343c23c8),(16505,0x3452ba743c23bc),
(16515,0x3452b9a43b23b1),(16525,0x3442b8e43b23a5),(16535,0x3442b8143a239a)] = true := by
  decide +kernel

private def c6_51 : run g6 6 65536 4096 cl6 16545 [
(16545,0x3432b7543a238e),(16555,0x3432b684392383),(16565,0x3422b5c4392377),(16575,0x3432b4f438236c),
(16585,0x3422b434372361),(16595,0x3422b364372355),(16605,0x3412b2a436234a),(16615,0x3412b1d436233e),
(16625,0x3412b114352333),(16635,0x3402b054342328),(16645,0x3402af8434231c),(16655,0x33f2aec4332311),
(16665,0x33f2adf4322306),(16675,0x33f2ad343222fa),(16685,0x33e2ac743122ef)] = true := by
  decide +kernel

private def c6_52 : run g6 6 65536 4096 cl6 16695 [
(16695,0x33e2aba43122e4),(16705,0x33d2aae43122d8),(16715,0x33d2aa243022cd),(16725,0x33d2a9542f22c2),
(16735,0x33c2a8942f22b6),(16745,0x33c2a7d42e22ab),(16755,0x33c2a7042d22a0),(16765,0x33b2a6442d2294),
(16775,0x33b2a5842d2289),(16785,0x33b2a4b42c227e),(16795,0x33a2a3f42b2273),(16805,0x33a2a3342a2268),
(16815,0x3392a2742a225c),(16825,0x3392a1a42a2251),(16835,0x3392a0e4292246)] = true := by
  decide +kernel

private def c6_53 : run g6 6 65536 4096 cl6 16845 [
(16845,0x3382a02428223b),(16855,0x33729f64272230),(16865,0x33829e94282224),(16875,0x33729dd4272219),
(16885,0x33729d1426220e),(16895,0x33629c54252203),(16905,0x33629b942521f8),(16915,0x33629ac42421ed),
(16925,0x33529a042321e2),(16935,0x335299442321d7),(16945,0x334298842321cb),(16955,0x334297c42221c0),
(16965,0x333297042121b5),(16975,0x333296442121aa),(16985,0x3332957420219f)] = true := by
  decide +kernel

private def c6_54 : run g6 6 65536 4096 cl6 16995 [
(16995,0x333294b4202194),(17005,0x332293f41f2189),(17015,0x332293341e217e),(17025,0x332292741e2173),
(17035,0x331291b41d2168),(17045,0x331290f41d215d),(17055,0x330290341c2152),(17065,0x33028f741b2147),
(17075,0x32f28eb41b213c),(17085,0x32f28df41a2131),(17095,0x32f28d341a2126),(17105,0x32e28c7419211b),
(17115,0x32e28bb4182111),(17125,0x32d28af4172106),(17135,0x32d28a341720fb)] = true := by
  decide +kernel

private def c6_55 : run g6 6 65536 4096 cl6 17145 [
(17145,0x32d289741620f0),(17155,0x32c288b41620e5),(17165,0x32c287f41520da),(17175,0x32c287341520cf),
(17185,0x32b286741420c4),(17195,0x32b285b41420b9),(17205,0x32b284f41220af),(17215,0x32b284341220a4),
(17225,0x32928384122099),(17235,0x329282c411208e),(17245,0x32928204112083),(17255,0x328281440f2079),
(17265,0x328280840f206e),(17275,0x32827fc40f2063),(17285,0x32827f040e2058)] = true := by
  decide +kernel

private def c6_56 : run g6 6 65536 4096 cl6 17295 [
(17295,0x32727e440d204e),(17305,0x32627d940d2043),(17315,0x32627cd40c2038),(17325,0x32627c140c202d),
(17335,0x32627b540b2023),(17345,0x32527a940a2018),(17355,0x324279e40a200d),(17365,0x32427924092003),
(17375,0x32427864081ff8),(17385,0x324277a4081fed),(17395,0x323276f4071fe3),(17405,0x32327634071fd8),
(17415,0x32227574061fcd),(17425,0x322274b4051fc3),(17435,0x32127404051fb8)] = true := by
  decide +kernel

private def c6_57 : run g6 6 65536 4096 cl6 17445 [
(17445,0x32127344041fae),(17455,0x32127284031fa3),(17465,0x320271d4031f98),(17475,0x32027114021f8e),
(17485,0x32027054021f83),(17495,0x31f26fa4011f79),(17505,0x31f26ee4011f6e),(17515,0x31f26e23ff1f64),
(17525,0x31e26d73ff1f59),(17535,0x31e26cb3fe1f4f),(17545,0x31d26c03fe1f44),(17555,0x31d26b43fe1f39),
(17565,0x31d26a83fd1f2f),(17575,0x31c269d3fc1f25),(17585,0x31c26913fc1f1a)] = true := by
  decide +kernel

private def c6_58 : run g6 6 65536 4096 cl6 17595 [
(17595,0x31b26863fb1f10),(17605,0x31b267a3fa1f05),(17615,0x31a266f3f91efb),(17625,0x31a26633f91ef0),
(17635,0x31a26573f81ee6),(17645,0x319264c3f81edb),(17655,0x31926403f71ed1),(17665,0x31826353f61ec7),
(17675,0x31826293f61ebc),(17685,0x318261e3f51eb2),(17695,0x31726133f41ea8),(17705,0x31726073f41e9d),
(17715,0x31625fc3f31e93),(17725,0x31625f03f21e89),(17735,0x31525e53f21e7e)] = true := by
  decide +kernel

private def c6_59 : run g6 6 65536 4096 cl6 17745 [
(17745,0x31525d93f11e74),(17755,0x31525ce3f11e6a),(17765,0x31525c23f11e5f),(17775,0x31425b73f01e55),
(17785,0x31325ac3ef1e4b),(17795,0x31325a03ef1e40),(17805,0x31325953ee1e36),(17815,0x312258a3ed1e2c),
(17825,0x312257e3ec1e22),(17835,0x31125733ec1e17),(17845,0x31225673ec1e0d),(17855,0x311255c3eb1e03),
(17865,0x31025513ea1df9),(17875,0x31025453e91def),(17885,0x310253a3e91de4),(17895,0x30f252f3e91dda)] = true := by
  decide +kernel

private def c6_60 : run g6 6 65536 4096 cl6 17905 [
(17905,0x30e25243e81dd0),(17915,0x30f25183e71dc6),(17925,0x30e250d3e61dbc),(17935,0x30d25023e51db2),
(17945,0x30d24f73e51da8),(17955,0x30d24eb3e51d9d),(17965,0x30c24e03e41d93),(17975,0x30c24d53e31d89),
(17985,0x30b24ca3e31d7f),(17995,0x30b24be3e21d75),(18005,0x30b24b33e11d6b),(18015,0x30a24a83e11d61),
(18025,0x30a249d3e01d57),(18035,0x30924923df1d4d),(18045,0x30824873df1d43),(18055,0x309247b3de1d39)] = true := by
  decide +kernel

private def c6_61 : run g6 6 65536 4096 cl6 18065 [
(18065,0x30824703dd1d2f),(18075,0x30824653dd1d25),(18085,0x307245a3dc1d1b),(18095,0x307244f3db1d11),
(18105,0x30624443db1d07),(18115,0x30624393da1cfd),(18125,0x305242e3da1cf3),(18135,0x30624223d91ce9),
(18145,0x30524173d91cdf),(18155,0x305240c3d81cd5),(18165,0x30424013d71ccb),(18175,0x30423f63d71cc1),
(18185,0x30323eb3d51cb8),(18195,0x30323e03d51cae),(18205,0x30323d53d41ca4),(18215,0x30223ca3d41c9a)] = true := by
  decide +kernel

private def c6_62 : run g6 6 65536 4096 cl6 18225 [
(18225,0x30223bf3d31c90),(18235,0x30123b43d31c86),(18245,0x30123a93d21c7c),(18255,0x300239e3d11c73),
(18265,0x30023933d01c69),(18275,0x30023883d01c5f),(18285,0x2ff237d3d01c55),(18295,0x2ff23723cf1c4b),
(18305,0x2fe23683ce1c42),(18315,0x2fd235d3cd1c38),(18325,0x2fd23523cd1c2e),(18335,0x2fd23473cd1c24),
(18345,0x2fc233c3cb1c1b),(18355,0x2fc23313cb1c11),(18365,0x2fc23263ca1c07),(18375,0x2fc231b3ca1bfd)] = true := by
  decide +kernel

private def c6_63 : run g6 6 65536 4096 cl6 18385 [
(18385,0x2fb23103c91bf4),(18395,0x2fa23063c81bea),(18405,0x2fa22fb3c81be0),(18415,0x2f922f03c71bd7),
(18425,0x2f922e53c61bcd),(18435,0x2f922da3c61bc3),(18445,0x2f922cf3c51bba),(18455,0x2f822c53c51bb0),
(18465,0x2f722ba3c41ba6),(18475,0x2f722af3c31b9d),(18485,0x2f722a43c31b93),(18495,0x2f6229a3c21b8a),
(18505,0x2f6228f3c11b80),(18515,0x2f522843c11b76),(18525,0x2f522793c01b6d),(18535,0x2f4226f3c01b63)] = true := by
  decide +kernel

private def c6_64 : run g6 6 65536 4096 cl6 18545 [
(18545,0x2f422643be1b5a),(18555,0x2f422593be1b50),(18565,0x2f3224f3bd1b47),(18575,0x2f322443bd1b3d),
(18585,0x2f322393bc1b34),(18595,0x2f1222f3bc1b2a),(18605,0x2f122243ba1b21),(18615,0x2f122193ba1b17),
(18625,0x2f0220f3b91b0e),(18635,0x2f022043b91b04),(18645,0x2f021f93b81afb),(18655,0x2ef21ef3b81af1),
(18665,0x2ef21e43b71ae8),(18675,0x2ee21da3b61adf),(18685,0x2ee21cf3b61ad5),(18695,0x2ee21c43b51acc)] = true := by
  decide +kernel

private def c6_65 : run g6 6 65536 4096 cl6 18705 [
(18705,0x2ed21ba3b51ac2),(18715,0x2ed21af3b41ab9),(18725,0x2ec21a53b21ab0),(18735,0x2ec219a3b21aa6),
(18745,0x2eb21903b11a9d),(18755,0x2eb21853b01a94),(18765,0x2ea217b3b01a8a),(18775,0x2ea21703af1a81),
(18785,0x2e921663af1a78),(18795,0x2ea215b3af1a6e),(18805,0x2e921513ae1a65),(18815,0x2e921463ad1a5c),
(18825,0x2e8213c3ad1a52),(18835,0x2e821313ac1a49),(18845,0x2e721273ab1a40),(18855,0x2e7211c3aa1a37),
(18865,0x2e621123aa1a2d)] = true := by
  decide +kernel

private def c6_66 : run g6 6 65536 4096 cl6 18875 [
(18875,0x2e621083a91a24),(18885,0x2e620fd3a81a1b),(18895,0x2e520f33a71a12),(18905,0x2e520e83a71a09),
(18915,0x2e420de3a719ff),(18925,0x2e320d43a619f6),(18935,0x2e420c93a519ed),(18945,0x2e320bf3a419e4),
(18955,0x2e220b53a319db),(18965,0x2e220aa3a319d2),(18975,0x2e220a03a319c8),(18985,0x2e120963a219bf),
(18995,0x2e1208b3a119b6),(19005,0x2e020813a019ad),(19015,0x2e020773a019a4),(19025,0x2e0206c39f199b),
(19035,0x2df206239e1992)] = true := by
  decide +kernel

private def c6_67 : run g6 6 65536 4096 cl6 19045 [
(19045,0x2de205839d1989),(19055,0x2de204e39d1980),(19065,0x2de204339c1977),(19075,0x2dd203939b196e),
(19085,0x2dd202f39b1965),(19095,0x2dc202539b195b),(19105,0x2dd201a39a1952),(19115,0x2dc201039a1949),
(19125,0x2db20063991940),(19135,0x2db1ffc3981937),(19145,0x2da1ff2397192f),(19155,0x2d91fe83961926),
(19165,0x2da1fdd395191d),(19175,0x2d91fd33951914),(19185,0x2d91fc9394190b),(19195,0x2d81fbf3941902),
(19205,0x2d81fb539318f9)] = true := by
  decide +kernel

private def c6_68 : run g6 6 65536 4096 cl6 19215 [
(19215,0x2d71fab39218f0),(19225,0x2d61fa139218e7),(19235,0x2d61f9739118de),(19245,0x2d51f8d39118d5),
(19255,0x2d61f8239018cc),(19265,0x2d51f7838f18c4),(19275,0x2d51f6e38e18bb),(19285,0x2d41f6438e18b2),
(19295,0x2d41f5a38d18a9),(19305,0x2d31f5038d18a0),(19315,0x2d31f4638c1897),(19325,0x2d31f3c38b188f),
(19335,0x2d21f3238a1886),(19345,0x2d21f2838a187d),(19355,0x2d11f1e3891874),(19365,0x2d11f14389186b),
(19375,0x2d01f0a3871863)] = true := by
  decide +kernel

private def c6_69 : run g6 6 65536 4096 cl6 19385 [
(19385,0x2d01f00387185a),(19395,0x2d01ef63871851),(19405,0x2cf1eec3861848),(19415,0x2ce1ee33851840),
(19425,0x2ce1ed93841837),(19435,0x2cd1ecf384182e),(19445,0x2cd1ec53831826),(19455,0x2cd1ebb382181d),
(19465,0x2cc1eb13821814),(19475,0x2cc1ea7381180c),(19485,0x2cc1e9d3801803),(19495,0x2cb1e9338017fa),
(19505,0x2ca1e8a37f17f2),(19515,0x2ca1e8037e17e9),(19525,0x2c91e7637e17e0),(19535,0x2c91e6c37d17d8),
(19545,0x2c91e6237d17cf)] = true := by
  decide +kernel

private def c6_70 : run g6 6 65536 4096 cl6 19555 [
(19555,0x2c91e5837b17c7),(19565,0x2c71e4f37b17be),(19575,0x2c71e4537a17b6),(19585,0x2c71e3b37a17ad),
(19595,0x2c71e3137917a4),(19605,0x2c61e28378179c),(19615,0x2c51e1e3781793),(19625,0x2c51e14377178b),
(19635,0x2c51e0a3761782),(19645,0x2c41e01375177a),(19655,0x2c41df73751771),(19665,0x2c31ded3741769),
(19675,0x2c21de43741760),(19685,0x2c21dda3731758),(19695,0x2c21dd0373174f),(19705,0x2c21dc63711747),
(19715,0x2c11dbd370173f)] = true := by
  decide +kernel

private def c6_71 : run g6 6 65536 4096 cl6 19725 [
(19725,0x2c11db33701736),(19735,0x2c01daa36f172e),(19745,0x2c01da036f1725),(19755,0x2c01d9636e171d),
(19765,0x2be1d8d36d1715),(19775,0x2be1d8336d170c),(19785,0x2be1d7936c1704),(19795,0x2bd1d7036c16fb),
(19805,0x2bd1d6636b16f3),(19815,0x2bc1d5d36a16eb),(19825,0x2bc1d5336a16e2),(19835,0x2bb1d4a36916da),
(19845,0x2bb1d4036816d2),(19855,0x2ba1d3736816c9),(19865,0x2ba1d2d36716c1),(19875,0x2b91d2436616b9),
(19885,0x2b91d1a36516b1),(19895,0x2b81d1136516a8)] = true := by
  decide +kernel

private def c6_72 : run g6 6 65536 4096 cl6 19905 [
(19905,0x2b81d0736416a0),(19915,0x2b81cfe3631698),(19925,0x2b81cf43621690),(19935,0x2b71ceb3621687),
(19945,0x2b71ce1361167f),(19955,0x2b61cd83601677),(19965,0x2b61cce35f166f),(19975,0x2b51cc535f1666),
(19985,0x2b51cbb35f165e),(19995,0x2b41cb235e1656),(20005,0x2b41ca935d164e),(20015,0x2b41c9f35c1646),
(20025,0x2b31c9635b163e),(20035,0x2b31c8c35b1635),(20045,0x2b21c8335b162d),(20055,0x2b11c7a35a1625),
(20065,0x2b21c70359161d),(20075,0x2b11c673581615)] = true := by
  decide +kernel

private def c6_73 : run g6 6 65536 4096 cl6 20085 [
(20085,0x2b01c5e357160d),(20095,0x2b01c543571605),(20105,0x2af1c4b35615fd),(20115,0x2af1c4235515f5),
(20125,0x2ae1c3935415ed),(20135,0x2ae1c2f35415e5),(20145,0x2ad1c2635315dd),(20155,0x2ad1c1d35215d5),
(20165,0x2ad1c1335315cc),(20175,0x2ac1c0a35215c4),(20185,0x2ac1c0135115bc),(20195,0x2ab1bf835015b4),
(20205,0x2ab1bee35015ac),(20215,0x2ab1be534e15a5),(20225,0x2aa1bdc34d159d),(20235,0x2a91bd334d1595),
(20245,0x2a91bca34c158d),(20255,0x2a81bc134c1585)] = true := by
  decide +kernel

private def c6_74 : run g6 6 65536 4096 cl6 20265 [
(20265,0x2a81bb734b157d),(20275,0x2a81bae34a1575),(20285,0x2a71ba534a156d),(20295,0x2a71b9c3491565),
(20305,0x2a61b93349155d),(20315,0x2a51b8a3481555),(20325,0x2a51b81347154d),(20335,0x2a51b773461546),
(20345,0x2a51b6e345153e),(20355,0x2a41b653451536),(20365,0x2a41b5c344152e),(20375,0x2a31b533441526),
(20385,0x2a31b4a343151e),(20395,0x2a21b413421517),(20405,0x2a21b38341150f),(20415,0x2a11b2f3411507),
(20425,0x2a11b2634014ff),(20435,0x2a01b1d34014f7)] = true := by
  decide +kernel

private def c6_75 : run g6 6 65536 4096 cl6 20445 [
(20445,0x2a01b1433e14f0),(20455,0x29f1b0b33e14e8),(20465,0x29f1b0233e14e0),(20475,0x29e1af933d14d8),
(20485,0x29e1af033c14d1),(20495,0x29d1ae733b14c9),(20505,0x29d1ade33b14c1),(20515,0x29d1ad533914ba),
(20525,0x29c1acc33914b2),(20535,0x29c1ac333914aa),(20545,0x29b1aba33714a3),(20555,0x29b1ab1337149b),
(20565,0x29b1aa83371493),(20575,0x2991aa0335148c),(20585,0x2991a973351484),(20595,0x2991a8e335147c),
(20605,0x2981a853331475),(20615,0x2981a7c333146d),(20625,0x2981a733331465)] = true := by
  decide +kernel

private def c6_76 : run g6 6 65536 4096 cl6 20635 [
(20635,0x2971a6a332145e),(20645,0x2961a623311456),(20655,0x2961a59330144f),(20665,0x2951a503301447),
(20675,0x2951a4732e1440),(20685,0x2951a3e32e1438),(20695,0x2951a3532e1430),(20705,0x2931a2d32d1429),
(20715,0x2931a2432d1421),(20725,0x2931a1b32b141a),(20735,0x2931a1232b1412),(20745,0x2921a0a32a140b),
(20755,0x2911a0132a1403),(20765,0x29119f832913fc),(20775,0x29019f032813f5),(20785,0x29019e732713ed),
(20795,0x29019de32613e6),(20805,0x28f19d532613de),(20815,0x28e19cd32513d7)] = true := by
  decide +kernel

private def c6_77 : run g6 6 65536 4096 cl6 20825 [
(20825,0x28e19c432513cf),(20835,0x28e19bb32413c8),(20845,0x28d19b332313c1),(20855,0x28d19aa32313b9),
(20865,0x28d19a132113b2),(20875,0x28c199932113aa),(20885,0x28c199032013a3),(20895,0x28a198831f139c),
(20905,0x28a197f31f1394),(20915,0x28a197631e138d),(20925,0x289196e31d1386),(20935,0x289196531d137e),
(20945,0x288195d31c1377),(20955,0x288195431b1370),(20965,0x287194c31b1368),(20975,0x287194331a1361),
(20985,0x287193a319135a),(20995,0x28619323181353),(21005,0x2861929318134b)] = true := by
  decide +kernel

private def c6_78 : run g6 6 65536 4096 cl6 21015 [
(21015,0x28519213171344),(21025,0x2851918316133d),(21035,0x28419103161336),(21045,0x2841907316132e),
(21055,0x28318ff3151327),(21065,0x28218f73141320),(21075,0x28218ee3131319),(21085,0x28218e63121312),
(21095,0x28218dd312130a),(21105,0x28118d53111303),(21115,0x28118cc31012fc),(21125,0x28018c431012f5),
(21135,0x27f18bc30f12ee),(21145,0x27f18b330e12e7),(21155,0x27e18ab30e12df),(21165,0x27f18a230d12d8),
(21175,0x27e189a30c12d1),(21185,0x27d189230c12ca),(21195,0x27d188930b12c3)] = true := by
  decide +kernel

private def c6_79 : run g6 6 65536 4096 cl6 21205 [
(21205,0x27c188130a12bc),(21215,0x27b187930912b5),(21225,0x27c187030912ae),(21235,0x27b186830812a7),
(21245,0x27a186030712a0),(21255,0x27a18573061299),(21265,0x27a184f3061292),(21275,0x2791847305128b),
(21285,0x278183f3041284),(21295,0x2781836304127d),(21305,0x278182e3031276),(21315,0x2771826302126f),
(21325,0x276181e3021268),(21335,0x27618153011261),(21345,0x276180d300125a),(21355,0x27518053001253),
(21365,0x27417fd2ff124c),(21375,0x27417f52fe1245),(21385,0x27417ec2fe123e),(21395,0x27317e42fd1237)] = true := by
  decide +kernel

private def c6_80 : run g6 6 65536 4096 cl6 21405 [
(21405,0x27317dc2fc1230),(21415,0x27217d42fc1229),(21425,0x27217cc2fb1222),(21435,0x27117c42fb121b),
(21445,0x27117bb2f91215),(21455,0x27117b32f9120e),(21465,0x27017ab2f81207),(21475,0x27017a32f71200),
(21485,0x26f179b2f711f9),(21495,0x26e17932f611f2),(21505,0x26e178b2f511ec),(21515,0x26d17832f411e5),
(21525,0x26d177b2f411de),(21535,0x26c17732f311d7),(21545,0x26c176b2f311d0),(21555,0x26b17632f111ca),
(21565,0x26b175b2f111c3),(21575,0x26a17532f111bc),(21585,0x26b174a2f011b5),(21595,0x26a17422ef11af)] = true := by
  decide +kernel

private def c6_81 : run g6 6 65536 4096 cl6 21605 [
(21605,0x26a173a2ee11a8),(21615,0x26817332ee11a1),(21625,0x268172b2ed119a),(21635,0x26717232ec1194),
(21645,0x267171b2ec118d),(21655,0x26717132eb1186),(21665,0x266170b2ea1180),(21675,0x26617032e91179),
(21685,0x26516fb2e91172),(21695,0x26516f32e8116c),(21705,0x26516eb2e71165),(21715,0x26416e32e7115e),
(21725,0x26416db2e61158),(21735,0x26316d32e51151),(21745,0x26316cb2e5114a),(21755,0x26216c42e41144),
(21765,0x26116bc2e4113d),(21775,0x26116b42e21137),(21785,0x26116ac2e21130),(21795,0x26116a42e21129)] = true := by
  decide +kernel

private def c6_82 : run g6 6 65536 4096 cl6 21805 [
(21805,0x260169c2e01123),(21815,0x25f16952e0111c),(21825,0x25f168d2df1116),(21835,0x25e16852df110f),
(21845,0x25e167d2de1109),(21855,0x25e16752dd1102),(21865,0x25d166e2dc10fc),(21875,0x25c16662dc10f5),
(21885,0x25c165e2db10ef),(21895,0x25c16562db10e8),(21905,0x25b164f2d910e2),(21915,0x25a16472d910db),
(21925,0x25a163f2d810d5),(21935,0x25a16372d810ce),(21945,0x25916302d710c8),(21955,0x25916282d710c1),
(21965,0x25916202d610bb),(21975,0x25716192d410b5),(21985,0x25716112d410ae),(21995,0x25716092d310a8),
(22005,0x25616022d310a1)] = true := by
  decide +kernel

private def c6_83 : run g6 6 65536 4096 cl6 22015 [
(22015,0x25615fa2d2109b),(22025,0x25615f22d11095),(22035,0x25515eb2d1108e),(22045,0x25515e32d01088),
(22055,0x25315dc2cf1082),(22065,0x25315d42cf107b),(22075,0x25315cc2ce1075),(22085,0x25215c52cd106f),
(22095,0x25215bd2cd1068),(22105,0x25115b62cc1062),(22115,0x25115ae2cb105c),(22125,0x25015a72cb1055),
(22135,0x250159f2ca104f),(22145,0x24f15982c91049),(22155,0x24f15902c91042),(22165,0x24f15882c8103c),
(22175,0x24e15812c71036),(22185,0x24e15792c61030),(22195,0x24d15722c61029),(22205,0x24d156a2c51023),
(22215,0x24c15632c4101d)] = true := by
  decide +kernel

private def c6_84 : run g6 6 65536 4096 cl6 22225 [
(22225,0x24b155c2c31017),(22235,0x24b15542c31011),(22245,0x24a154d2c3100a),(22255,0x24a15452c21004),
(22265,0x24a153e2c10ffe),(22275,0x24a15362c00ff8),(22285,0x249152f2bf0ff2),(22295,0x24815282be0fec),
(22305,0x24815202bf0fe5),(22315,0x24715192be0fdf),(22325,0x24715112bd0fd9),(22335,0x246150a2bc0fd3),
(22345,0x24615032bb0fcd),(22355,0x24614fb2ba0fc7),(22365,0x24514f42ba0fc1),(22375,0x24414ed2b90fbb),
(22385,0x24414e52b90fb4),(22395,0x24314de2b80fae),(22405,0x24314d72b80fa8),(22415,0x24314cf2b70fa2),
(22425,0x24214c82b60f9c),(22435,0x24114c12b50f96)] = true := by
  decide +kernel

private def c6_85 : run g6 6 65536 4096 cl6 22445 [
(22445,0x24214b92b50f90),(22455,0x24114b22b40f8a),(22465,0x24014ab2b30f84),(22475,0x23f14a42b30f7e),
(22485,0x240149c2b20f78),(22495,0x23f14952b10f72),(22505,0x23e148e2b10f6c),(22515,0x23d14872b00f66),
(22525,0x23e147f2af0f60),(22535,0x23d14782af0f5a),(22545,0x23c14712ae0f54),(22555,0x23c146a2ad0f4e),
(22565,0x23b14632ad0f48),(22575,0x23b145b2ac0f42),(22585,0x23b14542ab0f3d),(22595,0x23a144d2aa0f37),
(22605,0x23a14462a90f31),(22615,0x239143f2a90f2b),(22625,0x23814382a80f25),(22635,0x23814312a80f1f),
(22645,0x23814292a70f19),(22655,0x23714222a70f13)] = true := by
  decide +kernel

private def c6_86 : run g6 6 65536 4096 cl6 22665 [
(22665,0x237141b2a50f0e),(22675,0x23614142a40f08),(22685,0x236140d2a40f02),(22695,0x23514062a30efc),
(22705,0x23513ff2a30ef6),(22715,0x23413f82a20ef0),(22725,0x23413f12a10eeb),(22735,0x23313ea2a00ee5),
(22745,0x23313e32a00edf),(22755,0x23213dc2a00ed9),(22765,0x23213d529f0ed3),(22775,0x23113ce29e0ece),
(22785,0x23113c729d0ec8),(22795,0x23013c029d0ec2),(22805,0x23013b929c0ebc),(22815,0x22f13b229b0eb7),
(22825,0x22f13ab29b0eb1),(22835,0x22e13a429a0eab),(22845,0x22e139d29a0ea5),(22855,0x22d13962980ea0),
(22865,0x22d138f2980e9a),(22875,0x22d13882980e94)] = true := by
  decide +kernel

private def c6_87 : run g6 6 65536 4096 cl6 22885 [
(22885,0x22c13812960e8f),(22895,0x22c137a2960e89),(22905,0x22b13732960e83),(22915,0x22b136c2940e7e),
(22925,0x22b13652940e78),(22935,0x229135f2940e72),(22945,0x22913582920e6d),(22955,0x22913512920e67),
(22965,0x228134a2910e62),(22975,0x22813432900e5c),(22985,0x228133c2900e56),(22995,0x227133528f0e51),
(23005,0x226132f28f0e4b),(23015,0x226132828d0e46),(23025,0x225132128d0e40),(23035,0x225131a28d0e3a),
(23045,0x225131328c0e35),(23055,0x224130d28b0e2f),(23065,0x223130628a0e2a),(23075,0x22312ff28a0e24),
(23085,0x22312f82890e1f),(23095,0x22212f22890e19),(23105,0x22112eb2870e14)] = true := by
  decide +kernel

private def c6_88 : run g6 6 65536 4096 cl6 23115 [
(23115,0x22112e42870e0e),(23125,0x22112dd2860e09),(23135,0x22012d72860e03),(23145,0x22012d02850dfe),
(23155,0x21f12c92850df8),(23165,0x21e12c32830df3),(23175,0x21e12bc2830ded),(23185,0x21e12b52820de8),
(23195,0x21d12af2820de2),(23205,0x21d12a82810ddd),(23215,0x21d12a12800dd8),(23225,0x21b129b2800dd2),
(23235,0x21b129427f0dcd),(23245,0x21b128d27f0dc7),(23255,0x21a128727e0dc2),(23265,0x21a128027d0dbd),
(23275,0x21a127927d0db7),(23285,0x219127327b0db2),(23295,0x219126c27b0dac),(23305,0x218126627a0da7),
(23315,0x218125f2790da2),(23325,0x21712592790d9c),(23335,0x21712522780d97)] = true := by
  decide +kernel

private def c6_89 : run g6 6 65536 4096 cl6 23345 [
(23345,0x217124b2770d92),(23355,0x21612452770d8c),(23365,0x216123e2760d87),(23375,0x21512382750d82),
(23385,0x21512312750d7c),(23395,0x214122b2750d77),(23405,0x21412242740d72),(23415,0x213121e2730d6d),
(23425,0x21312172730d67),(23435,0x21212112720d62),(23445,0x212120a2710d5d),(23455,0x21112042700d58),
(23465,0x21111fd2700d52),(23475,0x21011f726f0d4d),(23485,0x20f11f126e0d48),(23495,0x20f11ea26d0d43),
(23505,0x20e11e426d0d3e),(23515,0x20e11dd26d0d38),(23525,0x20d11d726c0d33),(23535,0x20e11d026b0d2e),
(23545,0x20d11ca26a0d29),(23555,0x20c11c42690d24),(23565,0x20c11bd2690d1e),(23575,0x20b11b72690d19)] = true := by
  decide +kernel

private def c6_90 : run g6 6 65536 4096 cl6 23585 [
(23585,0x20a11b12680d14),(23595,0x20a11aa2670d0f),(23605,0x20a11a42660d0a),(23615,0x209119e2650d05),
(23625,0x20911972650d00),(23635,0x20811912650cfa),(23645,0x207118b2640cf5),(23655,0x20811842630cf0),
(23665,0x207117e2630ceb),(23675,0x20611782620ce6),(23685,0x20611712610ce1),(23695,0x206116b2600cdc),
(23705,0x20511652600cd7),(23715,0x204115f25f0cd2),(23725,0x204115825e0ccd),(23735,0x204115225e0cc8),
(23745,0x203114c25d0cc3),(23755,0x202114625c0cbe),(23765,0x202113f25c0cb9),(23775,0x202113925b0cb4),
(23785,0x201113325a0caf),(23795,0x200112d25a0caa),(23805,0x20011272590ca5),(23815,0x20011202580ca0),
(23825,0x1ff111a2580c9b)] = true := by
  decide +kernel

private def c6_91 : run g6 6 65536 4096 cl6 23835 [
(23835,0x1ff11142570c96),(23845,0x1fe110e2570c91),(23855,0x1fe11082560c8c),(23865,0x1fd11022550c87),
(23875,0x1fd10fb2550c82),(23885,0x1fd10f52540c7d),(23895,0x1fc10ef2540c78),(23905,0x1fc10e92530c73),
(23915,0x1fb10e32520c6e),(23925,0x1fa10dd2520c69),(23935,0x1fa10d72500c65),(23945,0x1f910d12500c60),
(23955,0x1f910cb24f0c5b),(23965,0x1f810c524f0c56),(23975,0x1f910be24e0c51),(23985,0x1f810b824e0c4c),
(23995,0x1f810b224d0c47),(24005,0x1f710ac24d0c42),(24015,0x1f710a624b0c3e),(24025,0x1f610a024b0c39),
(24035,0x1f6109a24a0c34),(24045,0x1f5109424a0c2f),(24055,0x1f5108e2490c2a),(24065,0x1f410882480c26),
(24075,0x1f410822480c21)] = true := by
  decide +kernel

private def c6_92 : run g6 6 65536 4096 cl6 24085 [
(24085,0x1f3107c2470c1c),(24095,0x1f310762470c17),(24105,0x1f210702460c12),(24115,0x1f2106a2450c0e),
(24125,0x1f210642440c09),(24135,0x1f1105e2440c04),(24145,0x1f010592440bff),(24155,0x1ef10532420bfb),
(24165,0x1ef104d2420bf6),(24175,0x1ef10472420bf1),(24185,0x1ee10412410bec),(24195,0x1ee103b2400be8),
(24205,0x1ed103523f0be3),(24215,0x1ed102f23f0bde),(24225,0x1ed102923e0bda),(24235,0x1ec102323d0bd5),
(24245,0x1eb101e23d0bd0),(24255,0x1eb101823c0bcc),(24265,0x1ea101223c0bc7),(24275,0x1ea100c23b0bc2),
(24285,0x1ea100623a0bbe),(24295,0x1ea100023a0bb9),(24305,0x1e80ffb2390bb4),(24315,0x1e80ff52380bb0),
(24325,0x1e80fef2380bab),(24335,0x1e80fe92380ba6)] = true := by
  decide +kernel

private def c6_93 : run g6 6 65536 4096 cl6 24345 [
(24345,0x1e70fe32360ba2),(24355,0x1e60fde2360b9d),(24365,0x1e60fd82350b99),(24375,0x1e60fd22350b94),
(24385,0x1e50fcc2330b90),(24395,0x1e40fc72330b8b),(24405,0x1e40fc12330b86),(24415,0x1e40fbb2320b82),
(24425,0x1e40fb52320b7d),(24435,0x1e20fb02310b79),(24445,0x1e20faa2300b74),(24455,0x1e20fa422f0b70),
(24465,0x1e10f9f22f0b6b),(24475,0x1e10f9922e0b67),(24485,0x1e10f9322e0b62),(24495,0x1df0f8e22d0b5e),
(24505,0x1df0f8822c0b59),(24515,0x1df0f8222b0b55),(24525,0x1de0f7d22b0b50),(24535,0x1de0f7722a0b4c),
(24545,0x1de0f7122a0b47),(24555,0x1dd0f6c2290b43),(24565,0x1dd0f662290b3e),(24575,0x1dd0f602280b3a),
(24585,0x1db0f5b2280b35),(24595,0x1db0f552270b31)] = true := by
  decide +kernel

private def c6_94 : run g6 6 65536 4096 cl6 24605 [
(24605,0x1da0f502270b2c),(24615,0x1da0f4a2260b28),(24625,0x1da0f442240b24),(24635,0x1d90f3f2240b1f),
(24645,0x1d90f392230b1b),(24655,0x1d80f342230b16),(24665,0x1d80f2e2220b12),(24675,0x1d70f292210b0e),
(24685,0x1d70f232210b09),(24695,0x1d60f1e2200b05),(24705,0x1d60f182200b00),(24715,0x1d50f1321f0afc),
(24725,0x1d50f0d21e0af8),(24735,0x1d40f0821e0af3),(24745,0x1d40f0221d0aef),(24755,0x1d30efd21d0aeb),
(24765,0x1d30ef721d0ae6),(24775,0x1d30ef221c0ae2),(24785,0x1d30eec21b0ade),(24795,0x1d20ee721b0ad9),
(24805,0x1d20ee121a0ad5),(24815,0x1d10edc2190ad1),(24825,0x1d10ed62180acd),(24835,0x1d00ed12180ac8),
(24845,0x1cf0ecc2170ac4),(24855,0x1cf0ec62160ac0),(24865,0x1ce0ec12160abb)] = true := by
  decide +kernel

private def c6_95 : run g6 6 65536 4096 cl6 24875 [
(24875,0x1cf0ebb2160ab7),(24885,0x1ce0eb62150ab3),(24895,0x1cd0eb12140aaf),(24905,0x1cd0eab2140aaa),
(24915,0x1cc0ea62130aa6),(24925,0x1cc0ea02120aa2),(24935,0x1cc0e9b2120a9e),(24945,0x1cb0e962110a9a),
(24955,0x1cb0e902110a95),(24965,0x1ca0e8b2100a91),(24975,0x1c90e8620f0a8d),(24985,0x1ca0e8020e0a89),
(24995,0x1c90e7b20e0a85),(25005,0x1c80e7620e0a80),(25015,0x1c70e7120d0a7c),(25025,0x1c80e6b20c0a78),
(25035,0x1c70e6620c0a74),(25045,0x1c60e6120b0a70),(25055,0x1c60e5b20a0a6c),(25065,0x1c60e562090a68),
(25075,0x1c50e5120a0a63),(25085,0x1c40e4c2090a5f),(25095,0x1c50e462080a5b),(25105,0x1c40e412070a57),
(25115,0x1c30e3c2070a53),(25125,0x1c20e372060a4f),(25135,0x1c30e312050a4b),(25145,0x1c20e2c2050a47)] = true := by
  decide +kernel

private def c6_96 : run g6 6 65536 4096 cl6 25155 [
(25155,0x1c10e272040a43),(25165,0x1c10e222030a3f),(25175,0x1c00e1d2040a3a),(25185,0x1c10e172030a36),
(25195,0x1c00e122020a32),(25205,0x1bf0e0d2020a2e),(25215,0x1bf0e082010a2a),(25225,0x1be0e032000a26),
(25235,0x1bd0dfe2000a22),(25245,0x1bd0df91ff0a1e),(25255,0x1bd0df31fe0a1a),(25265,0x1bd0dee1fe0a16),
(25275,0x1bc0de91fd0a12),(25285,0x1bc0de41fd0a0e),(25295,0x1bb0ddf1fc0a0a),(25305,0x1ba0dda1fb0a06),
(25315,0x1ba0dd51fb0a02),(25325,0x1b90dd01fa09fe),(25335,0x1b90dcb1fa09fa),(25345,0x1b90dc51f909f6),
(25355,0x1b90dc01f909f2),(25365,0x1b80dbb1f809ee),(25375,0x1b80db61f809ea),(25385,0x1b70db11f709e6),
(25395,0x1b70dac1f609e3),(25405,0x1b60da71f509df),(25415,0x1b60da21f409db),(25425,0x1b50d9d1f409d7),
(25435,0x1b50d981f309d3)] = true := by
  decide +kernel

private def c6_97 : run g6 6 65536 4096 cl6 25445 [
(25445,0x1b40d931f309cf),(25455,0x1b40d8e1f309cb),(25465,0x1b40d891f209c7),(25475,0x1b30d841f209c3),
(25485,0x1b30d7f1f109bf),(25495,0x1b20d7a1f009bc),(25505,0x1b20d751ef09b8),(25515,0x1b10d701ef09b4),
(25525,0x1b10d6b1ee09b0),(25535,0x1b10d661ee09ac),(25545,0x1b00d611ed09a8),(25555,0x1af0d5d1ed09a4),
(25565,0x1af0d581ec09a1),(25575,0x1ae0d531eb099d),(25585,0x1ae0d4e1eb0999),(25595,0x1ae0d491ea0995),
(25605,0x1ad0d441ea0991),(25615,0x1ad0d3f1e9098e),(25625,0x1ac0d3a1e8098a),(25635,0x1ac0d351e80986),
(25645,0x1ac0d301e70982),(25655,0x1ab0d2c1e7097e),(25665,0x1aa0d271e6097b),(25675,0x1aa0d221e50977),
(25685,0x1aa0d1d1e50973),(25695,0x1a90d181e5096f),(25705,0x1a90d131e3096c),(25715,0x1a80d0f1e30968),
(25725,0x1a80d0a1e30964),(25735,0x1a70d051e20960)] = true := by
  decide +kernel

private def c6_98 : run g6 6 65536 4096 cl6 25745 [
(25745,0x1a70d001e1095d),(25755,0x1a70cfb1e10959),(25765,0x1a60cf71e10955),(25775,0x1a50cf21df0952),
(25785,0x1a50ced1df094e),(25795,0x1a50ce81df094a),(25805,0x1a50ce31df0946),(25815,0x1a40cdf1dd0943),
(25825,0x1a30cda1dd093f),(25835,0x1a30cd51dd093b),(25845,0x1a30cd01dc0938),(25855,0x1a20ccc1db0934),
(25865,0x1a20cc71db0930),(25875,0x1a10cc21da092d),(25885,0x1a00cbe1da0929),(25895,0x1a00cb91d80926),
(25905,0x1a00cb41d80922),(25915,0x1a00caf1d8091e),(25925,0x19f0cab1d7091b),(25935,0x19f0ca61d70917),
(25945,0x19f0ca11d60913),(25955,0x19d0c9d1d50910),(25965,0x19d0c981d5090c),(25975,0x19d0c931d40909),
(25985,0x19c0c8f1d40905),(25995,0x19c0c8a1d40901),(26005,0x19b0c861d308fe),(26015,0x19b0c811d208fa),
(26025,0x19b0c7c1d108f7),(26035,0x19a0c781d108f3),(26045,0x19a0c731d008f0)] = true := by
  decide +kernel

private def c6_99 : run g6 6 65536 4096 cl6 26055 [
(26055,0x19a0c6e1d008ec),(26065,0x1990c6a1cf08e9),(26075,0x1990c651cf08e5),(26085,0x1980c611cf08e1),
(26095,0x1980c5c1ce08de),(26105,0x1970c581cd08da),(26115,0x1970c531cc08d7),(26125,0x1970c4e1cc08d3),
(26135,0x1960c4a1cb08d0),(26145,0x1960c451cb08cc),(26155,0x1950c411ca08c9),(26165,0x1950c3c1ca08c5),
(26175,0x1940c381c908c2),(26185,0x1940c331c908be),(26195,0x1930c2f1c808bb),(26205,0x1930c2a1c708b8),
(26215,0x1920c261c708b4),(26225,0x1920c211c608b1),(26235,0x1910c1d1c608ad),(26245,0x1910c181c508aa),
(26255,0x1900c141c508a6),(26265,0x1900c0f1c408a3),(26275,0x1900c0b1c4089f),(26285,0x1900c061c3089c),
(26295,0x18f0c021c20899),(26305,0x18f0bfd1c20895),(26315,0x18e0bf91c10892),(26325,0x18d0bf51c1088e),
(26335,0x18d0bf01c0088b),(26345,0x18d0bec1bf0888),(26355,0x18d0be71bf0884),(26365,0x18c0be31be0881)] = true := by
  decide +kernel

private def c6_100 : run g6 6 65536 4096 cl6 26375 [
(26375,0x18c0bde1be087d),(26385,0x18b0bda1be087a),(26395,0x18a0bd61bd0877),(26405,0x18b0bd11bd0873),
(26415,0x18a0bcd1bc0870),(26425,0x1890bc91bb086d),(26435,0x1890bc41bb0869),(26445,0x1880bc01ba0866),
(26455,0x1890bbb1b90863),(26465,0x1880bb71b9085f),(26475,0x1870bb31b9085c),(26485,0x1870bae1b80859),
(26495,0x1870baa1b80855),(26505,0x1860ba61b70852),(26515,0x1860ba11b6084f),(26525,0x1850b9d1b6084b),
(26535,0x1850b991b60848),(26545,0x1840b951b50845),(26555,0x1840b901b40842),(26565,0x1830b8c1b4083e),
(26575,0x1830b881b3083b),(26585,0x1830b831b20838),(26595,0x1820b7f1b20835),(26605,0x1820b7b1b20831),
(26615,0x1810b771b1082e),(26625,0x1810b721b0082b),(26635,0x1810b6e1b00828),(26645,0x1800b6a1b00824),
(26655,0x17f0b661af0821),(26665,0x1800b611ae081e),(26675,0x17f0b5d1ae081b),(26685,0x17e0b591ae0817),
(26695,0x17e0b551ad0814)] = true := by
  decide +kernel

private def c6_101 : run g6 6 65536 4096 cl6 26705 [
(26705,0x17d0b511ac0811),(26715,0x17e0b4c1ac080e),(26725,0x17d0b481ab080b),(26735,0x17c0b441aa0808),
(26745,0x17c0b401aa0804),(26755,0x17b0b3c1aa0801),(26765,0x17b0b381a907fe),(26775,0x17b0b331a807fb),
(26785,0x17a0b2f1a807f8),(26795,0x17a0b2b1a807f4),(26805,0x1790b271a707f1),(26815,0x1790b231a707ee),
(26825,0x1780b1f1a607eb),(26835,0x1780b1b1a507e8),(26845,0x1780b161a507e5),(26855,0x1780b121a407e2),
(26865,0x1770b0e1a307df),(26875,0x1770b0a1a407db),(26885,0x1760b061a307d8),(26895,0x1760b021a207d5),
(26905,0x1750afe1a207d2),(26915,0x1750afa1a107cf),(26925,0x1740af61a107cc),(26935,0x1740af21a007c9),
(26945,0x1730aee19f07c6),(26955,0x1740ae919f07c3),(26965,0x1730ae519e07c0),(26975,0x1730ae119e07bd),
(26985,0x1720add19e07b9),(26995,0x1720ad919d07b6),(27005,0x1710ad519d07b3),(27015,0x1710ad119c07b0),
(27025,0x1710acd19c07ad),(27035,0x1700ac919b07aa)] = true := by
  decide +kernel

private def c6_102 : run g6 6 65536 4096 cl6 27045 [
(27045,0x1700ac519b07a7),(27055,0x16f0ac119a07a4),(27065,0x16f0abd19a07a1),(27075,0x16f0ab9199079e),
(27085,0x16e0ab5199079b),(27095,0x16e0ab11980798),(27105,0x16d0aad1980795),(27115,0x16d0aa91970792),
(27125,0x16d0aa5196078f),(27135,0x16c0aa1196078c),(27145,0x16b0a9e1960789),(27155,0x16b0a9a1950786),
(27165,0x16a0a961950783),(27175,0x16a0a921940780),(27185,0x16a0a8e194077d),(27195,0x1690a8a193077a),
(27205,0x1690a861930777),(27215,0x1690a821920774),(27225,0x1680a7e1920771),(27235,0x1680a7a190076f),
(27245,0x1680a76190076c),(27255,0x1680a7218f0769),(27265,0x1660a6f18f0766),(27275,0x1660a6b18f0763),
(27285,0x1660a6718e0760),(27295,0x1650a6318e075d),(27305,0x1650a5f18d075a),(27315,0x1650a5b18d0757),
(27325,0x1650a5718d0754),(27335,0x1630a5418c0751),(27345,0x1630a5018b074f),(27355,0x1630a4c18a074c),
(27365,0x1630a4818a0749),(27375,0x1630a4418a0746),(27385,0x1610a411890743)] = true := by
  decide +kernel

private def c6_103 : run g6 6 65536 4096 cl6 27395 [
(27395,0x1610a3d1890740),(27405,0x1610a39189073d),(27415,0x1610a35188073a),(27425,0x1610a311870738),
(27435,0x15f0a2e1860735),(27445,0x15f0a2a1860732),(27455,0x15f0a26186072f),(27465,0x15f0a22185072c),
(27475,0x15f0a1e1850729),(27485,0x15e0a1b1840727),(27495,0x15d0a171840724),(27505,0x15d0a131830721),
(27515,0x15d0a0f183071e),(27525,0x15c0a0c183071b),(27535,0x15c0a081820718),(27545,0x15c0a041810716),
(27555,0x15b0a011810713),(27565,0x15b09fd1800710),(27575,0x15a09f9180070d),(27585,0x15a09f517f070b),
(27595,0x15909f217f0708),(27605,0x15909ee17e0705),(27615,0x15909ea17e0702),(27625,0x15809e717e06ff),
(27635,0x15809e317d06fd),(27645,0x15809df17c06fa),(27655,0x15709dc17c06f7),(27665,0x15709d817c06f4),
(27675,0x15709d417b06f2),(27685,0x15609d117b06ef),(27695,0x15609cd17a06ec),(27705,0x15609c917906ea),
(27715,0x15509c617906e7),(27725,0x15509c217906e4),(27735,0x15409bf17906e1),(27745,0x15409bb17706df),
(27755,0x15409b717706dc)] = true := by
  decide +kernel

private def c6_104 : run g6 6 65536 4096 cl6 27765 [
(27765,0x15309b417706d9),(27775,0x15309b017606d7),(27785,0x15309ac17606d4),(27795,0x15209a917506d1),
(27805,0x15209a517406cf),(27815,0x15109a217406cc),(27825,0x151099e17406c9),(27835,0x150099b17306c7),
(27845,0x150099717306c4),(27855,0x150099317306c1),(27865,0x14f099017106bf),(27875,0x14f098c17106bc),
(27885,0x14e098917106b9),(27895,0x14e098517006b7),(27905,0x14d098217006b4),(27915,0x14d097e17006b1),
(27925,0x14c097b16f06af),(27935,0x14d097716f06ac),(27945,0x14c097416f06a9),(27955,0x14c097016e06a7),
(27965,0x14b096d16d06a4),(27975,0x14b096916c06a2),(27985,0x14a096616c069f),(27995,0x14a096216c069c),
(28005,0x149095f16b069a),(28015,0x149095b16b0697),(28025,0x149095816a0695),(28035,0x149095416a0692),
(28045,0x148095116a068f),(28055,0x148094d169068d),(28065,0x147094a169068a),(28075,0x14709461680688),
(28085,0x14709431680685),(28095,0x14609401670683),(28105,0x146093c1670680),(28115,0x1450939166067e),
(28125,0x1450935166067b),(28135,0x14509321660678)] = true := by
  decide +kernel

private def c6_105 : run g6 6 65536 4096 cl6 28145 [
(28145,0x144092f1650676),(28155,0x144092b1650673),(28165,0x14309281640671),(28175,0x1440924164066e),
(28185,0x1430921163066c),(28195,0x142091e1630669),(28205,0x142091a1620667),(28215,0x14209171620664),
(28225,0x14209131610662),(28235,0x1410910161065f),(28245,0x140090d160065d),(28255,0x1410909160065a),
(28265,0x140090615f0658),(28275,0x13f090315f0655),(28285,0x13f08ff15e0653),(28295,0x13f08fc15e0650),
(28305,0x13e08f915d064e),(28315,0x13e08f515e064b),(28325,0x13e08f215d0649),(28335,0x13d08ef15d0646),
(28345,0x13d08eb15c0644),(28355,0x13d08e815b0642),(28365,0x13c08e515b063f),(28375,0x13c08e115a063d),
(28385,0x13c08de15a063a),(28395,0x13b08db1590638),(28405,0x13a08d815a0635),(28415,0x13b08d41590633),
(28425,0x13a08d11580631),(28435,0x13908ce158062e),(28445,0x13908cb157062c),(28455,0x13908c71570629),
(28465,0x13808c41560627),(28475,0x13808c11560624),(28485,0x13708be1560622),(28495,0x13808ba1550620),
(28505,0x13708b7155061d),(28515,0x13608b4154061b),(28525,0x13608b11530619),(28535,0x13608ad1540616)] = true := by
  decide +kernel

private def c6_106 : run g6 6 65536 4096 cl6 28545 [
(28545,0x13608aa1530614),(28555,0x13508a71530611),(28565,0x13508a4152060f),(28575,0x13408a1151060d),
(28585,0x134089d151060a),(28595,0x134089a1510608),(28605,0x13308971500606),(28615,0x13308941500603),
(28625,0x132089114f0601),(28635,0x133088d14f05ff),(28645,0x132088a14f05fc),(28655,0x132088714e05fa),
(28665,0x131088414d05f8),(28675,0x131088114d05f5),(28685,0x130087e14d05f3),(28695,0x130087b14c05f1),
(28705,0x130087714c05ee),(28715,0x130087414b05ec),(28725,0x12f087114b05ea),(28735,0x12f086e14b05e7),
(28745,0x12e086b14a05e5),(28755,0x12e086814a05e3),(28765,0x12d086514a05e0),(28775,0x12d086214905de),
(28785,0x12d085e14805dc),(28795,0x12d085b14805da),(28805,0x12d085814805d7),(28815,0x12c085514705d5),
(28825,0x12c085214705d3),(28835,0x12b084f14605d1),(28845,0x12b084c14605ce),(28855,0x12a084914605cc),
(28865,0x12a084614505ca),(28875,0x12a084314505c7),(28885,0x129084014505c5),(28895,0x129083d14405c3),
(28905,0x128083a14305c1),(28915,0x128083714305bf),(28925,0x128083414305bc),(28935,0x128083014205ba),
(28945,0x128082d14205b8),(28955,0x127082a14105b6)] = true := by
  decide +kernel

private def c6_107 : run g6 6 65536 4096 cl6 28965 [
(28965,0x127082714105b3),(28975,0x127082414105b1),(28985,0x126082114005af),(28995,0x126081e13f05ad),
(29005,0x126081b13f05ab),(29015,0x125081813f05a8),(29025,0x125081513f05a6),(29035,0x125081213e05a4),
(29045,0x124080f13d05a2),(29055,0x124080c13d05a0),(29065,0x124080913d059d),(29075,0x122080713d059b),
(29085,0x122080413c0599),(29095,0x122080113b0597),(29105,0x12107fe13b0595),(29115,0x12107fb13a0593),
(29125,0x12107f813b0590),(29135,0x12107f513a058e),(29145,0x12007f213a058c),(29155,0x12007ef139058a),
(29165,0x12007ec1380588),(29175,0x11f07e91380586),(29185,0x11f07e61380583),(29195,0x11f07e31380581),
(29205,0x11f07e0137057f),(29215,0x11e07dd137057d),(29225,0x11d07db136057b),(29235,0x11d07d81360579),
(29245,0x11d07d51350577),(29255,0x11c07d21350575),(29265,0x11c07cf1350572),(29275,0x11c07cc1350570),
(29285,0x11c07c9134056e),(29295,0x11c07c6134056c),(29305,0x11b07c3133056a),(29315,0x11a07c11330568),
(29325,0x11a07be1320566),(29335,0x11a07bb1320564),(29345,0x11a07b81310562),(29355,0x11907b51310560),
(29365,0x11907b2130055e),(29375,0x11907af131055b),(29385,0x11807ad1300559),(29395,0x11807aa1300557)] = true := by
  decide +kernel

private def c6_108 : run g6 6 65536 4096 cl6 29405 [
(29405,0x11807a712f0555),(29415,0x11707a412f0553),(29425,0x11707a112e0551),(29435,0x116079f12e054f),
(29445,0x116079c12d054d),(29455,0x116079912d054b),(29465,0x116079612d0549),(29475,0x116079312c0547),
(29485,0x114079112c0545),(29495,0x114078e12b0543),(29505,0x114078b12b0541),(29515,0x114078812a053f),
(29525,0x114078512a053d),(29535,0x113078312a053b),(29545,0x11307801290539),(29555,0x113077d1290537),
(29565,0x113077a1280535),(29575,0x11207781280533),(29585,0x11107751280531),(29595,0x1110772127052f),
(29605,0x111076f127052d),(29615,0x110076d126052b),(29625,0x110076a1260529),(29635,0x11007671260527),
(29645,0x11007641250525),(29655,0x10f07621250523),(29665,0x10f075f1250521),(29675,0x10f075c124051f),
(29685,0x10e075a124051d),(29695,0x10e0757124051b),(29705,0x10e07541230519),(29715,0x10d07521230517),
(29725,0x10d074f1230515),(29735,0x10d074c1220513),(29745,0x10d07491220511),(29755,0x10c0747122050f),
(29765,0x10c0744121050d),(29775,0x10c0741121050b),(29785,0x10b073f1210509),(29795,0x10b073c1200507),
(29805,0x10b07391200505),(29815,0x10a073711f0504),(29825,0x10a073411e0502),(29835,0x10a073111e0500),
(29845,0x109072f11e04fe),(29855,0x109072c11d04fc)] = true := by
  decide +kernel

private def c6_109 : run g6 6 65536 4096 cl6 29865 [
(29865,0x108072a11d04fa),(29875,0x108072711d04f8),(29885,0x108072411d04f6),(29895,0x107072211c04f4),
(29905,0x107071f11c04f2),(29915,0x107071c11c04f0),(29925,0x106071a11b04ef),(29935,0x107071711a04ed),
(29945,0x106071511a04eb),(29955,0x106071211a04e9),(29965,0x106070f11904e7),(29975,0x105070d11904e5),
(29985,0x105070a11904e3),(29995,0x104070811904e1),(30005,0x104070511904df),(30015,0x103070311704de),
(30025,0x103070011704dc),(30035,0x10406fd11704da),(30045,0x10306fb11704d8),(30055,0x10306f811604d6),
(30065,0x10206f611604d4),(30075,0x10206f311604d2),(30085,0x10106f111504d1),(30095,0x10106ee11504cf),
(30105,0x10106ec11404cd),(30115,0x10106e911404cb),(30125,0x10106e611404c9),(30135,0x10006e411404c7),
(30145,0x10006e111304c6),(30155,0xff06df11204c4),(30165,0xff06dc11204c2),(30175,0xff06da11204c0),
(30185,0xff06d711204be),(30195,0xfe06d511104bd),(30205,0xfe06d211004bb),(30215,0xfd06d011004b9),
(30225,0xfe06cd11004b7),(30235,0xfd06cb11004b5),(30245,0xfd06c810f04b4),(30255,0xfc06c610f04b2),
(30265,0xfc06c310f04b0),(30275,0xfc06c110e04ae),(30285,0xfc06be10e04ac),(30295,0xfb06bc10d04ab),
(30305,0xfa06ba10d04a9),(30315,0xfb06b710d04a7),(30325,0xfa06b510d04a5),(30335,0xfa06b210d04a3),
(30345,0xf906b010b04a2)] = true := by
  decide +kernel

private def c6_110 : run g6 6 65536 4096 cl6 30355 [
(30355,0xfa06ad10b04a0),(30365,0xf906ab10b049e),(30375,0xf906a810b049c),(30385,0xf806a610a049b),
(30395,0xf806a410a0499),(30405,0xf806a110a0497),(30415,0xf7069f10a0495),(30425,0xf7069c1090494),
(30435,0xf7069a1090492),(30445,0xf706971080490),(30455,0xf60695108048e),(30465,0xf60693107048d),
(30475,0xf60690107048b),(30485,0xf5068e1070489),(30495,0xf5068b1060488),(30505,0xf506891060486),
(30515,0xf406871060484),(30525,0xf406841060482),(30535,0xf406821050481),(30545,0xf30680105047f),
(30555,0xf3067d105047d),(30565,0xf3067b104047c),(30575,0xf30678104047a),(30585,0xf206761040478),
(30595,0xf206741030476),(30605,0xf206711020475),(30615,0xf1066f1020473),(30625,0xf1066d1020471),
(30635,0xf1066a1010470),(30645,0xf10668101046e),(30655,0xf00666101046c),(30665,0xf00663100046b),
(30675,0xf006611000469),(30685,0xef065f1000467)] = true := by
  decide +kernel

private def c6_111 : run g6 6 4096 256 cl6 30695 [
(30695,0xef65cff466),(30705,0xef65aff464),(30715,0xee658ff462),(30725,0xef655fe461),
(30735,0xee653fe45f),(30745,0xed651fe45d),(30755,0xee64efd45c),(30765,0xed64cfd45a),
(30775,0xed64afd458),(30785,0xec648fc457),(30795,0xed645fc455),(30805,0xec643fc453),
(30815,0xeb641fb452),(30825,0xec63efb450),(30835,0xeb63cfb44f),(30845,0xeb63afb44d),
(30855,0xea638fb44b),(30865,0xeb635fa44a),(30875,0xea633fa448),(30885,0xea631fa446),
(30895,0xe962ff9445),(30905,0xe962cf9443),(30915,0xe962af8442),(30925,0xe8628f8440),
(30935,0xe8626f843e),(30945,0xe8623f743d),(30955,0xe8621f743b),(30965,0xe761ff643a),
(30975,0xe761df6438),(30985,0xe661bf6436),(30995,0xe7618f6435),(31005,0xe6616f6433),
(31015,0xe6614f5432),(31025,0xe5612f5430),(31035,0xe5610f542e),(31045,0xe560df442d),
(31055,0xe560bf442b),(31065,0xe4609f342a),(31075,0xe4607f3428),(31085,0xe4605f2427),
(31095,0xe4602f3425),(31105,0xe4600f3423),(31115,0xe35fef2422),(31125,0xe35fcf2420),
(31135,0xe25faf141f),(31145,0xe35f7f141d),(31155,0xe25f5f041c),(31165,0xe25f3f041a),
(31175,0xe15f1f0419),(31185,0xe15eff0417),(31195,0xe15edef416),(31205,0xe05ebef414),
(31215,0xe15e8ef412),(31225,0xe05e6ee411)] = true := by
  decide +kernel

private def c6_112 : run g6 6 4096 256 cl6 31235 [
(31235,0xe05e4ee40f),(31245,0xe05e2ee40e),(31255,0xdf5e0ee40c),(31265,0xdf5deed40b),
(31275,0xde5dced409),(31285,0xde5daec408),(31295,0xdf5d7ed406),(31305,0xde5d5ec405),
(31315,0xde5d3ec403),(31325,0xdd5d1eb402),(31335,0xdd5cfeb400),(31345,0xdd5cdea3ff),
(31355,0xdc5cbeb3fd),(31365,0xdc5c9ea3fc),(31375,0xdc5c7ea3fa),(31385,0xdc5c4e93f9),
(31395,0xdc5c2e93f7),(31405,0xdb5c0e93f6),(31415,0xdb5bee93f4),(31425,0xdb5bce83f3),
(31435,0xda5bae83f1),(31445,0xda5b8e73f0),(31455,0xda5b6e83ee),(31465,0xd95b4e73ed),
(31475,0xd95b2e63ec),(31485,0xd95b0e63ea),(31495,0xd85aee63e9),(31505,0xd85ace63e7),
(31515,0xd85aae53e6),(31525,0xd85a8e53e4),(31535,0xd75a6e53e3),(31545,0xd75a4e53e1),
(31555,0xd85a1e43e0),(31565,0xd759fe43de),(31575,0xd759de43dd),(31585,0xd759be33dc),
(31595,0xd6599e33da),(31605,0xd6597e23d9),(31615,0xd6595e33d7),(31625,0xd6593e23d6),
(31635,0xd5591e23d4),(31645,0xd558fe13d3),(31655,0xd558de23d1),(31665,0xd558be13d0),
(31675,0xd4589e03cf),(31685,0xd4587e13cd),(31695,0xd4585e03cc),(31705,0xd4583e03ca),
(31715,0xd3581df3c9),(31725,0xd357fdf3c8),(31735,0xd357ddf3c6),(31745,0xd357bde3c5),
(31755,0xd2579df3c3),(31765,0xd2577de3c2),(31775,0xd1576dd3c1),(31785,0xd1574de3bf),
(31795,0xd0572dd3be)] = true := by
  decide +kernel

private def c6_113 : run g6 6 4096 256 cl6 31805 [
(31805,0xd0570dd3bc),(31815,0xd056edc3bb),(31825,0xd056cdc3ba),(31835,0xd056adc3b8),
(31845,0xcf568db3b7),(31855,0xcf566dc3b5),(31865,0xcf564db3b4),(31875,0xcf562da3b3),
(31885,0xcf560db3b1),(31895,0xce55eda3b0),(31905,0xce55cd93af),(31915,0xce55ada3ad),
(31925,0xce558d93ac),(31935,0xce556da3aa),(31945,0xcd555d93a9),(31955,0xcc553d83a8),
(31965,0xcc551d93a6),(31975,0xcc54fd83a5),(31985,0xcc54dd73a4),(31995,0xcc54bd83a2),
(32005,0xcc549d73a1),(32015,0xcb547d63a0),(32025,0xcb545d739e),(32035,0xcb543d639d),
(32045,0xca542d639c),(32055,0xca540d639a),(32065,0xca53ed5399),(32075,0xca53cd5398),
(32085,0xca53ad5396),(32095,0xc9538d4395),(32105,0xc9536d4394),(32115,0xc9534d4392),
(32125,0xc8533d4391),(32135,0xc8531d3390),(32145,0xc852fd338e),(32155,0xc852dd338d),
(32165,0xc852bd238c),(32175,0xc8529d338a),(32185,0xc7527d2389),(32195,0xc6526d2388),
(32205,0xc6524d1387),(32215,0xc6522d1385),(32225,0xc6520d1384),(32235,0xc651ed0383),
(32245,0xc651cd1381),(32255,0xc551bd0380),(32265,0xc5519d037f),(32275,0xc5517d037d),
(32285,0xc5515cf37c),(32295,0xc5513cf37b),(32305,0xc4512ce37a),(32315,0xc4510cf378),
(32325,0xc350ece377),(32335,0xc350cce376),(32345,0xc350acd375),(32355,0xc3508ce373),
(32365,0xc2507cd372),(32375,0xc2505cc371),(32385,0xc2503cd36f),(32395,0xc2501cc36e),
(32405,0xc1500cc36d)] = true := by
  decide +kernel

private def c6_114 : run g6 6 4096 256 cl6 32415 [
(32415,0xc14fecb36c),(32425,0xc14fccc36a),(32435,0xc14facb369),(32445,0xc14f8cb368),
(32455,0xc04f7ca367),(32465,0xc04f5cb365),(32475,0xc04f3ca364),(32485,0xc04f1ca363),
(32495,0xbf4f0c9362),(32505,0xbf4eeca360),(32515,0xbf4ecc935f),(32525,0xbf4eac935e),
(32535,0xbe4e9c835d),(32545,0xbe4e7c935b),(32555,0xbe4e5c835a),(32565,0xbe4e3c8359),
(32575,0xbd4e2c7358),(32585,0xbd4e0c7357),(32595,0xbd4dec7355),(32605,0xbd4dcc7354),
(32615,0xbc4dbc6353),(32625,0xbc4d9c6352),(32635,0xbc4d7c6350),(32645,0xbb4d6c634f),
(32655,0xbc4d4c534e),(32665,0xbc4d2c534d),(32675,0xbc4d0c434c),(32685,0xbb4cfc534a),
(32695,0xbb4cdc5349),(32705,0xbb4cbc4348),(32715,0xba4cac4347),(32725,0xba4c8c3346),
(32735,0xba4c6c4344),(32745,0xba4c4c3343),(32755,0xb94c3c3342),(32765,0xb94c1c2341),
(32775,0xb94bfc2340),(32785,0xb84bec233e),(32795,0xb94bcc233d),(32805,0xb94bac233c),
(32815,0xb84b9c133b),(32825,0xb84b7c133a),(32835,0xb84b5c0339),(32845,0xb74b4c1337),
(32855,0xb74b2c0336),(32865,0xb74b0c0335),(32875,0xb64afc0334),(32885,0xb64adbf333),
(32895,0xb74abbf332),(32905,0xb64aabf330),(32915,0xb64a8bf32f),(32925,0xb64a6bf32e),
(32935,0xb54a5be32d),(32945,0xb54a3be32c),(32955,0xb54a1bd32b),(32965,0xb44a0be329),
(32975,0xb549ebe328),(32985,0xb449dbd327),(32995,0xb449bbd326),(33005,0xb4499bc325),
(33015,0xb3498bc324),(33025,0xb3496bc323),(33035,0xb4494bc321),(33045,0xb3493bc320)] = true := by
  decide +kernel

private def c6_115 : run g6 6 4096 256 cl6 33055 [
(33055,0xb3491bb31f),(33065,0xb2490bb31e),(33075,0xb248ebb31d),(33085,0xb248cba31c),
(33095,0xb248bba31b),(33105,0xb2489bb319),(33115,0xb1488ba318),(33125,0xb1486ba317),
(33135,0xb1484b9316),(33145,0xb0483b9315),(33155,0xb1481b9314),(33165,0xb0480b8313),
(33175,0xb047eb8312),(33185,0xb047cb8311),(33195,0xaf47bb830f),(33205,0xb0479b830e),
(33215,0xaf478b830d),(33225,0xaf476b730c),(33235,0xae475b730b),(33245,0xae473b730a),
(33255,0xaf471b6309),(33265,0xae470b6308),(33275,0xae46eb6307),(33285,0xad46db5306),
(33295,0xae46bb6304),(33305,0xad46ab6303),(33315,0xad468b5302),(33325,0xac467b5301),
(33335,0xac465b5300),(33345,0xad463b42ff),(33355,0xac462b42fe),(33365,0xac460b42fd),
(33375,0xab45fb32fc),(33385,0xac45db32fb),(33395,0xab45cb32fa),(33405,0xab45ab22f9),
(33415,0xaa459b32f7),(33425,0xab457b32f6),(33435,0xaa456b22f5),(33445,0xaa454b22f4),
(33455,0xaa453b22f3),(33465,0xaa451b22f2),(33475,0xa9450b12f1),(33485,0xa944eb12f0),
(33495,0xa944db12ef),(33505,0xa944bb02ee),(33515,0xa844ab02ed),(33525,0xa9448b02ec),
(33535,0xa8447b02eb),(33545,0xa8445af2ea),(33555,0xa7444af2e9),(33565,0xa8442af2e8),
(33575,0xa7441ae2e7),(33585,0xa743faf2e5),(33595,0xa743eaf2e4),(33605,0xa743caf2e3),
(33615,0xa643bae2e2),(33625,0xa7439ae2e1),(33635,0xa6438ae2e0),(33645,0xa6436ae2df),
(33655,0xa5435ad2de),(33665,0xa6433ad2dd),(33675,0xa5432ad2dc),(33685,0xa5430ad2db)] = true := by
  decide +kernel

private def c6_116 : run g6 6 4096 256 cl6 33695 [
(33695,0xa542fac2da),(33705,0xa542dac2d9),(33715,0xa442cac2d8),(33725,0xa542aac2d7),
(33735,0xa4429ab2d6),(33745,0xa3428ab2d5),(33755,0xa4426ab2d4),(33765,0xa3425ab2d3),
(33775,0xa4423aa2d2),(33785,0xa3422aa2d1),(33795,0xa3420aa2d0),(33805,0xa341faa2cf),
(33815,0xa341daa2ce),(33825,0xa241ca92cd),(33835,0xa241ba92cc),(33845,0xa2419a92cb),
(33855,0xa1418a92ca),(33865,0xa2416a82c9),(33875,0xa1415a82c8),(33885,0xa2413a82c7),
(33895,0xa1412a82c6),(33905,0xa0411a82c5),(33915,0xa140fa72c4),(33925,0xa040ea72c3),
(33935,0xa040ca72c2),(33945,0xa040ba72c1),(33955,0x9f40aa72c0),(33965,0xa0408a62bf),
(33975,0x9f407a62be),(33985,0x9f405a62bd),(33995,0x9f404a62bc),(34005,0x9e403a62bb),
(34015,0x9f401a52ba),(34025,0x9e400a52b9),(34035,0x9f3fea52b8),(34045,0x9e3fda52b7),
(34055,0x9d3fca52b6),(34065,0x9e3faa42b5),(34075,0x9d3f9a42b4),(34085,0x9e3f7a42b3),
(34095,0x9d3f6a42b2),(34105,0x9c3f5a32b2),(34115,0x9d3f3a32b1),(34125,0x9c3f2a22b0),
(34135,0x9c3f1a22af),(34145,0x9c3efa22ae),(34155,0x9c3eea22ad),(34165,0x9c3eca22ac),
(34175,0x9c3eba22ab),(34185,0x9b3eaa12aa),(34195,0x9b3e8a12a9),(34205,0x9b3e7a12a8),
(34215,0x9a3e6a12a7),(34225,0x9b3e4a12a6),(34235,0x9a3e3a12a5),(34245,0x9a3e2a12a4),
(34255,0x9a3e0a02a3),(34265,0x9a3dfa02a2),(34275,0x993dea02a1),(34285,0x9a3dca02a0),
(34295,0x993db9f2a0),(34305,0x993da9f29f),(34315,0x993d89f29e),(34325,0x993d79e29d)] = true := by
  decide +kernel

private def c6_117 : run g6 6 4096 256 cl6 34335 [
(34335,0x983d69e29c),(34345,0x983d49e29b),(34355,0x983d39e29a),(34365,0x973d29e299),
(34375,0x983d09e298),(34385,0x973cf9e297),(34395,0x973ce9e296),(34405,0x973cc9d295),
(34415,0x973cb9c295),(34425,0x963ca9c294),(34435,0x973c89c293),(34445,0x963c79c292),
(34455,0x963c69c291),(34465,0x953c59c290),(34475,0x963c39c28f),(34485,0x963c29c28e),
(34495,0x953c19b28d),(34505,0x963bf9b28c),(34515,0x953be9b28b),(34525,0x953bd9a28b),
(34535,0x943bc9a28a),(34545,0x953ba9a289),(34555,0x943b99a288),(34565,0x943b89a287),
(34575,0x943b69a286),(34585,0x943b59a285),(34595,0x933b49a284),(34605,0x933b399283),
(34615,0x933b198283),(34625,0x933b098282),(34635,0x933af98281),(34645,0x933ad98280),
(34655,0x933ac9827f),(34665,0x923ab9827e),(34675,0x923aa9827d),(34685,0x923a89827c),
(34695,0x923a79727c),(34705,0x913a69727b),(34715,0x913a59727a),(34725,0x923a397279),
(34735,0x913a296278),(34745,0x913a196277),(34755,0x903a096276),(34765,0x9139e96275),
(34775,0x9039d95275),(34785,0x9039c95274),(34795,0x9039b95273),(34805,0x9039995272),
(34815,0x9039895271),(34825,0x8f39795270),(34835,0x8f3969526f),(34845,0x8f3959426f),
(34855,0x8f3939426e),(34865,0x8f3929426d),(34875,0x8e3919426c),(34885,0x8e3909426b),
(34895,0x8f38e9426a),(34905,0x8e38d94269),(34915,0x8e38c93269),(34925,0x8d38b93268),
(34935,0x8d38a93267),(34945,0x8e38893266),(34955,0x8d38793265),(34965,0x8d38693264)] = true := by
  decide +kernel

private def c6_118 : run g6 6 4096 256 cl6 34975 [
(34975,0x8c38591264),(34985,0x8c38491263),(34995,0x8d38291262),(35005,0x8c38191261),
(35015,0x8c38091260),(35025,0x8c37f9125f),(35035,0x8b37e9025f),(35045,0x8c37c9025e),
(35055,0x8c37b9025d),(35065,0x8b37a9025c),(35075,0x8b3799025b),(35085,0x8a3788f25b),
(35095,0x8b3768f25a),(35105,0x8b3758f259),(35115,0x8a3748f258),(35125,0x8a3738f257),
(35135,0x8a3728f256),(35145,0x893718e256),(35155,0x8a36f8e255),(35165,0x8a36e8e254),
(35175,0x8936d8e253),(35185,0x8936c8e252),(35195,0x8936b8d252),(35205,0x8836a8d251),
(35215,0x893688d250),(35225,0x893678d24f),(35235,0x883668d24e),(35245,0x883658c24e),
(35255,0x883648c24d),(35265,0x873638c24c),(35275,0x883618c24b),(35285,0x883608d24a),
(35295,0x8735f8c24a),(35305,0x8735e8c249),(35315,0x8735d8c248),(35325,0x8635c8c247),
(35335,0x8635b8c246),(35345,0x873598b246),(35355,0x873588b245),(35365,0x863578b244),
(35375,0x863568b243),(35385,0x863558b242),(35395,0x853548a242),(35405,0x853538a241),
(35415,0x863518a240),(35425,0x863508a23f),(35435,0x8534f8923f),(35445,0x8534e8923e),
(35455,0x8534d8923d),(35465,0x8434c8923c),(35475,0x8434b8923b),(35485,0x8434a8823b),
(35495,0x843498823a),(35505,0x8434788239),(35515,0x8434688238),(35525,0x8434588238),
(35535,0x8334488237),(35545,0x8334388236),(35555,0x8334288235),(35565,0x8334187235),
(35575,0x8234087234),(35585,0x8233f87233),(35595,0x8333d87232),(35605,0x8333c86232)] = true := by
  decide +kernel

private def c6_119 : run g6 6 4096 256 cl6 35615 [
(35615,0x8233b86231),(35625,0x8233a86230),(35635,0x823398622f),(35645,0x823388522f),
(35655,0x813378522e),(35665,0x813368622d),(35675,0x813358622c),(35685,0x813348522c),
(35695,0x803338522b),(35705,0x803328522a),(35715,0x8133085229),(35725,0x8132f84229),
(35735,0x8032e84228),(35745,0x8032d84227),(35755,0x8032c84226),(35765,0x8032b83226),
(35775,0x8032a83225),(35785,0x7f32984224),(35795,0x7f32884223),(35805,0x7f32783223),
(35815,0x7f32683222),(35825,0x7e32583221),(35835,0x7e32483220),(35845,0x7e32382220),
(35855,0x7e3228221f),(35865,0x7f3208221e),(35875,0x7e31f8121e),(35885,0x7e31e8221d),
(35895,0x7e31d8221c),(35905,0x7e31c8221b),(35915,0x7e31b8121b),(35925,0x7d31a8121a),
(35935,0x7d31981219),(35945,0x7d31881218),(35955,0x7d31780218),(35965,0x7d31681217),
(35975,0x7c31581216),(35985,0x7c31480216),(35995,0x7c31380215),(36005,0x7c31280214),
(36015,0x7c31180213),(36025,0x7c3107f213),(36035,0x7b30f7f212),(36045,0x7b30e80211),
(36055,0x7b30d7f211),(36065,0x7b30c7f210),(36075,0x7b30b7f20f),(36085,0x7a30a7e20f),
(36095,0x7a3097e20e),(36105,0x7a3087e20d),(36115,0x7a3077e20c),(36125,0x7a3067e20c),
(36135,0x7a3057e20b),(36145,0x7a3047e20a),(36155,0x793037d20a),(36165,0x793027d209),
(36175,0x793017d208),(36185,0x793007d208),(36195,0x792ff7d207),(36205,0x792fe7d206),
(36215,0x782fd7d205),(36225,0x782fc7c205),(36235,0x782fb7c204),(36245,0x782fa7c203)] = true := by
  decide +kernel

private def c6_120 : run g6 6 4096 256 cl6 36255 [
(36255,0x782f97c203),(36265,0x782f87c202),(36275,0x782f77c201),(36285,0x772f67b201),
(36295,0x772f57b200),(36305,0x772f47b1ff),(36315,0x772f37b1ff),(36325,0x772f27b1fe),
(36335,0x772f17b1fd),(36345,0x772f07a1fd),(36355,0x772ef7a1fc),(36365,0x762ee7a1fb),
(36375,0x762ed7a1fb),(36385,0x762ec7a1fa),(36395,0x762eb7a1f9),(36405,0x762ea791f9),
(36415,0x762e9791f8),(36425,0x762e8791f7),(36435,0x762e7791f7),(36445,0x762e6791f6),
(36455,0x752e5791f5),(36465,0x752e4781f5),(36475,0x752e3781f4),(36485,0x752e2791f3),
(36495,0x752e1781f3),(36505,0x752e0781f2),(36515,0x752df781f1),(36525,0x752de771f1),
(36535,0x752dd781f0),(36545,0x752dc781ef),(36555,0x742db771ef),(36565,0x732db771ee),
(36575,0x732da771ed),(36585,0x732d9771ed),(36595,0x732d8771ec),(36605,0x732d7771eb),
(36615,0x732d6761eb),(36625,0x732d5761ea),(36635,0x732d4771e9),(36645,0x732d3761e9),
(36655,0x732d2761e8),(36665,0x732d1751e8),(36675,0x722d0751e7),(36685,0x722cf761e6),
(36695,0x722ce751e6),(36705,0x722cd751e5),(36715,0x722cc751e4),(36725,0x712cc741e4),
(36735,0x712cb751e3),(36745,0x712ca751e2),(36755,0x712c9741e2),(36765,0x712c8741e1),
(36775,0x712c7741e1),(36785,0x712c6741e0),(36795,0x712c5741df),(36805,0x712c4731df),
(36815,0x712c3731de),(36825,0x712c2741dd),(36835,0x702c1731dd),(36845,0x6f2c1731dc),
(36855,0x6f2c0721dc),(36865,0x6f2bf731db),(36875,0x6f2be731da),(36885,0x6f2bd721da)] = true := by
  decide +kernel

private def c6_121 : run g6 6 4096 256 cl6 36895 [
(36895,0x6f2bc721d9),(36905,0x6f2bb731d8),(36915,0x6f2ba721d8),(36925,0x6f2b9721d7),
(36935,0x6f2b8711d7),(36945,0x6e2b8721d6),(36955,0x6e2b7721d5),(36965,0x6e2b6711d5),
(36975,0x6e2b5711d4),(36985,0x6e2b4701d4),(36995,0x6e2b3711d3),(37005,0x6e2b2711d2),
(37015,0x6e2b1701d2),(37025,0x6e2b0701d1),(37035,0x6d2b0711d0),(37045,0x6d2af701d0),
(37055,0x6d2ae701cf),(37065,0x6d2ad6f1cf),(37075,0x6d2ac701ce),(37085,0x6d2ab701cd),
(37095,0x6d2aa6f1cd),(37105,0x6d2a9701cc),(37115,0x6d2a86f1cc),(37125,0x6c2a86f1cb),
(37135,0x6c2a76f1ca),(37145,0x6c2a66f1ca),(37155,0x6c2a56f1c9),(37165,0x6c2a46e1c9),
(37175,0x6c2a36e1c8),(37185,0x6c2a26f1c7),(37195,0x6b2a26e1c7),(37205,0x6b2a16e1c6),
(37215,0x6b2a06d1c6),(37225,0x6b29f6e1c5),(37235,0x6b29e6d1c5),(37245,0x6b29d6d1c4),
(37255,0x6b29c6e1c3),(37265,0x6a29c6d1c3),(37275,0x6a29b6d1c2),(37285,0x6a29a6c1c2),
(37295,0x6a2996d1c1),(37305,0x6a2986d1c0),(37315,0x6a2976c1c0),(37325,0x6a2966d1bf),
(37335,0x692966c1bf),(37345,0x692956c1be),(37355,0x692946b1be),(37365,0x692936c1bd),
(37375,0x692926c1bc),(37385,0x692916b1bc),(37395,0x682916c1bb),(37405,0x682906b1bb),
(37415,0x6828f6b1ba),(37425,0x6828e6b1b9),(37435,0x6828d6b1b9),(37445,0x6828c6b1b8),
(37455,0x6728c6a1b8),(37465,0x6728b6b1b7),(37475,0x6828a6a1b7),(37485,0x682896a1b6),
(37495,0x682886b1b5),(37505,0x682876a1b5),(37515,0x672876a1b4),(37525,0x67286691b4)] = true := by
  decide +kernel

private def c6_122 : run g6 6 4096 256 cl6 37535 [
(37535,0x672856a1b3),(37545,0x67284691b3),(37555,0x67283691b2),(37565,0x67282691b2),
(37575,0x66282691b1),(37585,0x66281691b0),(37595,0x66280691b0),(37605,0x6627f691af),
(37615,0x6627e681af),(37625,0x6527e691ae),(37635,0x6527d681ae),(37645,0x6627c681ad),
(37655,0x6627b671ad),(37665,0x6627a681ac),(37675,0x6527a681ab),(37685,0x65279671ab),
(37695,0x65278681aa),(37705,0x65277671aa),(37715,0x65276671a9),(37725,0x64276671a9),
(37735,0x64275671a8),(37745,0x64274661a8),(37755,0x64273671a7),(37765,0x64272661a7),
(37775,0x64272661a6),(37785,0x64271671a5),(37795,0x64270661a5),(37805,0x6426f661a4),
(37815,0x6426e661a4),(37825,0x6326e661a3),(37835,0x6326d651a3),(37845,0x6326c661a2),
(37855,0x6326b651a2),(37865,0x6326a651a1),(37875,0x6226a651a1),(37885,0x63269651a0),
(37895,0x63268641a0),(37905,0x632676519f),(37915,0x622676519e),(37925,0x622666419e),
(37935,0x622656519d),(37945,0x622646419d),(37955,0x622636419c),(37965,0x612636419c),
(37975,0x622626419b),(37985,0x622616419b),(37995,0x622606419a),(38005,0x612606319a),
(38015,0x6125f64199),(38025,0x6125e63199),(38035,0x6125d63198),(38045,0x6025d63198),
(38055,0x6025c63197),(38065,0x6125b62197),(38075,0x6125a63196),(38085,0x6025a62196),
(38095,0x6025962195),(38105,0x6025862195),(38115,0x6025762194),(38125,0x6025663193),
(38135,0x5f25662193),(38145,0x6025562192),(38155,0x6025462192),(38165,0x6025362191)] = true := by
  decide +kernel

private def c6_123 : run g6 6 4096 256 cl6 38175 [
(38175,0x5f25361191),(38185,0x5f25262190),(38195,0x5f25161190),(38205,0x5f2506118f),
(38215,0x5f2506118f),(38225,0x5f24f6118e),(38235,0x5f24e6118e),(38245,0x5e24e6118d),
(38255,0x5e24d6018d),(38265,0x5e24c6118c),(38275,0x5e24b6018c),(38285,0x5e24b6018b),
(38295,0x5e24a6018b),(38305,0x5e2496018a),(38315,0x5e2486018a),(38325,0x5d24860189),
(38335,0x5d2475f189),(38345,0x5e24660188),(38355,0x5e2455f188),(38365,0x5d24560187),
(38375,0x5d2445f187),(38385,0x5d2435f186),(38395,0x5c2435f186),(38405,0x5d2425f185),
(38415,0x5d2415e185),(38425,0x5d2405f184),(38435,0x5c2405e184),(38445,0x5c23f5f183),
(38455,0x5c23e5e183),(38465,0x5c23e5e182),(38475,0x5c23d5e182),(38485,0x5c23c5e181),
(38495,0x5c23b5e181),(38505,0x5b23b5e180),(38515,0x5b23a5d180),(38525,0x5c2395e17f),
(38535,0x5b2395d17f),(38545,0x5b2385d17f),(38555,0x5b2375d17e),(38565,0x5b2365c17e),
(38575,0x5b2365d17d),(38585,0x5b2355c17d),(38595,0x5b2345d17c),(38605,0x5a2345c17c),
(38615,0x5a2335c17b),(38625,0x5a2325c17b),(38635,0x5b2315c17a),(38645,0x5a2315c17a),
(38655,0x5a2305c179),(38665,0x5a22f5c179),(38675,0x5922f5c178),(38685,0x5a22e5b178),
(38695,0x5a22d5c177),(38705,0x5922d5b177),(38715,0x5922c5c176),(38725,0x5922b5b176),
(38735,0x5922b5b175),(38745,0x5922a5b175),(38755,0x592295a175),(38765,0x592285b174),
(38775,0x582285a174),(38785,0x592275b173),(38795,0x592265a173),(38805,0x582265a172)] = true := by
  decide +kernel

private def c6_124 : run g6 6 4096 256 cl6 38815 [
(38815,0x582255a172),(38825,0x592245a171),(38835,0x582245a171),(38845,0x582235a170),
(38855,0x582225a170),(38865,0x572225a16f),(38875,0x582215916f),(38885,0x582205a16e),
(38895,0x572205916e),(38905,0x5721f5916e),(38915,0x5821e5916d),(38925,0x5721e5916d),
(38935,0x5721d5916c),(38945,0x5721c5816c),(38955,0x5621c5916b),(38965,0x5721b5816b),
(38975,0x5721a5916a),(38985,0x5621a5816a),(38995,0x5621959169),(39005,0x5721858169),
(39015,0x5621858169),(39025,0x5621758168),(39035,0x5621657168),(39045,0x5621658167),
(39055,0x5621557167),(39065,0x5621458166),(39075,0x5521457166),(39085,0x5621358165),
(39095,0x5621257165),(39105,0x5521257165),(39115,0x5521157164),(39125,0x5521056164),
(39135,0x5521057163),(39145,0x5520f56163),(39155,0x5520e57162),(39165,0x5420e56162),
(39175,0x5520d57161),(39185,0x5520c56161),(39195,0x5420c56161),(39205,0x5520b56160),
(39215,0x5420b56160),(39225,0x5420a5615f),(39235,0x542095515f),(39245,0x542095615e),
(39255,0x542085515e),(39265,0x542075615d),(39275,0x532075515d),(39285,0x542065515d),
(39295,0x542055515c),(39305,0x532055515c),(39315,0x532045515b),(39325,0x532045515b),
(39335,0x532035515a),(39345,0x532025515a),(39355,0x522025415a),(39365,0x5320154159),
(39375,0x5320054159),(39385,0x5220054158),(39395,0x531ff54158),(39405,0x531fe54157),
(39415,0x521fe54157),(39425,0x521fd53157),(39435,0x521fd54156),(39445,0x521fc53156)] = true := by
  decide +kernel

private def c6_125 : run g6 6 4096 256 cl6 39455 [
(39455,0x521fb54155),(39465,0x521fb53155),(39475,0x521fa54154),(39485,0x511fa53154),
(39495,0x511f953154),(39505,0x521f853153),(39515,0x511f853153),(39525,0x511f753152),
(39535,0x521f653152),(39545,0x511f652152),(39555,0x511f553151),(39565,0x501f552151),
(39575,0x511f453150),(39585,0x511f352150),(39595,0x501f35214f),(39605,0x511f25214f),
(39615,0x501f25114f),(39625,0x501f15214e),(39635,0x501f05114e),(39645,0x501f05214d),
(39655,0x501ef5114d),(39665,0x4f1ef5114d),(39675,0x501ee5114c),(39685,0x501ed5114c),
(39695,0x4f1ed5114b),(39705,0x501ec5114b),(39715,0x501eb5014b),(39725,0x4f1eb5114a),
(39735,0x501ea5014a),(39745,0x4f1ea51149),(39755,0x4f1e950149),(39765,0x4e1e951148),
(39775,0x4f1e850148),(39785,0x4f1e750148),(39795,0x4e1e750147),(39805,0x4f1e650147),
(39815,0x4e1e650146),(39825,0x4e1e550146),(39835,0x4f1e44f146),(39845,0x4e1e450145),
(39855,0x4e1e34f145),(39865,0x4e1e350144),(39875,0x4e1e24f144),(39885,0x4e1e14f144),
(39895,0x4e1e14f143),(39905,0x4e1e04f143),(39915,0x4d1e04f142),(39925,0x4e1df4f142),
(39935,0x4d1df4e142),(39945,0x4d1de4f141),(39955,0x4e1dd4e141),(39965,0x4d1dd4e141),
(39975,0x4d1dc4f140),(39985,0x4d1dc4e140),(39995,0x4d1db4f13f),(40005,0x4d1da4e13f),
(40015,0x4d1da4e13f),(40025,0x4d1d94e13e),(40035,0x4c1d94e13e),(40045,0x4d1d84e13d),
(40055,0x4c1d84e13d),(40065,0x4c1d74d13d),(40075,0x4d1d64e13c),(40085,0x4c1d64d13c)] = true := by
  decide +kernel

private def c6_126 : run g6 6 4096 256 cl6 40095 [
(40095,0x4c1d54e13b),(40105,0x4c1d54d13b),(40115,0x4c1d44d13b),(40125,0x4b1d44d13a),
(40135,0x4c1d34d13a),(40145,0x4b1d34c13a),(40155,0x4b1d24d139),(40165,0x4c1d14c139),
(40175,0x4b1d14d138),(40185,0x4b1d04c138),(40195,0x4b1d04c138),(40205,0x4b1cf4d137),
(40215,0x4a1cf4c137),(40225,0x4b1ce4d136),(40235,0x4b1cd4c136),(40245,0x4b1cd4c136),
(40255,0x4b1cc4c135),(40265,0x4a1cc4c135),(40275,0x4b1cb4b135),(40285,0x4a1cb4c134),
(40295,0x4a1ca4b134),(40305,0x4a1ca4c133),(40315,0x4a1c94b133),(40325,0x4a1c84b133),
(40335,0x4a1c84b132),(40345,0x4a1c74b132),(40355,0x4a1c74b132),(40365,0x4a1c64b131),
(40375,0x491c64b131),(40385,0x4a1c54a131),(40395,0x491c54b130),(40405,0x491c44a130),
(40415,0x491c44b12f),(40425,0x491c34a12f),(40435,0x4a1c24a12f),(40445,0x491c24a12e),
(40455,0x491c14a12e),(40465,0x491c14a12e),(40475,0x491c04a12d),(40485,0x481c04a12d),
(40495,0x491bf4a12c),(40505,0x481bf4a12c),(40515,0x491be4912c),(40525,0x481be4a12b),
(40535,0x481bd4912b),(40545,0x481bd4912b),(40555,0x481bc4912a),(40565,0x471bc4912a),
(40575,0x481bb4912a),(40585,0x481ba49129),(40595,0x481ba49129),(40605,0x481b949128),
(40615,0x471b949128),(40625,0x481b848128),(40635,0x471b849127),(40645,0x481b748127),
(40655,0x471b748127),(40665,0x471b649126),(40675,0x471b648126),(40685,0x471b548126),
(40695,0x471b548125),(40705,0x471b448125),(40715,0x461b447125),(40725,0x471b348124)] = true := by
  decide +kernel

private def c6_127 : run g6 6 4096 256 cl6 40735 [
(40735,0x461b348124),(40745,0x471b247124),(40755,0x461b248123),(40765,0x461b147123),
(40775,0x461b148122),(40785,0x461b047122),(40795,0x471af47122),(40805,0x461af47121),
(40815,0x461ae47121),(40825,0x461ae47121),(40835,0x461ad47120),(40845,0x461ad47120),
(40855,0x461ac46120),(40865,0x451ac4711f),(40875,0x461ab4611f),(40885,0x451ab4611f),
(40895,0x461aa4711e),(40905,0x451aa4611e),(40915,0x451a94611e),(40925,0x451a94611d),
(40935,0x451a84611d),(40945,0x451a84511d),(40955,0x451a74611c),(40965,0x451a74611c),
(40975,0x451a64511c),(40985,0x441a64611b),(40995,0x451a54511b),(41005,0x441a54511b),
(41015,0x451a44611a),(41025,0x441a44511a),(41035,0x441a34511a),(41045,0x441a345119),
(41055,0x441a245119),(41065,0x441a244119),(41075,0x441a145118),(41085,0x441a145118),
(41095,0x441a044118),(41105,0x431a045117),(41115,0x4419f44117),(41125,0x4319f44117),
(41135,0x4419e45116),(41145,0x4319e44116),(41155,0x4419d44116),(41165,0x4319d44115),
(41175,0x4319c44115),(41185,0x4319c43115),(41195,0x4319b44114),(41205,0x4319b44114),
(41215,0x4319a43114),(41225,0x4319a44113),(41235,0x4219a43113),(41245,0x4319943113),
(41255,0x4219944112),(41265,0x4219843112),(41275,0x4219843112),(41285,0x4219743111),
(41295,0x4219743111),(41305,0x4219643111),(41315,0x4219643110),(41325,0x4219543110),
(41335,0x4219542110),(41345,0x421944310f),(41355,0x411944310f),(41365,0x421934210f)] = true := by
  decide +kernel

private def c6_128 : run g6 6 4096 256 cl6 41375 [
(41375,0x411934310e),(41385,0x421924210e),(41395,0x411924210e),(41405,0x421914310d),
(41415,0x411914210d),(41425,0x421904210d),(41435,0x411904210c),(41445,0x411904210c),
(41455,0x4118f4210c),(41465,0x4018f4210b),(41475,0x4118e4210b),(41485,0x4018e4110b),
(41495,0x4118d4110b),(41505,0x4018d4210a),(41515,0x4118c4110a),(41525,0x4018c4110a),
(41535,0x4118b42109),(41545,0x4018b41109),(41555,0x4118a41109),(41565,0x4018a41108),
(41575,0x4118941108),(41585,0x4018941108),(41595,0x3f18941107),(41605,0x4018841107),
(41615,0x3f18840107),(41625,0x4018741106),(41635,0x3f18741106),(41645,0x4018640106),
(41655,0x3f18640106),(41665,0x4018540105),(41675,0x3f18540105),(41685,0x4018440105),
(41695,0x3f18440104),(41705,0x4018340104),(41715,0x3f18340104),(41725,0x3f18340103),
(41735,0x3f18240103),(41745,0x3f1823f103),(41755,0x3f18140102),(41765,0x3e18140102),
(41775,0x3f1803f102),(41785,0x3e1803f102),(41795,0x3f17f40101),(41805,0x3e17f3f101),
(41815,0x3e17f3f101),(41825,0x3e17e3f100),(41835,0x3e17e3f100),(41845,0x3e17d3f100),
(41855,0x3e17d3f0ff),(41865,0x3e17c3f0ff),(41875,0x3e17c3f0ff),(41885,0x3e17b3e0ff),
(41895,0x3e17b3f0fe),(41905,0x3d17b3e0fe),(41915,0x3e17a3e0fe),(41925,0x3d17a3f0fd),
(41935,0x3e1793e0fd),(41945,0x3d1793e0fd),(41955,0x3e1783f0fc),(41965,0x3d1783e0fc),
(41975,0x3e1773e0fc),(41985,0x3d1773d0fc),(41995,0x3d1773e0fb),(42005,0x3d1763e0fb)] = true := by
  decide +kernel

private def c6_129 : run g6 6 4096 256 cl6 42015 [
(42015,0x3d1763d0fb),(42025,0x3d1753e0fa),(42035,0x3d1753e0fa),(42045,0x3d1743d0fa),
(42055,0x3d1743e0f9),(42065,0x3c1743e0f9),(42075,0x3d1733d0f9),(42085,0x3c1733d0f9),
(42095,0x3d1723d0f8),(42105,0x3c1723d0f8),(42115,0x3d1713d0f8),(42125,0x3c1713d0f7),
(42135,0x3c1713d0f7),(42145,0x3c1703d0f7),(42155,0x3c1703c0f7),(42165,0x3c16f3d0f6),
(42175,0x3c16f3d0f6),(42185,0x3c16e3c0f6),(42195,0x3c16e3d0f5),(42205,0x3b16e3d0f5),
(42215,0x3c16d3c0f5),(42225,0x3b16d3c0f5),(42235,0x3c16c3c0f4),(42245,0x3b16c3c0f4),
(42255,0x3c16b3c0f4),(42265,0x3b16b3c0f3),(42275,0x3b16b3c0f3),(42285,0x3b16a3c0f3),
(42295,0x3b16a3b0f3),(42305,0x3b1693c0f2),(42315,0x3b1693c0f2),(42325,0x3a1693b0f2),
(42335,0x3b1683c0f1),(42345,0x3a1683c0f1),(42355,0x3b1673b0f1),(42365,0x3a1673b0f1),
(42375,0x3b1663c0f0),(42385,0x3a1663b0f0),(42395,0x3a1663b0f0),(42405,0x3b1653c0ef),
(42415,0x3a1653b0ef),(42425,0x3b1643b0ef),(42435,0x3a1643b0ef),(42445,0x3a1643b0ee),
(42455,0x3a1633b0ee),(42465,0x3a1633a0ee),(42475,0x3a1623a0ee),(42485,0x3a1623b0ed),
(42495,0x391623a0ed),(42505,0x3a1613a0ed),(42515,0x391613b0ec),(42525,0x3a1603a0ec),
(42535,0x391603a0ec),(42545,0x391603a0ec),(42555,0x3915f3a0eb),(42565,0x3915f3a0eb),
(42575,0x3a15e3a0eb),(42585,0x3915e390eb),(42595,0x3a15d3a0ea),(42605,0x3915d3a0ea),
(42615,0x3915d390ea),(42625,0x3915c3a0e9),(42635,0x3915c3a0e9),(42645,0x3915b390e9)] = true := by
  decide +kernel

private def c6_130 : run g6 6 4096 256 cl6 42655 [
(42655,0x3915b390e9),(42665,0x3815b3a0e8),(42675,0x3915a390e8),(42685,0x3815a390e8),
(42695,0x39159390e8),(42705,0x38159390e7),(42715,0x38159390e7),(42725,0x39158390e7),
(42735,0x38158390e6),(42745,0x38158390e6),(42755,0x38157390e6),(42765,0x38157380e6),
(42775,0x38156390e5),(42785,0x38156390e5),(42795,0x37156380e5),(42805,0x38155380e5),
(42815,0x37155390e4),(42825,0x38154380e4),(42835,0x38154380e4),(42845,0x37154380e4),
(42855,0x38153380e3),(42865,0x37153380e3),(42875,0x38152380e3),(42885,0x37152370e3),
(42895,0x37152380e2),(42905,0x37151380e2),(42915,0x37151370e2),(42925,0x37151370e2),
(42935,0x37150380e1),(42945,0x37150380e1),(42955,0x3714f370e1),(42965,0x3714f380e0),
(42975,0x3614f380e0),(42985,0x3714e370e0),(42995,0x3614e370e0),(43005,0x3714d380df),
(43015,0x3714d370df),(43025,0x3614d370df),(43035,0x3714c370df),(43045,0x3614c370de),
(43055,0x3614c370de),(43065,0x3614b370de),(43075,0x3614b360de),(43085,0x3614a370dd),
(43095,0x3614a370dd),(43105,0x3614a360dd),(43115,0x36149360dd),(43125,0x36149370dc),
(43135,0x35149360dc),(43145,0x36148360dc),(43155,0x35148360dc),(43165,0x36147370db),
(43175,0x36147360db),(43185,0x35147360db),(43195,0x36146360db),(43205,0x35146360da),
(43215,0x35146360da),(43225,0x35145360da),(43235,0x35145350da),(43245,0x36144360d9),
(43255,0x35144360d9),(43265,0x35144350d9),(43275,0x35143350d9),(43285,0x35143360d8)] = true := by
  decide +kernel

private def c6_131 : run g6 6 4096 256 cl6 43295 [
(43295,0x34143360d8),(43305,0x35142350d8),(43315,0x35142350d8),(43325,0x34142360d7),
(43335,0x35141350d7),(43345,0x34141350d7),(43355,0x35140350d7),(43365,0x35140350d6),
(43375,0x34140350d6),(43385,0x3513f350d6),(43395,0x3413f340d6),(43405,0x3413f350d5),
(43415,0x3413e350d5),(43425,0x3413e350d5),(43435,0x3413e340d5),(43445,0x3413d350d4),
(43455,0x3413d350d4),(43465,0x3413c340d4),(43475,0x3413c340d4),(43485,0x3413c340d4),
(43495,0x3413b340d3),(43505,0x3413b340d3),(43515,0x3313b340d3),(43525,0x3413a340d3),
(43535,0x3313a340d2),(43545,0x3313a340d2),(43555,0x34139340d2),(43565,0x33139330d2),
(43575,0x33139340d1),(43585,0x33138340d1),(43595,0x33138340d1),(43605,0x33138330d1),
(43615,0x33137340d0),(43625,0x33137340d0),(43635,0x33136330d0),(43645,0x33136330d0),
(43655,0x33136340cf),(43665,0x33135330cf),(43675,0x33135330cf),(43685,0x32135330cf),
(43695,0x33134330cf),(43705,0x33134330ce),(43715,0x32134330ce),(43725,0x33133330ce),
(43735,0x32133320ce),(43745,0x32133330cd),(43755,0x33132330cd),(43765,0x32132330cd),
(43775,0x32132320cd),(43785,0x32131330cc),(43795,0x32131330cc),(43805,0x32131320cc),
(43815,0x32130320cc),(43825,0x32130320cc),(43835,0x31130330cb),(43845,0x3212f320cb),
(43855,0x3212f320cb),(43865,0x3112f320cb),(43875,0x3212e320ca),(43885,0x3112e320ca),
(43895,0x3112e320ca),(43905,0x3212d320ca),(43915,0x3112d320c9),(43925,0x3112d320c9)] = true := by
  decide +kernel

private def c6_132 : run g6 6 4096 256 cl6 43935 [
(43935,0x3112c320c9),(43945,0x3112c310c9),(43955,0x3112c310c9),(43965,0x3112b320c8),
(43975,0x3112b320c8),(43985,0x3012b310c8),(43995,0x3112a310c8),(44005,0x3112a320c7),
(44015,0x3012a310c7),(44025,0x31129310c7),(44035,0x31129310c7),(44045,0x30129310c7),
(44055,0x31128310c6),(44065,0x30128310c6),(44075,0x30128310c6),(44085,0x31127310c6),
(44095,0x30127310c5),(44105,0x30127310c5),(44115,0x31126310c5),(44125,0x30126300c5),
(44135,0x30126300c5),(44145,0x30125310c4),(44155,0x30125310c4),(44165,0x30125300c4),
(44175,0x30124300c4),(44185,0x30124310c3),(44195,0x2f124310c3),(44205,0x30123300c3),
(44215,0x30123300c3),(44225,0x2f123300c3),(44235,0x30122300c2),(44245,0x30122300c2),
(44255,0x2f122300c2),(44265,0x30121300c2),(44275,0x2f121300c1),(44285,0x2f121300c1),
(44295,0x30120300c1),(44305,0x2f120300c1),(44315,0x2f1202f0c1),(44325,0x3011f300c0),
(44335,0x2f11f300c0),(44345,0x2f11f2f0c0),(44355,0x3011e2f0c0),(44365,0x2f11e2f0c0),
(44375,0x2f11e300bf),(44385,0x2e11e2f0bf),(44395,0x2f11d2f0bf),(44405,0x2f11d2f0bf),
(44415,0x2e11d300be),(44425,0x2f11c2f0be),(44435,0x2f11c2f0be),(44445,0x2e11c2f0be),
(44455,0x2f11b2f0be),(44465,0x2e11b2f0bd),(44475,0x2e11b2f0bd),(44485,0x2f11a2f0bd),
(44495,0x2e11a2f0bd),(44505,0x2e11a2e0bd),(44515,0x2f1192f0bc),(44525,0x2e1192f0bc),
(44535,0x2e1192e0bc),(44545,0x2e1192e0bc),(44555,0x2e1182e0bc),(44565,0x2e1182f0bb)] = true := by
  decide +kernel

private def c6_133 : run g6 6 4096 256 cl6 44575 [
(44575,0x2e1182e0bb),(44585,0x2e1172e0bb),(44595,0x2e1172e0bb),(44605,0x2d1172f0ba),
(44615,0x2e1162e0ba),(44625,0x2e1162e0ba),(44635,0x2d1162e0ba),(44645,0x2e1152e0ba),
(44655,0x2e1152e0b9),(44665,0x2d1152e0b9),(44675,0x2d1152e0b9),(44685,0x2e1142e0b9),
(44695,0x2d1142d0b9),(44705,0x2d1142e0b8),(44715,0x2e1132e0b8),(44725,0x2d1132e0b8),
(44735,0x2d1132d0b8),(44745,0x2d1122d0b8),(44755,0x2d1122e0b7),(44765,0x2d1122e0b7),
(44775,0x2d1112d0b7),(44785,0x2d1112d0b7),(44795,0x2d1112d0b7),(44805,0x2c1112e0b6),
(44815,0x2d1102d0b6),(44825,0x2d1102d0b6),(44835,0x2c1102d0b6),(44845,0x2d10f2d0b6),
(44855,0x2d10f2d0b5),(44865,0x2c10f2d0b5),(44875,0x2c10f2d0b5),(44885,0x2d10e2d0b5),
(44895,0x2c10e2c0b5),(44905,0x2c10e2d0b4),(44915,0x2d10d2d0b4),(44925,0x2c10d2d0b4),
(44935,0x2c10d2c0b4),(44945,0x2d10c2c0b4),(44955,0x2c10c2d0b3),(44965,0x2c10c2d0b3),
(44975,0x2c10c2c0b3),(44985,0x2c10b2c0b3),(44995,0x2c10b2c0b3),(45005,0x2c10b2d0b2),
(45015,0x2c10a2c0b2),(45025,0x2c10a2c0b2),(45035,0x2b10a2c0b2),(45045,0x2b10a2c0b2),
(45055,0x2c1092c0b1),(45065,0x2b1092c0b1),(45075,0x2b1092c0b1),(45085,0x2c1082c0b1),
(45095,0x2b1082b0b1),(45105,0x2b1082c0b0),(45115,0x2c1072c0b0),(45125,0x2b1072c0b0),
(45135,0x2b1072b0b0),(45145,0x2b1072b0b0),(45155,0x2b1062c0af),(45165,0x2b1062c0af),
(45175,0x2b1062c0af),(45185,0x2b1052b0af),(45195,0x2b1052b0af),(45205,0x2b1052b0af)] = true := by
  decide +kernel

private def c6_134 : run g6 6 4096 256 cl6 45215 [
(45215,0x2a1052c0ae),(45225,0x2b1042b0ae),(45235,0x2b1042b0ae),(45245,0x2a1042b0ae),
(45255,0x2b1032b0ae),(45265,0x2b1032b0ad),(45275,0x2b1032b0ad),(45285,0x2a1032b0ad),
(45295,0x2b1022b0ad),(45305,0x2b1022a0ad),(45315,0x2a1022b0ac),(45325,0x2a1022b0ac),
(45335,0x2b1012b0ac),(45345,0x2a1012b0ac),(45355,0x2a1012a0ac),(45365,0x2b1002b0ab),
(45375,0x2a1002b0ab),(45385,0x2a1002b0ab),(45395,0x2a1002a0ab),(45405,0x2a0ff2a0ab),
(45415,0x2a0ff2a0ab),(45425,0x2a0ff2b0aa),(45435,0x2a0fe2a0aa),(45445,0x2a0fe2a0aa),
(45455,0x2a0fe2a0aa),(45465,0x290fe2a0aa),(45475,0x2a0fd2a0a9),(45485,0x2a0fd2a0a9),
(45495,0x290fd2a0a9),(45505,0x290fd2a0a9),(45515,0x2a0fc2a0a9),(45525,0x290fc290a9),
(45535,0x290fc2a0a8),(45545,0x2a0fb2a0a8),(45555,0x2a0fb2a0a8),(45565,0x290fb290a8),
(45575,0x290fb290a8),(45585,0x2a0fa2a0a7),(45595,0x290fa2a0a7),(45605,0x290fa2a0a7),
(45615,0x290fa290a7),(45625,0x290f9290a7),(45635,0x290f9290a7),(45645,0x290f92a0a6),
(45655,0x290f8290a6),(45665,0x290f8290a6),(45675,0x290f8290a6),(45685,0x280f8290a6),
(45695,0x290f7290a5),(45705,0x290f7290a5),(45715,0x280f7290a5),(45725,0x280f7290a5),
(45735,0x290f6290a5),(45745,0x290f6280a5),(45755,0x280f6290a4),(45765,0x280f6290a4),
(45775,0x290f5290a4),(45785,0x280f5280a4),(45795,0x280f5280a4),(45805,0x290f4290a3),
(45815,0x280f4290a3),(45825,0x280f4290a3),(45835,0x280f4280a3),(45845,0x290f3280a3)] = true := by
  decide +kernel

private def c6_135 : run g6 6 4096 256 cl6 45855 [
(45855,0x280f3280a3),(45865,0x280f3290a2),(45875,0x280f3290a2),(45885,0x280f2280a2),
(45895,0x280f2280a2),(45905,0x280f2280a2),(45915,0x270f2280a2),(45925,0x280f1280a1),
(45935,0x280f1280a1),(45945,0x270f1280a1),(45955,0x270f1280a1),(45965,0x280f0280a1),
(45975,0x280f0280a0),(45985,0x270f0280a0),(45995,0x270f0280a0),(46005,0x280ef280a0),
(46015,0x270ef270a0),(46025,0x270ef270a0),(46035,0x280ee2809f),(46045,0x270ee2809f),
(46055,0x270ee2809f),(46065,0x270ee2709f),(46075,0x280ed2709f),(46085,0x270ed2709f),
(46095,0x270ed2809e),(46105,0x270ed2809e),(46115,0x270ec2709e),(46125,0x270ec2709e),
(46135,0x270ec2709e),(46145,0x270ec2709e),(46155,0x270eb2809d),(46165,0x270eb2709d),
(46175,0x270eb2709d),(46185,0x260eb2709d),(46195,0x270ea2709d),(46205,0x270ea2609d),
(46215,0x260ea2709c),(46225,0x260ea2709c),(46235,0x270e92709c),(46245,0x270e92709c),
(46255,0x260e92609c),(46265,0x260e92609c),(46275,0x270e82709b),(46285,0x260e82709b),
(46295,0x260e82709b),(46305,0x260e82609b),(46315,0x270e72609b),(46325,0x260e72609b),
(46335,0x260e72709a),(46345,0x260e72709a),(46355,0x260e62609a),(46365,0x260e62609a),
(46375,0x260e62609a),(46385,0x260e62609a),(46395,0x260e527099),(46405,0x260e526099),
(46415,0x260e526099),(46425,0x250e526099),(46435,0x250e526099),(46445,0x260e425099),
(46455,0x260e426098),(46465,0x250e426098),(46475,0x250e426098),(46485,0x260e326098)] = true := by
  decide +kernel

private def c6_136 : run g6 6 4096 256 cl6 46495 [
(46495,0x250e325098),(46505,0x250e325098),(46515,0x250e326097),(46525,0x260e226097),
(46535,0x250e226097),(46545,0x250e225097),(46555,0x250e225097),(46565,0x260e125097),
(46575,0x250e126096),(46585,0x250e126096),(46595,0x250e125096),(46605,0x250e025096),
(46615,0x250e025096),(46625,0x250e025096),(46635,0x250e025096),(46645,0x250df25095),
(46655,0x250df25095),(46665,0x250df25095),(46675,0x250df25095),(46685,0x240df25095),
(46695,0x250de24095),(46705,0x250de25094),(46715,0x240de25094),(46725,0x240de25094),
(46735,0x250dd25094),(46745,0x250dd25094),(46755,0x240dd24094),(46765,0x240dd25093),
(46775,0x250dc25093),(46785,0x250dc25093),(46795,0x240dc25093),(46805,0x240dc24093),
(46815,0x250db24093),(46825,0x240db24093),(46835,0x240db25092),(46845,0x240db25092),
(46855,0x240db24092),(46865,0x240da24092),(46875,0x240da24092),(46885,0x240da24092),
(46895,0x240da25091),(46905,0x240d924091),(46915,0x240d924091),(46925,0x240d924091),
(46935,0x230d924091),(46945,0x240d824091),(46955,0x240d823091),(46965,0x240d824090),
(46975,0x230d824090),(46985,0x230d824090),(46995,0x240d724090),(47005,0x240d724090),
(47015,0x230d723090),(47025,0x230d72408f),(47035,0x240d62408f),(47045,0x240d62408f),
(47055,0x230d62408f),(47065,0x230d62308f),(47075,0x230d62308f),(47085,0x240d52308f),
(47095,0x230d52408e),(47105,0x230d52408e),(47115,0x230d52308e),(47125,0x230d42308e)] = true := by
  decide +kernel

private def c6_137 : run g6 6 4096 256 cl6 47135 [
(47135,0x230d42308e),(47145,0x230d42308e),(47155,0x230d42408d),(47165,0x220d42308d),
(47175,0x230d32308d),(47185,0x230d32308d),(47195,0x230d32308d),(47205,0x220d32308d),
(47215,0x230d22308d),(47225,0x230d22308c),(47235,0x230d22308c),(47245,0x220d22308c),
(47255,0x220d22308c),(47265,0x230d12308c),(47275,0x230d12208c),(47285,0x220d12208c),
(47295,0x220d12308b),(47305,0x230d02308b),(47315,0x230d02308b),(47325,0x220d02308b),
(47335,0x220d02208b),(47345,0x220d02208b),(47355,0x230cf2208b),(47365,0x220cf2308a),
(47375,0x220cf2308a),(47385,0x220cf2208a),(47395,0x220cf2208a),(47405,0x220ce2208a),
(47415,0x220ce2208a),(47425,0x220ce2208a),(47435,0x220ce23089),(47445,0x220cd22089),
(47455,0x220cd22089),(47465,0x220cd22089),(47475,0x220cd22089),(47485,0x210cd22089),
(47495,0x220cc21089),(47505,0x220cc22088),(47515,0x220cc22088),(47525,0x210cc22088),
(47535,0x210cc22088),(47545,0x220cb22088),(47555,0x220cb21088),(47565,0x210cb21088),
(47575,0x210cb22087),(47585,0x220ca22087),(47595,0x220ca22087),(47605,0x210ca22087),
(47615,0x210ca21087),(47625,0x210ca21087),(47635,0x220c921087),(47645,0x210c922086),
(47655,0x210c922086),(47665,0x210c921086),(47675,0x210c921086),(47685,0x210c821086),
(47695,0x210c821086),(47705,0x210c821086),(47715,0x210c822085),(47725,0x200c821085),
(47735,0x210c721085),(47745,0x210c721085),(47755,0x210c721085),(47765,0x210c721085)] = true := by
  decide +kernel

private def c6_138 : run g6 6 4096 256 cl6 47775 [
(47775,0x210c621085),(47785,0x210c621084),(47795,0x210c621084),(47805,0x210c621084),
(47815,0x200c621084),(47825,0x210c521084),(47835,0x210c521084),(47845,0x210c520084),
(47855,0x200c521083),(47865,0x200c521083),(47875,0x210c421083),(47885,0x210c421083),
(47895,0x200c421083),(47905,0x200c420083),(47915,0x200c420083),(47925,0x210c320083),
(47935,0x210c321082),(47945,0x200c321082),(47955,0x200c321082),(47965,0x200c320082),
(47975,0x210c220082),(47985,0x200c220082),(47995,0x200c220082),(48005,0x200c221081),
(48015,0x200c221081),(48025,0x200c120081),(48035,0x200c120081),(48045,0x200c120081),
(48055,0x200c120081),(48065,0x1f0c120081),(48075,0x200c020081),(48085,0x200c020080),
(48095,0x200c020080),(48105,0x200c020080),(48115,0x1f0c020080),(48125,0x200bf20080),
(48135,0x200bf20080),(48145,0x200bf1f080),(48155,0x1f0bf2007f),(48165,0x1f0bf2007f),
(48175,0x200be2007f),(48185,0x200be2007f),(48195,0x1f0be2007f),(48205,0x1f0be1f07f),
(48215,0x1f0be1f07f),(48225,0x200bd1f07f),(48235,0x200bd2007e),(48245,0x1f0bd2007e),
(48255,0x1f0bd2007e),(48265,0x1f0bd1f07e),(48275,0x1f0bd1f07e),(48285,0x1f0bc1f07e),
(48295,0x1f0bc1f07e),(48305,0x1f0bc2007d),(48315,0x1f0bc2007d),(48325,0x1f0bc1f07d),
(48335,0x1f0bb1f07d),(48345,0x1f0bb1f07d),(48355,0x1f0bb1f07d),(48365,0x1f0bb1f07d),
(48375,0x1e0bb1f07d),(48385,0x1f0ba1f07c),(48395,0x1f0ba1f07c),(48405,0x1f0ba1f07c)] = true := by
  decide +kernel

private def c6_139 : run g6 6 4096 256 cl6 48415 [
(48415,0x1f0ba1f07c),(48425,0x1e0ba1f07c),(48435,0x1f0b91f07c),(48445,0x1f0b91f07c),
(48455,0x1f0b91e07c),(48465,0x1e0b91f07b),(48475,0x1e0b91f07b),(48485,0x1f0b81f07b),
(48495,0x1f0b81f07b),(48505,0x1f0b81f07b),(48515,0x1e0b81e07b),(48525,0x1e0b81e07b),
(48535,0x1e0b81e07b),(48545,0x1f0b71f07a),(48555,0x1e0b71f07a),(48565,0x1e0b71f07a),
(48575,0x1e0b71e07a),(48585,0x1e0b71e07a),(48595,0x1f0b61e07a),(48605,0x1e0b61e07a),
(48615,0x1e0b61e07a),(48625,0x1e0b61f079),(48635,0x1e0b61f079),(48645,0x1e0b61e079),
(48655,0x1e0b51e079),(48665,0x1e0b51e079),(48675,0x1e0b51e079),(48685,0x1e0b51e079),
(48695,0x1d0b51e079),(48705,0x1e0b41e078),(48715,0x1e0b41e078),(48725,0x1e0b41e078),
(48735,0x1e0b41e078),(48745,0x1d0b41e078),(48755,0x1e0b31e078),(48765,0x1e0b31e078),
(48775,0x1e0b31d078),(48785,0x1e0b31e077),(48795,0x1d0b31e077),(48805,0x1d0b31e077),
(48815,0x1e0b21e077),(48825,0x1e0b21e077),(48835,0x1d0b21d077),(48845,0x1d0b21d077),
(48855,0x1d0b21d077),(48865,0x1e0b11e076),(48875,0x1e0b11e076),(48885,0x1d0b11e076),
(48895,0x1d0b11e076),(48905,0x1d0b11d076),(48915,0x1d0b11d076),(48925,0x1e0b01d076),
(48935,0x1d0b01d076),(48945,0x1d0b01d076),(48955,0x1d0b01e075),(48965,0x1d0b01e075),
(48975,0x1d0b01d075),(48985,0x1d0af1d075),(48995,0x1d0af1d075),(49005,0x1d0af1d075),
(49015,0x1d0af1d075),(49025,0x1d0af1d075),(49035,0x1d0ae1d074),(49045,0x1d0ae1d074)] = true := by
  decide +kernel

private def c6_140 : run g6 6 4096 256 cl6 49055 [
(49055,0x1d0ae1d074),(49065,0x1d0ae1d074),(49075,0x1d0ae1d074),(49085,0x1c0ae1d074),
(49095,0x1d0ad1d074),(49105,0x1d0ad1c074),(49115,0x1d0ad1c074),(49125,0x1c0ad1d073),
(49135,0x1c0ad1d073),(49145,0x1c0ad1d073),(49155,0x1d0ac1d073),(49165,0x1d0ac1d073),
(49175,0x1c0ac1c073),(49185,0x1c0ac1c073),(49195,0x1c0ac1c073),(49205,0x1d0ab1d072),
(49215,0x1d0ab1d072),(49225,0x1c0ab1d072),(49235,0x1c0ab1d072),(49245,0x1c0ab1c072),
(49255,0x1c0ab1c072),(49265,0x1d0aa1c072),(49275,0x1c0aa1c072),(49285,0x1c0aa1c072),
(49295,0x1c0aa1d071),(49305,0x1c0aa1d071),(49315,0x1c0aa1c071),(49325,0x1c0a91c071),
(49335,0x1c0a91c071),(49345,0x1c0a91c071),(49355,0x1c0a91c071),(49365,0x1c0a91c071),
(49375,0x1b0a91d070),(49385,0x1c0a81c070),(49395,0x1c0a81c070),(49405,0x1c0a81c070),
(49415,0x1c0a81c070),(49425,0x1b0a81c070),(49435,0x1b0a81c070),(49445,0x1c0a71c070),
(49455,0x1c0a71b070),(49465,0x1c0a71c06f),(49475,0x1c0a71c06f),(49485,0x1b0a71c06f),
(49495,0x1b0a71c06f),(49505,0x1c0a61c06f),(49515,0x1c0a61c06f),(49525,0x1c0a61b06f),
(49535,0x1b0a61b06f),(49545,0x1b0a61b06f),(49555,0x1b0a61c06e),(49565,0x1c0a51c06e),
(49575,0x1c0a51c06e),(49585,0x1b0a51c06e),(49595,0x1b0a51b06e),(49605,0x1b0a51b06e),
(49615,0x1b0a51b06e),(49625,0x1c0a41b06e),(49635,0x1b0a41b06e),(49645,0x1b0a41c06d),
(49655,0x1b0a41c06d),(49665,0x1b0a41c06d),(49675,0x1b0a41b06d),(49685,0x1b0a31b06d)] = true := by
  decide +kernel

private def c6_141 : run g6 6 4096 256 cl6 49695 [
(49695,0x1b0a31b06d),(49705,0x1b0a31b06d),(49715,0x1b0a31b06d),(49725,0x1b0a31b06d),
(49735,0x1b0a31c06c),(49745,0x1b0a21b06c),(49755,0x1b0a21b06c),(49765,0x1b0a21b06c),
(49775,0x1b0a21b06c),(49785,0x1b0a21b06c),(49795,0x1a0a21b06c),(49805,0x1b0a11b06c),
(49815,0x1b0a11a06c),(49825,0x1b0a11a06c),(49835,0x1b0a11b06b),(49845,0x1a0a11b06b),
(49855,0x1a0a11b06b),(49865,0x1b0a01b06b),(49875,0x1b0a01b06b),(49885,0x1b0a01b06b),
(49895,0x1b0a01a06b),(49905,0x1a0a01a06b),(49915,0x1a0a01a06b),(49925,0x1a0a01b06a),
(49935,0x1b09f1b06a),(49945,0x1b09f1b06a),(49955,0x1a09f1b06a),(49965,0x1a09f1a06a),
(49975,0x1a09f1a06a),(49985,0x1a09f1a06a),(49995,0x1b09e1a06a),(50005,0x1b09e1a06a),
(50015,0x1a09e1b069),(50025,0x1a09e1b069),(50035,0x1a09e1b069),(50045,0x1a09e1a069),
(50055,0x1b09d1a069),(50065,0x1a09d1a069),(50075,0x1a09d1a069),(50085,0x1a09d1a069),
(50095,0x1a09d1a069),(50105,0x1a09d1a069),(50115,0x1a09d1b068),(50125,0x1a09c1a068),
(50135,0x1a09c1a068),(50145,0x1a09c1a068),(50155,0x1a09c1a068),(50165,0x1a09c1a068),
(50175,0x1909c1a068),(50185,0x1a09b1a068),(50195,0x1a09b19068),(50205,0x1a09b19068),
(50215,0x1a09b1a067),(50225,0x1a09b1a067),(50235,0x1909b1a067),(50245,0x1909b1a067),
(50255,0x1a09a1a067),(50265,0x1a09a1a067),(50275,0x1a09a19067),(50285,0x1909a19067),
(50295,0x1909a19067),(50305,0x1909a1a066),(50315,0x1a0991a066),(50325,0x1a0991a066)] = true := by
  decide +kernel

private def c6_142 : run g6 6 4096 256 cl6 50335 [
(50335,0x1a0991a066),(50345,0x190991a066),(50355,0x1909919066),(50365,0x1909919066),
(50375,0x1909919066),(50385,0x1a09819066),(50395,0x1a09819066),(50405,0x190981a065),
(50415,0x190981a065),(50425,0x190981a065),(50435,0x1909819065),(50445,0x1909819065),
(50455,0x1909719065),(50465,0x1909719065),(50475,0x1909719065),(50485,0x1909719065),
(50495,0x1909719065),(50505,0x190971a064),(50515,0x1909619064),(50525,0x1909619064),
(50535,0x1909619064),(50545,0x1909619064),(50555,0x1909619064),(50565,0x1909619064),
(50575,0x1809619064),(50585,0x1909519064),(50595,0x1909518064),(50605,0x1909519063),
(50615,0x1909519063),(50625,0x1909519063),(50635,0x1809519063),(50645,0x1809519063),
(50655,0x1909419063),(50665,0x1909419063),(50675,0x1909418063),(50685,0x1909418063),
(50695,0x1809418063),(50705,0x1809418063),(50715,0x1809419062),(50725,0x1909319062),
(50735,0x1909319062),(50745,0x1909319062),(50755,0x1809319062),(50765,0x1809318062),
(50775,0x1809318062),(50785,0x1809318062),(50795,0x1909218062),(50805,0x1909218062),
(50815,0x1809219061),(50825,0x1809219061),(50835,0x1809219061),(50845,0x1809218061),
(50855,0x1809218061),(50865,0x1909118061),(50875,0x1809118061),(50885,0x1809118061),
(50895,0x1809118061),(50905,0x1809118061),(50915,0x1809119060),(50925,0x1809118060),
(50935,0x1809018060),(50945,0x1809018060),(50955,0x1809018060),(50965,0x1809018060)] = true := by
  decide +kernel

private def c6_143 : run g6 6 4096 256 cl6 50975 [
(50975,0x1809018060),(50985,0x1809018060),(50995,0x1709018060),(51005,0x1808f18060),
(51015,0x1808f17060),(51025,0x1808f1805f),(51035,0x1808f1805f),(51045,0x1808f1805f),
(51055,0x1708f1805f),(51065,0x1708f1805f),(51075,0x1808e1805f),(51085,0x1808e1805f),
(51095,0x1808e1805f),(51105,0x1808e1705f),(51115,0x1708e1705f),(51125,0x1708e1705f),
(51135,0x1708e1805e),(51145,0x1808d1805e),(51155,0x1808d1805e),(51165,0x1808d1805e),
(51175,0x1708d1805e),(51185,0x1708d1705e),(51195,0x1708d1705e),(51205,0x1708d1705e),
(51215,0x1708d1705e),(51225,0x1808c1705e),(51235,0x1808c1705e),(51245,0x1708c1805d),
(51255,0x1708c1805d),(51265,0x1708c1805d),(51275,0x1708c1705d),(51285,0x1708c1705d),
(51295,0x1808b1705d),(51305,0x1708b1705d),(51315,0x1708b1705d),(51325,0x1708b1705d),
(51335,0x1708b1705d),(51345,0x1708b1705d),(51355,0x1708b1805c),(51365,0x1708a1705c),
(51375,0x1708a1705c),(51385,0x1708a1705c),(51395,0x1708a1705c),(51405,0x1708a1705c),
(51415,0x1708a1705c),(51425,0x1708a1705c),(51435,0x1608a1705c),(51445,0x170891705c),
(51455,0x170891605c),(51465,0x170891705b),(51475,0x170891705b),(51485,0x170891705b),
(51495,0x160891705b),(51505,0x160891705b),(51515,0x170881705b),(51525,0x170881705b),
(51535,0x170881705b),(51545,0x170881605b),(51555,0x170881605b),(51565,0x160881605b),
(51575,0x160881705a),(51585,0x160881705a),(51595,0x170871705a),(51605,0x170871705a)] = true := by
  decide +kernel

private def c6_144 : run g6 6 4096 256 cl6 51615 [
(51615,0x170871705a),(51625,0x160871705a),(51635,0x160871605a),(51645,0x160871605a),
(51655,0x160871605a),(51665,0x160871605a),(51675,0x170861605a),(51685,0x170861605a),
(51695,0x1608617059),(51705,0x1608617059),(51715,0x1608617059),(51725,0x1608616059),
(51735,0x1608616059),(51745,0x1708516059),(51755,0x1708516059),(51765,0x1608516059),
(51775,0x1608516059),(51785,0x1608516059),(51795,0x1608516059),(51805,0x1608517058),
(51815,0x1608517058),(51825,0x1608416058),(51835,0x1608416058),(51845,0x1608416058),
(51855,0x1608416058),(51865,0x1608416058),(51875,0x1608416058),(51885,0x1608416058),
(51895,0x1508416058),(51905,0x1608316058),(51915,0x1608315058),(51925,0x1608316057),
(51935,0x1608316057),(51945,0x1608316057),(51955,0x1608316057),(51965,0x1508316057),
(51975,0x1508316057),(51985,0x1608216057),(51995,0x1608216057),(52005,0x1608216057),
(52015,0x1608215057),(52025,0x1608215057),(52035,0x1508215057),(52045,0x1508216056),
(52055,0x1508216056),(52065,0x1608116056),(52075,0x1608116056),(52085,0x1608116056),
(52095,0x1608116056),(52105,0x1508115056),(52115,0x1508115056),(52125,0x1508115056),
(52135,0x1508115056),(52145,0x1608015056),(52155,0x1608015056),(52165,0x1608016055),
(52175,0x1508016055),(52185,0x1508016055),(52195,0x1508016055),(52205,0x1508015055),
(52215,0x1508015055),(52225,0x1607f15055),(52235,0x1607f15055),(52245,0x1507f15055)] = true := by
  decide +kernel

private def c6_145 : run g6 6 4096 256 cl6 52255 [
(52255,0x1507f15055),(52265,0x1507f15055),(52275,0x1507f15055),(52285,0x1507f16054),
(52295,0x1507f16054),(52305,0x1507f15054),(52315,0x1507e15054),(52325,0x1507e15054),
(52335,0x1507e15054),(52345,0x1507e15054),(52355,0x1507e15054),(52365,0x1507e15054),
(52375,0x1507e15054),(52385,0x1407e15054),(52395,0x1507d15054),(52405,0x1507d14054),
(52415,0x1507d15053),(52425,0x1507d15053),(52435,0x1507d15053),(52445,0x1507d15053),
(52455,0x1407d15053),(52465,0x1407d15053),(52475,0x1507c15053),(52485,0x1507c15053),
(52495,0x1507c15053),(52505,0x1507c14053),(52515,0x1507c14053),(52525,0x1407c14053),
(52535,0x1407c15052),(52545,0x1407c15052),(52555,0x1407c15052),(52565,0x1507b15052),
(52575,0x1507b15052),(52585,0x1507b15052),(52595,0x1507b15052),(52605,0x1407b14052),
(52615,0x1407b14052),(52625,0x1407b14052),(52635,0x1407b14052),(52645,0x1507a14052),
(52655,0x1507a14052),(52665,0x1507a15051),(52675,0x1407a15051),(52685,0x1407a15051),
(52695,0x1407a15051),(52705,0x1407a15051),(52715,0x1407a14051),(52725,0x1407a14051),
(52735,0x1507914051),(52745,0x1507914051),(52755,0x1407914051),(52765,0x1407914051),
(52775,0x1407914051),(52785,0x1407914051),(52795,0x1407915050),(52805,0x1407915050),
(52815,0x1407914050),(52825,0x1407814050),(52835,0x1407814050),(52845,0x1407814050),
(52855,0x1407814050),(52865,0x1407814050),(52875,0x1407814050),(52885,0x1407814050)] = true := by
  decide +kernel

private def c6_146 : run g6 6 4096 256 cl6 52895 [
(52895,0x1407814050),(52905,0x1307814050),(52915,0x1407714050),(52925,0x140771404f),
(52935,0x140771404f),(52945,0x140771404f),(52955,0x140771404f),(52965,0x140771404f),
(52975,0x130771404f),(52985,0x130771404f),(52995,0x130771404f),(53005,0x140761404f),
(53015,0x140761404f),(53025,0x140761304f),(53035,0x140761304f),(53045,0x140761304f),
(53055,0x130761304f),(53065,0x130761404e),(53075,0x130761404e),(53085,0x130761404e),
(53095,0x140751404e),(53105,0x140751404e),(53115,0x140751404e),(53125,0x140751404e),
(53135,0x130751304e),(53145,0x130751304e),(53155,0x130751304e),(53165,0x130751304e),
(53175,0x130751304e),(53185,0x140741304e),(53195,0x140741404d),(53205,0x140741404d),
(53215,0x130741404d),(53225,0x130741404d),(53235,0x130741404d),(53245,0x130741304d),
(53255,0x130741304d),(53265,0x130741304d),(53275,0x140731304d),(53285,0x140731304d),
(53295,0x130731304d),(53305,0x130731304d),(53315,0x130731304d),(53325,0x130731304d),
(53335,0x130731404c),(53345,0x130731404c),(53355,0x130731304c),(53365,0x140721304c),
(53375,0x130721304c),(53385,0x130721304c),(53395,0x130721304c),(53405,0x130721304c),
(53415,0x130721304c),(53425,0x130721304c),(53435,0x130721304c),(53445,0x130721304c),
(53455,0x120721304c),(53465,0x130711204c),(53475,0x130711304b),(53485,0x130711304b),
(53495,0x130711304b),(53505,0x130711304b),(53515,0x130711304b),(53525,0x130711304b)] = true := by
  decide +kernel

private def c6_147 : run g6 6 4096 256 cl6 53535 [
(53535,0x120711304b),(53545,0x120711304b),(53555,0x130701304b),(53565,0x130701304b),
(53575,0x130701304b),(53585,0x130701204b),(53595,0x130701204b),(53605,0x130701204b),
(53615,0x120701304a),(53625,0x120701304a),(53635,0x120701304a),(53645,0x120701304a),
(53655,0x1306f1304a),(53665,0x1306f1304a),(53675,0x1306f1304a),(53685,0x1306f1304a),
(53695,0x1206f1204a),(53705,0x1206f1204a),(53715,0x1206f1204a),(53725,0x1206f1204a),
(53735,0x1206f1204a),(53745,0x1306e1204a),(53755,0x1306e1204a),(53765,0x1306e13049),
(53775,0x1306e13049),(53785,0x1206e13049),(53795,0x1206e13049),(53805,0x1206e13049),
(53815,0x1206e12049),(53825,0x1206e12049),(53835,0x1206e12049),(53845,0x1306d12049),
(53855,0x1306d12049),(53865,0x1206d12049),(53875,0x1206d12049),(53885,0x1206d12049),
(53895,0x1206d12049),(53905,0x1206d12049),(53915,0x1206d13048),(53925,0x1206d13048),
(53935,0x1206d12048),(53945,0x1306c12048),(53955,0x1206c12048),(53965,0x1206c12048),
(53975,0x1206c12048),(53985,0x1206c12048),(53995,0x1206c12048),(54005,0x1206c12048),
(54015,0x1206c12048),(54025,0x1206c12048),(54035,0x1106c12048),(54045,0x1206b12048),
(54055,0x1206b11048),(54065,0x1206b12047),(54075,0x1206b12047),(54085,0x1206b12047),
(54095,0x1206b12047),(54105,0x1206b12047),(54115,0x1206b12047),(54125,0x1106b12047),
(54135,0x1106b12047),(54145,0x1206a12047),(54155,0x1206a12047),(54165,0x1206a12047)] = true := by
  decide +kernel

private def c6_148 : run g6 6 4096 256 cl6 54175 [
(54175,0x1206a11047),(54185,0x1206a11047),(54195,0x1206a11047),(54205,0x1206a11047),
(54215,0x1106a12046),(54225,0x1106a12046),(54235,0x1106a12046),(54245,0x1206912046),
(54255,0x1206912046),(54265,0x1206912046),(54275,0x1206912046),(54285,0x1206912046),
(54295,0x1106911046),(54305,0x1106911046),(54315,0x1106911046),(54325,0x1106911046),
(54335,0x1106911046),(54345,0x1106911046),(54355,0x1206811046),(54365,0x1206812045),
(54375,0x1206812045),(54385,0x1106812045),(54395,0x1106812045),(54405,0x1106812045),
(54415,0x1106812045),(54425,0x1106811045),(54435,0x1106811045),(54445,0x1106811045),
(54455,0x1206711045),(54465,0x1206711045),(54475,0x1106711045),(54485,0x1106711045),
(54495,0x1106711045),(54505,0x1106711045),(54515,0x1106711045),(54525,0x1106712044),
(54535,0x1106712044),(54545,0x1106711044),(54555,0x1106711044),(54565,0x1106611044),
(54575,0x1106611044),(54585,0x1106611044),(54595,0x1106611044),(54605,0x1106611044),
(54615,0x1106611044),(54625,0x1106611044),(54635,0x1106611044),(54645,0x1106611044),
(54655,0x1106611044),(54665,0x1106511044),(54675,0x1106510044),(54685,0x1106511043),
(54695,0x1106511043),(54705,0x1106511043),(54715,0x1106511043),(54725,0x1106511043),
(54735,0x1106511043),(54745,0x1106511043),(54755,0x1006511043),(54765,0x1006511043),
(54775,0x1106411043),(54785,0x1106411043),(54795,0x1106411043),(54805,0x1106410043)] = true := by
  decide +kernel

private def c6_149 : run g6 6 4096 256 cl6 54815 [
(54815,0x1106410043),(54825,0x1106410043),(54835,0x1106410043),(54845,0x1006411042),
(54855,0x1006411042),(54865,0x1006411042),(54875,0x1006411042),(54885,0x1106311042),
(54895,0x1106311042),(54905,0x1106311042),(54915,0x1106311042),(54925,0x1106311042),
(54935,0x1106310042),(54945,0x1006310042),(54955,0x1006310042),(54965,0x1006310042),
(54975,0x1006310042),(54985,0x1006310042),(54995,0x1106210042),(55005,0x1106210042),
(55015,0x1106211041),(55025,0x1106211041),(55035,0x1006211041),(55045,0x1006211041),
(55055,0x1006211041),(55065,0x1006211041),(55075,0x1006210041),(55085,0x1006210041),
(55095,0x1006210041),(55105,0x1006210041),(55115,0x1106110041),(55125,0x1106110041),
(55135,0x1006110041),(55145,0x1006110041),(55155,0x1006110041),(55165,0x1006110041),
(55175,0x1006110041),(55185,0x1006111040),(55195,0x1006111040),(55205,0x1006110040),
(55215,0x1006110040),(55225,0x1106010040),(55235,0x1006010040),(55245,0x1006010040),
(55255,0x1006010040),(55265,0x1006010040),(55275,0x1006010040),(55285,0x1006010040),
(55295,0x1006010040),(55305,0x1006010040),(55315,0x1006010040),(55325,0x1006010040),
(55335,0x1005f10040),(55345,0x1005f0f040),(55355,0x1005f1003f),(55365,0x1005f1003f),
(55375,0x1005f1003f),(55385,0x1005f1003f),(55395,0x1005f1003f),(55405,0x1005f1003f),
(55415,0x1005f1003f),(55425,0x1005f1003f),(55435,0xf05f1003f),(55445,0xf05f1003f)] = true := by
  decide +kernel

private def c6_150 : run g6 6 4096 256 cl6 55455 [
(55455,0x1005e1003f),(55465,0x1005e1003f),(55475,0x1005e1003f),(55485,0x1005e0f03f),
(55495,0x1005e0f03f),(55505,0x1005e0f03f),(55515,0x1005e0f03f),(55525,0x1005e1003e),
(55535,0xf05e1003e),(55545,0xf05e1003e),(55555,0xf05e1003e),(55565,0xf05e1003e),
(55575,0x1005d1003e),(55585,0x1005d1003e),(55595,0x1005d1003e),(55605,0x1005d1003e),
(55615,0x1005d1003e),(55625,0x1005d0f03e),(55635,0xf05d0f03e),(55645,0xf05d0f03e),
(55655,0xf05d0f03e),(55665,0xf05d0f03e),(55675,0xf05d0f03e),(55685,0xf05d0f03e),
(55695,0x1005c0f03e),(55705,0x1005c1003d),(55715,0x1005c1003d),(55725,0x1005c1003d),
(55735,0xf05c1003d),(55745,0xf05c1003d),(55755,0xf05c1003d),(55765,0xf05c1003d),
(55775,0xf05c0f03d),(55785,0xf05c0f03d),(55795,0xf05c0f03d),(55805,0xf05c0f03d),
(55815,0x1005b0f03d),(55825,0x1005b0f03d),(55835,0x1005b0f03d),(55845,0xf05b0f03d),
(55855,0xf05b0f03d),(55865,0xf05b0f03d),(55875,0xf05b0f03d),(55885,0xf05b1003c),
(55895,0xf05b1003c),(55905,0xf05b1003c),(55915,0xf05b0f03c),(55925,0xf05b0f03c),
(55935,0x1005a0f03c),(55945,0xf05a0f03c),(55955,0xf05a0f03c),(55965,0xf05a0f03c),
(55975,0xf05a0f03c),(55985,0xf05a0f03c),(55995,0xf05a0f03c),(56005,0xf05a0f03c),
(56015,0xf05a0f03c),(56025,0xf05a0f03c),(56035,0xf05a0f03c),(56045,0xf05a0f03c),
(56055,0xe05a0f03c),(56065,0xf0590e03c),(56075,0xf0590f03b),(56085,0xf0590f03b)] = true := by
  decide +kernel

private def c6_151 : run g6 6 4096 256 cl6 56095 [
(56095,0xf0590f03b),(56105,0xf0590f03b),(56115,0xf0590f03b),(56125,0xf0590f03b),
(56135,0xf0590f03b),(56145,0xf0590f03b),(56155,0xf0590f03b),(56165,0xe0590f03b),
(56175,0xe0590f03b),(56185,0xf0580f03b),(56195,0xf0580f03b),(56205,0xf0580f03b),
(56215,0xf0580e03b),(56225,0xf0580e03b),(56235,0xf0580e03b),(56245,0xf0580e03b),
(56255,0xf0580e03b),(56265,0xf0580f03a),(56275,0xe0580f03a),(56285,0xe0580f03a),
(56295,0xe0580f03a),(56305,0xe0580f03a),(56315,0xf0570f03a),(56325,0xf0570f03a),
(56335,0xf0570f03a),(56345,0xf0570f03a),(56355,0xf0570f03a),(56365,0xf0570f03a),
(56375,0xf0570e03a),(56385,0xe0570e03a),(56395,0xe0570e03a),(56405,0xe0570e03a),
(56415,0xe0570e03a),(56425,0xe0570e03a),(56435,0xe0570e03a),(56445,0xf0560e03a),
(56455,0xf0560f039),(56465,0xf0560f039),(56475,0xf0560f039),(56485,0xf0560f039),
(56495,0xe0560f039),(56505,0xe0560f039),(56515,0xe0560f039),(56525,0xe0560e039),
(56535,0xe0560e039),(56545,0xe0560e039),(56555,0xe0560e039),(56565,0xe0560e039),
(56575,0xf0550e039),(56585,0xf0550e039),(56595,0xf0550e039),(56605,0xe0550e039),
(56615,0xe0550e039),(56625,0xe0550e039),(56635,0xe0550e039),(56645,0xe0550e039),
(56655,0xe0550f038),(56665,0xe0550f038),(56675,0xe0550f038),(56685,0xe0550e038),
(56695,0xe0550e038),(56705,0xf0540e038),(56715,0xf0540e038),(56725,0xe0540e038)] = true := by
  decide +kernel

private def c6_152 : run g6 6 4096 256 cl6 56735 [
(56735,0xe0540e038),(56745,0xe0540e038),(56755,0xe0540e038),(56765,0xe0540e038),
(56775,0xe0540e038),(56785,0xe0540e038),(56795,0xe0540e038),(56805,0xe0540e038),
(56815,0xe0540e038),(56825,0xe0540e038),(56835,0xd0540e038),(56845,0xe0530e038),
(56855,0xe0530e037),(56865,0xe0530e037),(56875,0xe0530e037),(56885,0xe0530e037),
(56895,0xe0530e037),(56905,0xe0530e037),(56915,0xe0530e037),(56925,0xe0530e037),
(56935,0xe0530e037),(56945,0xe0530e037),(56955,0xd0530e037),(56965,0xd0530e037),
(56975,0xd0530e037),(56985,0xe0520e037),(56995,0xe0520e037),(57005,0xe0520e037),
(57015,0xe0520d037),(57025,0xe0520d037),(57035,0xe0520d037),(57045,0xe0520d037),
(57055,0xe0520d037),(57065,0xe0520e036),(57075,0xd0520e036),(57085,0xd0520e036),
(57095,0xd0520e036),(57105,0xd0520e036),(57115,0xe0510e036),(57125,0xe0510e036),
(57135,0xe0510e036),(57145,0xe0510e036),(57155,0xe0510e036),(57165,0xe0510e036),
(57175,0xe0510e036),(57185,0xe0510d036),(57195,0xd0510d036),(57205,0xd0510d036),
(57215,0xd0510d036),(57225,0xd0510d036),(57235,0xd0510d036),(57245,0xd0510d036),
(57255,0xd0510d036),(57265,0xe0500d036),(57275,0xe0500e035),(57285,0xe0500e035),
(57295,0xe0500e035),(57305,0xe0500e035),(57315,0xd0500e035),(57325,0xd0500e035),
(57335,0xd0500e035),(57345,0xd0500e035),(57355,0xd0500d035),(57365,0xd0500d035)] = true := by
  decide +kernel

private def c6_153 : run g6 6 4096 256 cl6 57375 [
(57375,0xd0500d035),(57385,0xd0500d035),(57395,0xd0500d035),(57405,0xe04f0d035),
(57415,0xe04f0d035),(57425,0xe04f0d035),(57435,0xd04f0d035),(57445,0xd04f0d035),
(57455,0xd04f0d035),(57465,0xd04f0d035),(57475,0xd04f0d035),(57485,0xd04f0e034),
(57495,0xd04f0e034),(57505,0xd04f0e034),(57515,0xd04f0e034),(57525,0xd04f0d034),
(57535,0xd04f0d034),(57545,0xe04e0d034),(57555,0xe04e0d034),(57565,0xd04e0d034),
(57575,0xd04e0d034),(57585,0xd04e0d034),(57595,0xd04e0d034),(57605,0xd04e0d034),
(57615,0xd04e0d034),(57625,0xd04e0d034),(57635,0xd04e0d034),(57645,0xd04e0d034),
(57655,0xd04e0d034),(57665,0xd04e0d034),(57675,0xd04e0d034),(57685,0xc04e0d034),
(57695,0xd04d0d034),(57705,0xd04d0d033),(57715,0xd04d0d033),(57725,0xd04d0d033),
(57735,0xd04d0d033),(57745,0xd04d0d033),(57755,0xd04d0d033),(57765,0xd04d0d033),
(57775,0xd04d0d033),(57785,0xd04d0d033),(57795,0xd04d0d033),(57805,0xd04d0d033),
(57815,0xc04d0d033),(57825,0xc04d0d033),(57835,0xc04d0d033),(57845,0xd04c0d033),
(57855,0xd04c0d033),(57865,0xd04c0d033),(57875,0xd04c0d033),(57885,0xd04c0c033),
(57895,0xd04c0c033),(57905,0xd04c0c033),(57915,0xd04c0c033),(57925,0xd04c0c033),
(57935,0xd04c0d032),(57945,0xc04c0d032),(57955,0xc04c0d032),(57965,0xc04c0d032),
(57975,0xc04c0d032),(57985,0xc04c0d032),(57995,0xd04b0d032),(58005,0xd04b0d032)] = true := by
  decide +kernel

private def c6_154 : run g6 6 4096 256 cl6 58015 [
(58015,0xd04b0d032),(58025,0xd04b0d032),(58035,0xd04b0d032),(58045,0xd04b0d032),
(58055,0xd04b0d032),(58065,0xd04b0c032),(58075,0xc04b0c032),(58085,0xc04b0c032),
(58095,0xc04b0c032),(58105,0xc04b0c032),(58115,0xc04b0c032),(58125,0xc04b0c032),
(58135,0xc04b0c032),(58145,0xc04b0c032),(58155,0xd04a0c032),(58165,0xd04a0d031),
(58175,0xd04a0d031),(58185,0xd04a0d031),(58195,0xd04a0d031),(58205,0xd04a0d031),
(58215,0xc04a0d031),(58225,0xc04a0d031),(58235,0xc04a0d031),(58245,0xc04a0d031),
(58255,0xc04a0c031),(58265,0xc04a0c031),(58275,0xc04a0c031),(58285,0xc04a0c031),
(58295,0xc04a0c031),(58305,0xd0490c031),(58315,0xd0490c031),(58325,0xd0490c031),
(58335,0xd0490c031),(58345,0xc0490c031),(58355,0xc0490c031),(58365,0xc0490c031),
(58375,0xc0490c031),(58385,0xc0490c031),(58395,0xc0490d030),(58405,0xc0490d030),
(58415,0xc0490d030),(58425,0xc0490d030),(58435,0xc0490d030),(58445,0xc0490c030),
(58455,0xc0490c030),(58465,0xd0480c030),(58475,0xd0480c030),(58485,0xc0480c030),
(58495,0xc0480c030),(58505,0xc0480c030),(58515,0xc0480c030),(58525,0xc0480c030),
(58535,0xc0480c030),(58545,0xc0480c030),(58555,0xc0480c030),(58565,0xc0480c030),
(58575,0xc0480c030),(58585,0xc0480c030),(58595,0xc0480c030),(58605,0xc0480c030),
(58615,0xc0480c030),(58625,0xb0480c030),(58635,0xc0470b030),(58645,0xc0470c02f)] = true := by
  decide +kernel

private def c6_155 : run g6 6 4096 256 cl6 58655 [
(58655,0xc0470c02f),(58665,0xc0470c02f),(58675,0xc0470c02f),(58685,0xc0470c02f),
(58695,0xc0470c02f),(58705,0xc0470c02f),(58715,0xc0470c02f),(58725,0xc0470c02f),
(58735,0xc0470c02f),(58745,0xc0470c02f),(58755,0xc0470c02f),(58765,0xb0470c02f),
(58775,0xb0470c02f),(58785,0xb0470c02f),(58795,0xc0460c02f),(58805,0xc0460c02f),
(58815,0xc0460c02f),(58825,0xc0460c02f),(58835,0xc0460b02f),(58845,0xc0460b02f),
(58855,0xc0460b02f),(58865,0xc0460b02f),(58875,0xc0460b02f),(58885,0xc0460c02e),
(58895,0xc0460c02e),(58905,0xb0460c02e),(58915,0xb0460c02e),(58925,0xb0460c02e),
(58935,0xb0460c02e),(58945,0xb0460c02e),(58955,0xb0460c02e),(58965,0xc0450c02e),
(58975,0xc0450c02e),(58985,0xc0450c02e),(58995,0xc0450c02e),(59005,0xc0450c02e),
(59015,0xc0450c02e),(59025,0xc0450c02e),(59035,0xc0450b02e),(59045,0xc0450b02e),
(59055,0xb0450b02e),(59065,0xb0450b02e),(59075,0xb0450b02e),(59085,0xb0450b02e),
(59095,0xb0450b02e),(59105,0xb0450b02e),(59115,0xb0450b02e),(59125,0xb0450b02e),
(59135,0xc0440b02e),(59145,0xc0440c02d),(59155,0xc0440c02d),(59165,0xc0440c02d),
(59175,0xc0440c02d),(59185,0xc0440c02d),(59195,0xc0440c02d),(59205,0xb0440c02d),
(59215,0xb0440c02d),(59225,0xb0440c02d),(59235,0xb0440c02d),(59245,0xb0440b02d),
(59255,0xb0440b02d),(59265,0xb0440b02d),(59275,0xb0440b02d),(59285,0xb0440b02d)] = true := by
  decide +kernel

private def c6_156 : run g6 6 4096 256 cl6 59295 [
(59295,0xb0440b02d),(59305,0xc0430b02d),(59315,0xc0430b02d),(59325,0xc0430b02d),
(59335,0xc0430b02d),(59345,0xc0430b02d),(59355,0xb0430b02d),(59365,0xb0430b02d),
(59375,0xb0430b02d),(59385,0xb0430b02d),(59395,0xb0430b02d),(59405,0xb0430c02c),
(59415,0xb0430c02c),(59425,0xb0430c02c),(59435,0xb0430c02c),(59445,0xb0430c02c),
(59455,0xb0430b02c),(59465,0xb0430b02c),(59475,0xb0430b02c),(59485,0xc0420b02c),
(59495,0xc0420b02c),(59505,0xb0420b02c),(59515,0xb0420b02c),(59525,0xb0420b02c),
(59535,0xb0420b02c),(59545,0xb0420b02c),(59555,0xb0420b02c),(59565,0xb0420b02c),
(59575,0xb0420b02c),(59585,0xb0420b02c),(59595,0xb0420b02c),(59605,0xb0420b02c),
(59615,0xb0420b02c),(59625,0xb0420b02c),(59635,0xb0420b02c),(59645,0xb0420b02c),
(59655,0xa0420b02c),(59665,0xb0410a02c),(59675,0xb0410b02b),(59685,0xb0410b02b),
(59695,0xb0410b02b),(59705,0xb0410b02b),(59715,0xb0410b02b),(59725,0xb0410b02b),
(59735,0xb0410b02b),(59745,0xb0410b02b),(59755,0xb0410b02b),(59765,0xb0410b02b),
(59775,0xb0410b02b),(59785,0xb0410b02b),(59795,0xb0410b02b),(59805,0xb0410b02b),
(59815,0xa0410b02b),(59825,0xa0410b02b),(59835,0xa0410b02b),(59845,0xb0400b02b),
(59855,0xb0400b02b),(59865,0xb0400b02b),(59875,0xb0400b02b),(59885,0xb0400a02b),
(59895,0xb0400a02b),(59905,0xb0400a02b),(59915,0xb0400a02b),(59925,0xb0400a02b)] = true := by
  decide +kernel

private def c6_157 : run g6 6 4096 256 cl6 59935 [
(59935,0xb0400a02b),(59945,0xb0400b02a),(59955,0xb0400b02a),(59965,0xb0400b02a),
(59975,0xa0400b02a),(59985,0xa0400b02a),(59995,0xa0400b02a),(60005,0xa0400b02a),
(60015,0xa0400b02a),(60025,0xa0400b02a),(60035,0xb03f0b02a),(60045,0xb03f0b02a),
(60055,0xb03f0b02a),(60065,0xb03f0b02a),(60075,0xb03f0b02a),(60085,0xb03f0b02a),
(60095,0xb03f0b02a),(60105,0xb03f0b02a),(60115,0xb03f0a02a),(60125,0xb03f0a02a),
(60135,0xa03f0a02a),(60145,0xa03f0a02a),(60155,0xa03f0a02a),(60165,0xa03f0a02a),
(60175,0xa03f0a02a),(60185,0xa03f0a02a),(60195,0xa03f0a02a),(60205,0xa03f0a02a),
(60215,0xa03f0a02a),(60225,0xb03e0a02a),(60235,0xb03e0b029),(60245,0xb03e0b029),
(60255,0xb03e0b029),(60265,0xb03e0b029),(60275,0xb03e0b029),(60285,0xb03e0b029),
(60295,0xa03e0b029),(60305,0xa03e0b029),(60315,0xa03e0b029),(60325,0xa03e0b029),
(60335,0xa03e0b029),(60345,0xa03e0a029),(60355,0xa03e0a029),(60365,0xa03e0a029),
(60375,0xa03e0a029),(60385,0xa03e0a029),(60395,0xa03e0a029),(60405,0xa03e0a029),
(60415,0xb03d0a029),(60425,0xb03d0a029),(60435,0xb03d0a029),(60445,0xb03d0a029),
(60455,0xb03d0a029),(60465,0xa03d0a029),(60475,0xa03d0a029),(60485,0xa03d0a029),
(60495,0xa03d0a029),(60505,0xa03d0a029),(60515,0xa03d0a029),(60525,0xa03d0b028),
(60535,0xa03d0b028),(60545,0xa03d0b028),(60555,0xa03d0b028),(60565,0xa03d0b028)] = true := by
  decide +kernel

private def c6_158 : run g6 6 4096 256 cl6 60575 [
(60575,0xa03d0a028),(60585,0xa03d0a028),(60595,0xa03d0a028),(60605,0xa03d0a028),
(60615,0xb03c0a028),(60625,0xb03c0a028),(60635,0xa03c0a028),(60645,0xa03c0a028),
(60655,0xa03c0a028),(60665,0xa03c0a028),(60675,0xa03c0a028),(60685,0xa03c0a028),
(60695,0xa03c0a028),(60705,0xa03c0a028),(60715,0xa03c0a028),(60725,0xa03c0a028),
(60735,0xa03c0a028),(60745,0xa03c0a028),(60755,0xa03c0a028),(60765,0xa03c0a028),
(60775,0xa03c0a028),(60785,0xa03c0a028),(60795,0xa03c0a028),(60805,0x903c0a028),
(60815,0xa03b09028),(60825,0xa03b0a027),(60835,0xa03b0a027),(60845,0xa03b0a027),
(60855,0xa03b0a027),(60865,0xa03b0a027),(60875,0xa03b0a027),(60885,0xa03b0a027),
(60895,0xa03b0a027),(60905,0xa03b0a027),(60915,0xa03b0a027),(60925,0xa03b0a027),
(60935,0xa03b0a027),(60945,0xa03b0a027),(60955,0xa03b0a027),(60965,0xa03b0a027),
(60975,0xa03b0a027),(60985,0x903b0a027),(60995,0x903b0a027),(61005,0x903b0a027),
(61015,0xa03a0a027),(61025,0xa03a0a027),(61035,0xa03a0a027),(61045,0xa03a0a027),
(61055,0xa03a0a027),(61065,0xa03a09027),(61075,0xa03a09027),(61085,0xa03a09027),
(61095,0xa03a09027),(61105,0xa03a09027),(61115,0xa03a09027),(61125,0xa03a09027),
(61135,0xa03a0a026),(61145,0xa03a0a026),(61155,0xa03a0a026),(61165,0x903a0a026),
(61175,0x903a0a026),(61185,0x903a0a026),(61195,0x903a0a026),(61205,0x903a0a026)] = true := by
  decide +kernel

private def c6_159 : run g6 6 4096 256 cl6 61215 [
(61215,0x903a0a026),(61225,0xa0390a026),(61235,0xa0390a026),(61245,0xa0390a026),
(61255,0xa0390a026),(61265,0xa0390a026),(61275,0xa0390a026),(61285,0xa0390a026),
(61295,0xa0390a026),(61305,0xa0390a026),(61315,0xa03909026),(61325,0xa03909026),
(61335,0xa03909026),(61345,0x903909026),(61355,0x903909026),(61365,0x903909026),
(61375,0x903909026),(61385,0x903909026),(61395,0x903909026),(61405,0x903909026),
(61415,0x903909026),(61425,0x903909026),(61435,0x903909026),(61445,0xa03809026),
(61455,0xa0380a025),(61465,0xa0380a025),(61475,0xa0380a025),(61485,0xa0380a025),
(61495,0xa0380a025),(61505,0xa0380a025),(61515,0xa0380a025),(61525,0xa0380a025),
(61535,0x90380a025),(61545,0x90380a025),(61555,0x90380a025),(61565,0x90380a025),
(61575,0x903809025),(61585,0x903809025),(61595,0x903809025),(61605,0x903809025),
(61615,0x903809025),(61625,0x903809025),(61635,0x903809025),(61645,0x903809025),
(61655,0x903809025),(61665,0xa03709025),(61675,0xa03709025),(61685,0xa03709025),
(61695,0xa03709025),(61705,0xa03709025),(61715,0xa03709025),(61725,0x903709025),
(61735,0x903709025),(61745,0x903709025),(61755,0x903709025),(61765,0x903709025),
(61775,0x903709025),(61785,0x90370a024),(61795,0x90370a024),(61805,0x90370a024),
(61815,0x90370a024),(61825,0x90370a024),(61835,0x90370a024),(61845,0x903709024)] = true := by
  decide +kernel

private def c6_160 : run g6 6 4096 256 cl6 61855 [
(61855,0x903709024),(61865,0x903709024),(61875,0x903709024),(61885,0xa03609024),
(61895,0xa03609024),(61905,0xa03609024),(61915,0x903609024),(61925,0x903609024),
(61935,0x903609024),(61945,0x903609024),(61955,0x903609024),(61965,0x903609024),
(61975,0x903609024),(61985,0x903609024),(61995,0x903609024),(62005,0x903609024),
(62015,0x903609024),(62025,0x903609024),(62035,0x903609024),(62045,0x903609024),
(62055,0x903609024),(62065,0x903609024),(62075,0x903609024),(62085,0x903609024),
(62095,0x903609024),(62105,0x803609024),(62115,0x903508024),(62125,0x903509023),
(62135,0x903509023),(62145,0x903509023),(62155,0x903509023),(62165,0x903509023),
(62175,0x903509023),(62185,0x903509023),(62195,0x903509023),(62205,0x903509023),
(62215,0x903509023),(62225,0x903509023),(62235,0x903509023),(62245,0x903509023),
(62255,0x903509023),(62265,0x903509023),(62275,0x903509023),(62285,0x903509023),
(62295,0x903509023),(62305,0x803509023),(62315,0x803509023),(62325,0x803509023),
(62335,0x803509023),(62345,0x903409023),(62355,0x903409023),(62365,0x903409023),
(62375,0x903409023),(62385,0x903409023),(62395,0x903408023),(62405,0x903408023),
(62415,0x903408023),(62425,0x903408023),(62435,0x903408023),(62445,0x903408023),
(62455,0x903408023),(62465,0x903408023),(62475,0x903409022),(62485,0x903409022)] = true := by
  decide +kernel

private def c6_161 : run g6 6 4096 256 cl6 62495 [
(62495,0x903409022),(62505,0x903409022),(62515,0x803409022),(62525,0x803409022),
(62535,0x803409022),(62545,0x803409022),(62555,0x803409022),(62565,0x803409022),
(62575,0x803409022),(62585,0x903309022),(62595,0x903309022),(62605,0x903309022),
(62615,0x903309022),(62625,0x903309022),(62635,0x903309022),(62645,0x903309022),
(62655,0x903309022),(62665,0x903309022),(62675,0x903309022),(62685,0x903308022),
(62695,0x903308022),(62705,0x903308022),(62715,0x803308022),(62725,0x803308022),
(62735,0x803308022),(62745,0x803308022),(62755,0x803308022),(62765,0x803308022),
(62775,0x803308022),(62785,0x803308022),(62795,0x803308022),(62805,0x803308022),
(62815,0x803308022),(62825,0x903208022),(62835,0x903209021),(62845,0x903209021),
(62855,0x903209021),(62865,0x903209021),(62875,0x903209021),(62885,0x903209021),
(62895,0x903209021),(62905,0x903209021),(62915,0x903209021),(62925,0x903209021),
(62935,0x803209021),(62945,0x803209021),(62955,0x803209021),(62965,0x803209021),
(62975,0x803209021),(62985,0x803208021),(62995,0x803208021),(63005,0x803208021),
(63015,0x803208021),(63025,0x803208021),(63035,0x803208021),(63045,0x803208021),
(63055,0x803208021),(63065,0x803208021),(63075,0x903108021),(63085,0x903108021),
(63095,0x903108021),(63105,0x903108021),(63115,0x903108021),(63125,0x903108021)] = true := by
  decide +kernel

private def c6_162 : run g6 6 4096 256 cl6 63135 [
(63135,0x903108021),(63145,0x803108021),(63155,0x803108021),(63165,0x803108021),
(63175,0x803108021),(63185,0x803108021),(63195,0x803108021),(63205,0x803108021),
(63215,0x803109020),(63225,0x803109020),(63235,0x803109020),(63245,0x803109020),
(63255,0x803109020),(63265,0x803109020),(63275,0x803109020),(63285,0x803108020),
(63295,0x803108020),(63305,0x803108020),(63315,0x803108020),(63325,0x803108020),
(63335,0x903008020),(63345,0x903008020),(63355,0x903008020),(63365,0x803008020),
(63375,0x803008020),(63385,0x803008020),(63395,0x803008020),(63405,0x803008020),
(63415,0x803008020),(63425,0x803008020),(63435,0x803008020),(63445,0x803008020),
(63455,0x803008020),(63465,0x803008020),(63475,0x803008020),(63485,0x803008020),
(63495,0x803008020),(63505,0x803008020),(63515,0x803008020),(63525,0x803008020),
(63535,0x803008020),(63545,0x803008020),(63555,0x803008020),(63565,0x803008020),
(63575,0x803008020),(63585,0x803008020),(63595,0x802f07020),(63605,0x802f0801f),
(63615,0x802f0801f),(63625,0x802f0801f),(63635,0x802f0801f),(63645,0x802f0801f),
(63655,0x802f0801f),(63665,0x802f0801f),(63675,0x802f0801f),(63685,0x802f0801f),
(63695,0x802f0801f),(63705,0x802f0801f),(63715,0x802f0801f),(63725,0x802f0801f),
(63735,0x802f0801f),(63745,0x802f0801f),(63755,0x802f0801f),(63765,0x802f0801f)] = true := by
  decide +kernel

private def c6_163 : run g6 6 4096 256 cl6 63775 [
(63775,0x802f0801f),(63785,0x802f0801f),(63795,0x802f0801f),(63805,0x802f0801f),
(63815,0x802f0801f),(63825,0x702f0801f),(63835,0x702f0801f),(63845,0x702f0801f),
(63855,0x702f0801f),(63865,0x802e0801f),(63875,0x802e0801f),(63885,0x802e0801f),
(63895,0x802e0801f),(63905,0x802e0801f),(63915,0x802e0801f),(63925,0x802e0701f),
(63935,0x802e0701f),(63945,0x802e0701f),(63955,0x802e0701f),(63965,0x802e0701f),
(63975,0x802e0701f),(63985,0x802e0701f),(63995,0x802e0701f),(64005,0x802e0801e),
(64015,0x802e0801e),(64025,0x802e0801e),(64035,0x802e0801e),(64045,0x802e0801e),
(64055,0x702e0801e),(64065,0x702e0801e),(64075,0x702e0801e),(64085,0x702e0801e),
(64095,0x702e0801e),(64105,0x702e0801e),(64115,0x702e0801e),(64125,0x702e0801e),
(64135,0x702e0801e),(64145,0x802d0801e),(64155,0x802d0801e),(64165,0x802d0801e),
(64175,0x802d0801e),(64185,0x802d0801e),(64195,0x802d0801e),(64205,0x802d0801e),
(64215,0x802d0801e),(64225,0x802d0801e),(64235,0x802d0801e),(64245,0x802d0801e),
(64255,0x802d0701e),(64265,0x802d0701e),(64275,0x802d0701e),(64285,0x802d0701e),
(64295,0x702d0701e),(64305,0x702d0701e),(64315,0x702d0701e),(64325,0x702d0701e),
(64335,0x702d0701e),(64345,0x702d0701e),(64355,0x702d0701e),(64365,0x702d0701e),
(64375,0x702d0701e),(64385,0x702d0701e),(64395,0x702d0701e),(64405,0x702d0701e)] = true := by
  decide +kernel

private def c6_164 : run g6 6 4096 256 cl6 64415 [
(64415,0x702d0701e),(64425,0x802c0701e),(64435,0x802c0801d),(64445,0x802c0801d),
(64455,0x802c0801d),(64465,0x802c0801d),(64475,0x802c0801d),(64485,0x802c0801d),
(64495,0x802c0801d),(64505,0x802c0801d),(64515,0x802c0801d),(64525,0x802c0801d),
(64535,0x802c0801d),(64545,0x702c0801d),(64555,0x702c0801d),(64565,0x702c0801d),
(64575,0x702c0801d),(64585,0x702c0801d),(64595,0x702c0801d),(64605,0x702c0701d),
(64615,0x702c0701d),(64625,0x702c0701d),(64635,0x702c0701d),(64645,0x702c0701d),
(64655,0x702c0701d),(64665,0x702c0701d),(64675,0x702c0701d),(64685,0x702c0701d),
(64695,0x702c0701d),(64705,0x702c0701d),(64715,0x802b0701d),(64725,0x802b0701d),
(64735,0x802b0701d),(64745,0x802b0701d),(64755,0x802b0701d),(64765,0x802b0701d),
(64775,0x802b0701d),(64785,0x802b0701d),(64795,0x702b0701d),(64805,0x702b0701d),
(64815,0x702b0701d),(64825,0x702b0701d),(64835,0x702b0701d),(64845,0x702b0701d),
(64855,0x702b0701d),(64865,0x702b0801c),(64875,0x702b0801c),(64885,0x702b0801c),
(64895,0x702b0801c),(64905,0x702b0801c),(64915,0x702b0801c),(64925,0x702b0801c),
(64935,0x702b0801c),(64945,0x702b0801c),(64955,0x702b0701c),(64965,0x702b0701c),
(64975,0x702b0701c),(64985,0x702b0701c),(64995,0x702b0701c),(65005,0x702b0701c),
(65015,0x802a0701c),(65025,0x802a0701c),(65035,0x802a0701c),(65045,0x802a0701c)] = true := by
  decide +kernel

private def c6_165 : run g6 6 4096 256 cl6 65055 [
(65055,0x702a0701c),(65065,0x702a0701c),(65075,0x702a0701c),(65085,0x702a0701c),
(65095,0x702a0701c),(65105,0x702a0701c),(65115,0x702a0701c),(65125,0x702a0701c),
(65135,0x702a0701c),(65145,0x702a0701c),(65155,0x702a0701c),(65165,0x702a0701c),
(65175,0x702a0701c),(65185,0x702a0701c),(65195,0x702a0701c),(65205,0x702a0701c),
(65215,0x702a0701c),(65225,0x702a0701c),(65235,0x702a0701c),(65245,0x702a0701c),
(65255,0x702a0701c),(65265,0x702a0701c),(65275,0x702a0701c),(65285,0x702a0701c),
(65295,0x702a0701c),(65305,0x702a0701c),(65315,0x602a0701c),(65325,0x70290701b),
(65335,0x70290701b),(65345,0x70290701b),(65355,0x70290701b),(65365,0x70290701b),
(65375,0x70290701b),(65385,0x70290701b),(65395,0x70290701b),(65405,0x70290701b),
(65415,0x70290701b),(65425,0x70290701b),(65435,0x70290701b),(65445,0x70290701b),
(65455,0x70290701b),(65465,0x70290701b),(65475,0x70290701b),(65485,0x70290701b),
(65495,0x70290701b),(65505,0x70290701b),(65515,0x70290701b),(65525,0x70290701b),
(65535,0x70290701b),(65545,0x70290701b),(65555,0x70290701b),(65565,0x70290701b),
(65575,0x70290701b),(65585,0x60290701b),(65595,0x60290701b),(65605,0x60290701b),
(65615,0x60290701b),(65625,0x60290701b),(65635,0x70280701b),(65645,0x70280701b),
(65655,0x70280701b),(65665,0x70280701b),(65675,0x70280701b),(65685,0x70280701b)] = true := by
  decide +kernel

private def c6_166 : run g6 6 4096 256 cl6 65695 [
(65695,0x70280701b),(65705,0x70280601b),(65715,0x70280601b),(65725,0x70280601b),
(65735,0x70280601b),(65745,0x70280601b),(65755,0x70280601b),(65765,0x70280601b),
(65775,0x70280601b),(65785,0x70280601b),(65795,0x70280601b),(65805,0x70280701a),
(65815,0x70280701a),(65825,0x70280701a),(65835,0x70280701a),(65845,0x70280701a),
(65855,0x70280701a),(65865,0x60280701a),(65875,0x60280701a),(65885,0x60280701a),
(65895,0x60280701a),(65905,0x60280701a),(65915,0x60280701a),(65925,0x60280701a),
(65935,0x60280701a),(65945,0x60280701a),(65955,0x60280701a),(65965,0x70270701a),
(65975,0x70270701a),(65985,0x70270701a),(65995,0x70270701a),(66005,0x70270701a),
(66015,0x70270701a),(66025,0x70270701a),(66035,0x70270701a),(66045,0x70270701a),
(66055,0x70270701a),(66065,0x70270701a),(66075,0x70270701a),(66085,0x70270701a),
(66095,0x70270601a),(66105,0x70270601a),(66115,0x70270601a),(66125,0x70270601a),
(66135,0x70270601a),(66145,0x60270601a),(66155,0x60270601a),(66165,0x60270601a),
(66175,0x60270601a),(66185,0x60270601a),(66195,0x60270601a),(66205,0x60270601a),
(66215,0x60270601a),(66225,0x60270601a),(66235,0x60270601a),(66245,0x60270601a),
(66255,0x60270601a),(66265,0x60270601a),(66275,0x60270601a),(66285,0x60270601a),
(66295,0x70260601a),(66305,0x702607019),(66315,0x702607019),(66325,0x702607019)] = true := by
  decide +kernel

private def c6_167 : run g6 6 4096 256 cl6 66335 [
(66335,0x702607019),(66345,0x702607019),(66355,0x702607019),(66365,0x702607019),
(66375,0x702607019),(66385,0x702607019),(66395,0x702607019),(66405,0x702607019),
(66415,0x702607019),(66425,0x702607019),(66435,0x702607019),(66445,0x602607019),
(66455,0x602607019),(66465,0x602607019),(66475,0x602607019),(66485,0x602607019),
(66495,0x602607019),(66505,0x602606019),(66515,0x602606019),(66525,0x602606019),
(66535,0x602606019),(66545,0x602606019),(66555,0x602606019),(66565,0x602606019),
(66575,0x602606019),(66585,0x602606019),(66595,0x602606019),(66605,0x602606019),
(66615,0x602606019),(66625,0x602606019),(66635,0x602606019),(66645,0x702506019),
(66655,0x702506019),(66665,0x702506019),(66675,0x702506019),(66685,0x702506019),
(66695,0x702506019),(66705,0x702506019),(66715,0x702506019),(66725,0x702506019),
(66735,0x702506019),(66745,0x602506019),(66755,0x602506019),(66765,0x602506019),
(66775,0x602506019),(66785,0x602506019),(66795,0x602506019),(66805,0x602506019),
(66815,0x602506019),(66825,0x602507018),(66835,0x602507018),(66845,0x602507018),
(66855,0x602507018),(66865,0x602507018),(66875,0x602507018),(66885,0x602507018),
(66895,0x602507018),(66905,0x602507018),(66915,0x602507018),(66925,0x602507018),
(66935,0x602506018),(66945,0x602506018),(66955,0x602506018),(66965,0x602506018)] = true := by
  decide +kernel

private def c6_168 : run g6 6 4096 256 cl6 66975 [
(66975,0x602506018),(66985,0x602506018),(66995,0x602506018),(67005,0x702406018),
(67015,0x702406018),(67025,0x702406018),(67035,0x702406018),(67045,0x602406018),
(67055,0x602406018),(67065,0x602406018),(67075,0x602406018),(67085,0x602406018),
(67095,0x602406018),(67105,0x602406018),(67115,0x602406018),(67125,0x602406018),
(67135,0x602406018),(67145,0x602406018),(67155,0x602406018),(67165,0x602406018),
(67175,0x602406018),(67185,0x602406018),(67195,0x602406018),(67205,0x602406018),
(67215,0x602406018),(67225,0x602406018),(67235,0x602406018),(67245,0x602406018),
(67255,0x602406018),(67265,0x602406018),(67275,0x602406018),(67285,0x602406018),
(67295,0x602406018),(67305,0x602406018),(67315,0x602406018),(67325,0x602406018),
(67335,0x602406018),(67345,0x602406018),(67355,0x602406018),(67365,0x602306018),
(67375,0x602306017),(67385,0x602306017),(67395,0x602306017),(67405,0x602306017),
(67415,0x602306017),(67425,0x602306017),(67435,0x602306017),(67445,0x602306017),
(67455,0x602306017),(67465,0x602306017),(67475,0x602306017),(67485,0x602306017),
(67495,0x602306017),(67505,0x602306017),(67515,0x602306017),(67525,0x602306017),
(67535,0x602306017),(67545,0x602306017),(67555,0x602306017),(67565,0x602306017),
(67575,0x602306017),(67585,0x602306017),(67595,0x602306017),(67605,0x602306017)] = true := by
  decide +kernel

private def c6_169 : run g6 6 4096 256 cl6 67615 [
(67615,0x602306017),(67625,0x602306017),(67635,0x602306017),(67645,0x602306017),
(67655,0x602306017),(67665,0x602306017),(67675,0x602306017),(67685,0x602306017),
(67695,0x502306017),(67705,0x502306017),(67715,0x502306017),(67725,0x502306017),
(67735,0x502306017),(67745,0x502306017),(67755,0x602206017),(67765,0x602206017),
(67775,0x602206017),(67785,0x602206017),(67795,0x602206017),(67805,0x602206017),
(67815,0x602206017),(67825,0x602206017),(67835,0x602205017),(67845,0x602205017),
(67855,0x602205017),(67865,0x602205017),(67875,0x602205017),(67885,0x602205017),
(67895,0x602205017),(67905,0x602205017),(67915,0x602205017),(67925,0x602205017),
(67935,0x602205017),(67945,0x602205017),(67955,0x602206016),(67965,0x602206016),
(67975,0x602206016),(67985,0x602206016),(67995,0x602206016),(68005,0x602206016),
(68015,0x602206016),(68025,0x502206016),(68035,0x502206016),(68045,0x502206016),
(68055,0x502206016),(68065,0x502206016),(68075,0x502206016),(68085,0x502206016),
(68095,0x502206016),(68105,0x502206016),(68115,0x502206016),(68125,0x502206016),
(68135,0x502206016),(68145,0x602106016),(68155,0x602106016),(68165,0x602106016),
(68175,0x602106016),(68185,0x602106016),(68195,0x602106016),(68205,0x602106016),
(68215,0x602106016),(68225,0x602106016),(68235,0x602106016),(68245,0x602106016)] = true := by
  decide +kernel

private def c6_170 : run g6 6 4096 256 cl6 68255 [
(68255,0x602106016),(68265,0x602106016),(68275,0x602106016),(68285,0x602106016),
(68295,0x602106016),(68305,0x602105016),(68315,0x602105016),(68325,0x602105016),
(68335,0x602105016),(68345,0x602105016),(68355,0x602105016),(68365,0x602105016),
(68375,0x502105016),(68385,0x502105016),(68395,0x502105016),(68405,0x502105016),
(68415,0x502105016),(68425,0x502105016),(68435,0x502105016),(68445,0x502105016),
(68455,0x502105016),(68465,0x502105016),(68475,0x502105016),(68485,0x502105016),
(68495,0x502105016),(68505,0x502105016),(68515,0x502105016),(68525,0x502105016),
(68535,0x502105016),(68545,0x502105016),(68555,0x602006015),(68565,0x602006015),
(68575,0x602006015),(68585,0x602006015),(68595,0x602006015),(68605,0x602006015),
(68615,0x602006015),(68625,0x602006015),(68635,0x602006015),(68645,0x602006015),
(68655,0x602006015),(68665,0x602006015),(68675,0x602006015),(68685,0x602006015),
(68695,0x602006015),(68705,0x602006015),(68715,0x602006015),(68725,0x602006015),
(68735,0x502006015),(68745,0x502006015),(68755,0x502006015),(68765,0x502006015),
(68775,0x502006015),(68785,0x502006015),(68795,0x502006015),(68805,0x502005015),
(68815,0x502005015),(68825,0x502005015),(68835,0x502005015),(68845,0x502005015),
(68855,0x502005015),(68865,0x502005015),(68875,0x502005015),(68885,0x502005015)] = true := by
  decide +kernel

private def c6_171 : run g6 6 4096 256 cl6 68895 [
(68895,0x502005015),(68905,0x502005015),(68915,0x502005015),(68925,0x502005015),
(68935,0x502005015),(68945,0x502005015),(68955,0x502005015),(68965,0x502005015),
(68975,0x601f05015),(68985,0x601f05015),(68995,0x601f05015),(69005,0x601f05015),
(69015,0x601f05015),(69025,0x601f05015),(69035,0x601f05015),(69045,0x601f05015),
(69055,0x601f05015),(69065,0x601f05015),(69075,0x601f05015),(69085,0x601f05015),
(69095,0x501f05015),(69105,0x501f05015),(69115,0x501f05015),(69125,0x501f05015),
(69135,0x501f05015),(69145,0x501f05015),(69155,0x501f05015),(69165,0x501f05015),
(69175,0x501f05015),(69185,0x501f05015),(69195,0x501f06014),(69205,0x501f06014),
(69215,0x501f06014),(69225,0x501f06014),(69235,0x501f06014),(69245,0x501f06014),
(69255,0x501f06014),(69265,0x501f06014),(69275,0x501f06014),(69285,0x501f06014),
(69295,0x501f06014),(69305,0x501f06014),(69315,0x501f06014),(69325,0x501f05014),
(69335,0x501f05014),(69345,0x501f05014),(69355,0x501f05014),(69365,0x501f05014),
(69375,0x501f05014),(69385,0x501f05014),(69395,0x501f05014),(69405,0x501f05014),
(69415,0x601e05014),(69425,0x601e05014),(69435,0x601e05014),(69445,0x601e05014),
(69455,0x601e05014),(69465,0x601e05014),(69475,0x501e05014),(69485,0x501e05014),
(69495,0x501e05014),(69505,0x501e05014),(69515,0x501e05014),(69525,0x501e05014)] = true := by
  decide +kernel

private def c6_172 : run g6 6 4096 256 cl6 69535 [
(69535,0x501e05014),(69545,0x501e05014),(69555,0x501e05014),(69565,0x501e05014),
(69575,0x501e05014),(69585,0x501e05014),(69595,0x501e05014),(69605,0x501e05014),
(69615,0x501e05014),(69625,0x501e05014),(69635,0x501e05014),(69645,0x501e05014),
(69655,0x501e05014),(69665,0x501e05014),(69675,0x501e05014),(69685,0x501e05014),
(69695,0x501e05014),(69705,0x501e05014),(69715,0x501e05014),(69725,0x501e05014),
(69735,0x501e05014),(69745,0x501e05014),(69755,0x501e05014),(69765,0x501e05014),
(69775,0x501e05014),(69785,0x501e05014),(69795,0x501e05014),(69805,0x501e05014),
(69815,0x501e05014),(69825,0x501e05014),(69835,0x501e05014),(69845,0x501e05014),
(69855,0x501e05014),(69865,0x501e05014),(69875,0x501d05013),(69885,0x501d05013),
(69895,0x501d05013),(69905,0x501d05013),(69915,0x501d05013),(69925,0x501d05013),
(69935,0x501d05013),(69945,0x501d05013),(69955,0x501d05013),(69965,0x501d05013),
(69975,0x501d05013),(69985,0x501d05013),(69995,0x501d05013),(70005,0x501d05013),
(70015,0x501d05013),(70025,0x501d05013),(70035,0x501d05013),(70045,0x501d05013),
(70055,0x501d05013),(70065,0x501d05013),(70075,0x501d05013),(70085,0x501d05013),
(70095,0x501d05013),(70105,0x501d05013),(70115,0x501d05013),(70125,0x501d05013),
(70135,0x501d05013),(70145,0x501d05013),(70155,0x501d05013),(70165,0x501d05013)] = true := by
  decide +kernel

private def c6_173 : run g6 6 4096 256 cl6 70175 [
(70175,0x501d05013),(70185,0x501d05013),(70195,0x501d05013),(70205,0x501d05013),
(70215,0x501d05013),(70225,0x501d05013),(70235,0x501d05013),(70245,0x501d05013),
(70255,0x501d05013),(70265,0x501d05013),(70275,0x401d05013),(70285,0x401d05013),
(70295,0x401d05013),(70305,0x401d05013),(70315,0x401d05013),(70325,0x401d05013),
(70335,0x401d05013),(70345,0x501c05013),(70355,0x501c05013),(70365,0x501c05013),
(70375,0x501c05013),(70385,0x501c05013),(70395,0x501c05013),(70405,0x501c05013),
(70415,0x501c05013),(70425,0x501c05013),(70435,0x501c05013),(70445,0x501c04013),
(70455,0x501c04013),(70465,0x501c04013),(70475,0x501c04013),(70485,0x501c04013),
(70495,0x501c04013),(70505,0x501c04013),(70515,0x501c04013),(70525,0x501c04013),
(70535,0x501c04013),(70545,0x501c04013),(70555,0x501c04013),(70565,0x501c04013),
(70575,0x501c04013),(70585,0x501c04013),(70595,0x501c05012),(70605,0x501c05012),
(70615,0x501c05012),(70625,0x501c05012),(70635,0x501c05012),(70645,0x501c05012),
(70655,0x501c05012),(70665,0x501c05012),(70675,0x501c05012),(70685,0x501c05012),
(70695,0x401c05012),(70705,0x401c05012),(70715,0x401c05012),(70725,0x401c05012),
(70735,0x401c05012),(70745,0x401c05012),(70755,0x401c05012),(70765,0x401c05012),
(70775,0x401c05012),(70785,0x401c05012),(70795,0x401c05012),(70805,0x401c05012)] = true := by
  decide +kernel

private def c6_174 : run g6 6 4096 256 cl6 70815 [
(70815,0x401c05012),(70825,0x401c05012),(70835,0x401c05012),(70845,0x501b05012),
(70855,0x501b05012),(70865,0x501b05012),(70875,0x501b05012),(70885,0x501b05012),
(70895,0x501b05012),(70905,0x501b05012),(70915,0x501b05012),(70925,0x501b05012),
(70935,0x501b05012),(70945,0x501b05012),(70955,0x501b05012),(70965,0x501b05012),
(70975,0x501b05012),(70985,0x501b05012),(70995,0x501b05012),(71005,0x501b05012),
(71015,0x501b05012),(71025,0x501b05012),(71035,0x501b05012),(71045,0x501b05012),
(71055,0x501b04012),(71065,0x501b04012),(71075,0x501b04012),(71085,0x501b04012),
(71095,0x501b04012),(71105,0x501b04012),(71115,0x501b04012),(71125,0x501b04012),
(71135,0x401b04012),(71145,0x401b04012),(71155,0x401b04012),(71165,0x401b04012),
(71175,0x401b04012),(71185,0x401b04012),(71195,0x401b04012),(71205,0x401b04012),
(71215,0x401b04012),(71225,0x401b04012),(71235,0x401b04012),(71245,0x401b04012),
(71255,0x401b04012),(71265,0x401b04012),(71275,0x401b04012),(71285,0x401b04012),
(71295,0x401b04012),(71305,0x401b04012),(71315,0x401b04012),(71325,0x401b04012),
(71335,0x401b04012),(71345,0x401b04012),(71355,0x401b04012),(71365,0x501a05011),
(71375,0x501a05011),(71385,0x501a05011),(71395,0x501a05011),(71405,0x501a05011),
(71415,0x501a05011),(71425,0x501a05011),(71435,0x501a05011),(71445,0x501a05011)] = true := by
  decide +kernel

private def c6_175 : run g6 6 4096 256 cl6 71455 [
(71455,0x501a05011),(71465,0x501a05011),(71475,0x501a05011),(71485,0x501a05011),
(71495,0x501a05011),(71505,0x501a05011),(71515,0x501a05011),(71525,0x501a05011),
(71535,0x501a05011),(71545,0x501a05011),(71555,0x501a05011),(71565,0x501a05011),
(71575,0x501a05011),(71585,0x501a05011),(71595,0x401a05011),(71605,0x401a05011),
(71615,0x401a05011),(71625,0x401a05011),(71635,0x401a05011),(71645,0x401a05011),
(71655,0x401a05011),(71665,0x401a05011),(71675,0x401a05011),(71685,0x401a04011),
(71695,0x401a04011),(71705,0x401a04011),(71715,0x401a04011),(71725,0x401a04011),
(71735,0x401a04011),(71745,0x401a04011),(71755,0x401a04011),(71765,0x401a04011),
(71775,0x401a04011),(71785,0x401a04011),(71795,0x401a04011),(71805,0x401a04011),
(71815,0x401a04011),(71825,0x401a04011),(71835,0x401a04011),(71845,0x401a04011),
(71855,0x401a04011),(71865,0x401a04011),(71875,0x401a04011),(71885,0x401a04011),
(71895,0x401a04011),(71905,0x501904011),(71915,0x501904011),(71925,0x501904011),
(71935,0x501904011),(71945,0x501904011),(71955,0x501904011),(71965,0x501904011),
(71975,0x501904011),(71985,0x501904011),(71995,0x501904011),(72005,0x501904011),
(72015,0x501904011),(72025,0x501904011),(72035,0x501904011),(72045,0x501904011),
(72055,0x501904011),(72065,0x401904011),(72075,0x401904011),(72085,0x401904011)] = true := by
  decide +kernel

private def c6_176 : run g6 6 4096 256 cl6 72095 [
(72095,0x401904011),(72105,0x401904011),(72115,0x401904011),(72125,0x401904011),
(72135,0x401904011),(72145,0x401904011),(72155,0x401904011),(72165,0x401904011),
(72175,0x401904011),(72185,0x401905010),(72195,0x401905010),(72205,0x401905010),
(72215,0x401905010),(72225,0x401905010),(72235,0x401905010),(72245,0x401905010),
(72255,0x401905010),(72265,0x401905010),(72275,0x401905010),(72285,0x401905010),
(72295,0x401905010),(72305,0x401905010),(72315,0x401905010),(72325,0x401905010),
(72335,0x401905010),(72345,0x401905010),(72355,0x401904010),(72365,0x401904010),
(72375,0x401904010),(72385,0x401904010),(72395,0x401904010),(72405,0x401904010),
(72415,0x401904010),(72425,0x401904010),(72435,0x401904010),(72445,0x401904010),
(72455,0x401904010),(72465,0x401904010),(72475,0x501804010),(72485,0x501804010),
(72495,0x501804010),(72505,0x501804010),(72515,0x501804010),(72525,0x501804010),
(72535,0x501804010),(72545,0x501804010),(72555,0x401804010),(72565,0x401804010),
(72575,0x401804010),(72585,0x401804010),(72595,0x401804010),(72605,0x401804010),
(72615,0x401804010),(72625,0x401804010),(72635,0x401804010),(72645,0x401804010),
(72655,0x401804010),(72665,0x401804010),(72675,0x401804010),(72685,0x401804010),
(72695,0x401804010),(72705,0x401804010),(72715,0x401804010),(72725,0x401804010)] = true := by
  decide +kernel

private def c6_177 : run g6 6 4096 256 cl6 72735 [
(72735,0x401804010),(72745,0x401804010),(72755,0x401804010),(72765,0x401804010),
(72775,0x401804010),(72785,0x401804010),(72795,0x401804010),(72805,0x401804010),
(72815,0x401804010),(72825,0x401804010),(72835,0x401804010),(72845,0x401804010),
(72855,0x401804010),(72865,0x401804010),(72875,0x401804010),(72885,0x401804010),
(72895,0x401804010),(72905,0x401804010),(72915,0x401804010),(72925,0x401804010),
(72935,0x401804010),(72945,0x401804010),(72955,0x401804010),(72965,0x401804010),
(72975,0x401804010),(72985,0x401804010),(72995,0x401804010),(73005,0x401804010),
(73015,0x401804010),(73025,0x401804010),(73035,0x401804010),(73045,0x401804010),
(73055,0x401804010),(73065,0x40170400f),(73075,0x40170400f),(73085,0x40170400f),
(73095,0x40170400f),(73105,0x40170400f),(73115,0x40170400f),(73125,0x40170400f),
(73135,0x40170400f),(73145,0x40170400f),(73155,0x40170400f),(73165,0x40170400f),
(73175,0x40170400f),(73185,0x40170400f),(73195,0x40170400f),(73205,0x40170400f),
(73215,0x40170400f),(73225,0x40170400f),(73235,0x40170400f),(73245,0x40170400f),
(73255,0x40170400f),(73265,0x40170400f),(73275,0x40170400f),(73285,0x40170400f),
(73295,0x40170400f),(73305,0x40170400f),(73315,0x40170400f),(73325,0x40170400f),
(73335,0x40170400f),(73345,0x40170400f),(73355,0x40170400f),(73365,0x40170400f)] = true := by
  decide +kernel

private def c6_178 : run g6 6 4096 256 cl6 73375 [
(73375,0x40170400f),(73385,0x40170400f),(73395,0x40170400f),(73405,0x40170400f),
(73415,0x40170400f),(73425,0x40170400f),(73435,0x40170400f),(73445,0x40170400f),
(73455,0x40170400f),(73465,0x40170400f),(73475,0x40170400f),(73485,0x40170400f),
(73495,0x40170400f),(73505,0x40170400f),(73515,0x40170400f),(73525,0x40170400f),
(73535,0x40170400f),(73545,0x40170400f),(73555,0x40170400f),(73565,0x40170400f),
(73575,0x40170400f),(73585,0x40170400f),(73595,0x30170400f),(73605,0x30170400f),
(73615,0x30170400f),(73625,0x30170400f),(73635,0x30170400f),(73645,0x30170400f),
(73655,0x30170400f),(73665,0x30170400f),(73675,0x30170400f),(73685,0x30170400f),
(73695,0x40160400f),(73705,0x40160400f),(73715,0x40160400f),(73725,0x40160400f),
(73735,0x40160400f),(73745,0x40160400f),(73755,0x40160400f),(73765,0x40160400f),
(73775,0x40160400f),(73785,0x40160400f),(73795,0x40160400f),(73805,0x40160400f),
(73815,0x40160400f),(73825,0x40160300f),(73835,0x40160300f),(73845,0x40160300f),
(73855,0x40160300f),(73865,0x40160300f),(73875,0x40160300f),(73885,0x40160300f),
(73895,0x40160300f),(73905,0x40160300f),(73915,0x40160300f),(73925,0x40160300f),
(73935,0x40160300f),(73945,0x40160300f),(73955,0x40160300f),(73965,0x40160300f),
(73975,0x40160300f),(73985,0x40160300f),(73995,0x40160300f),(74005,0x40160300f)] = true := by
  decide +kernel

private def c6_179 : run g6 6 4096 256 cl6 74015 [
(74015,0x40160400e),(74025,0x40160400e),(74035,0x40160400e),(74045,0x40160400e),
(74055,0x40160400e),(74065,0x40160400e),(74075,0x40160400e),(74085,0x40160400e),
(74095,0x40160400e),(74105,0x40160400e),(74115,0x40160400e),(74125,0x40160400e),
(74135,0x40160400e),(74145,0x40160400e),(74155,0x30160400e),(74165,0x30160400e),
(74175,0x30160400e),(74185,0x30160400e),(74195,0x30160400e),(74205,0x30160400e),
(74215,0x30160400e),(74225,0x30160400e),(74235,0x30160400e),(74245,0x30160400e),
(74255,0x30160400e),(74265,0x30160400e),(74275,0x30160400e),(74285,0x30160400e),
(74295,0x30160400e),(74305,0x30160400e),(74315,0x30160400e),(74325,0x30160400e),
(74335,0x30160400e),(74345,0x40150400e),(74355,0x40150400e),(74365,0x40150400e),
(74375,0x40150400e),(74385,0x40150400e),(74395,0x40150400e),(74405,0x40150400e),
(74415,0x40150400e),(74425,0x40150400e),(74435,0x40150400e),(74445,0x40150400e),
(74455,0x40150400e),(74465,0x40150400e),(74475,0x40150400e),(74485,0x40150400e),
(74495,0x40150400e),(74505,0x40150400e),(74515,0x40150400e),(74525,0x40150400e),
(74535,0x40150400e),(74545,0x40150400e),(74555,0x40150400e),(74565,0x40150400e),
(74575,0x40150400e),(74585,0x40150400e),(74595,0x40150400e),(74605,0x40150400e),
(74615,0x40150400e),(74625,0x40150300e),(74635,0x40150300e),(74645,0x40150300e)] = true := by
  decide +kernel

private def c6_180 : run g6 6 4096 256 cl6 74655 [
(74655,0x40150300e),(74665,0x40150300e),(74675,0x40150300e),(74685,0x40150300e),
(74695,0x40150300e),(74705,0x40150300e),(74715,0x40150300e),(74725,0x40150300e),
(74735,0x40150300e),(74745,0x30150300e),(74755,0x30150300e),(74765,0x30150300e),
(74775,0x30150300e),(74785,0x30150300e),(74795,0x30150300e),(74805,0x30150300e),
(74815,0x30150300e),(74825,0x30150300e),(74835,0x30150300e),(74845,0x30150300e),
(74855,0x30150300e),(74865,0x30150300e),(74875,0x30150300e),(74885,0x30150300e),
(74895,0x30150300e),(74905,0x30150300e),(74915,0x30150300e),(74925,0x30150300e),
(74935,0x30150300e),(74945,0x30150300e),(74955,0x30150300e),(74965,0x30150300e),
(74975,0x30150300e),(74985,0x30150300e),(74995,0x30150300e),(75005,0x30150300e),
(75015,0x30150300e),(75025,0x30150300e),(75035,0x30150300e),(75045,0x40140400d),
(75055,0x40140400d),(75065,0x40140400d),(75075,0x40140400d),(75085,0x40140400d),
(75095,0x40140400d),(75105,0x40140400d),(75115,0x40140400d),(75125,0x40140400d),
(75135,0x40140400d),(75145,0x40140400d),(75155,0x40140400d),(75165,0x40140400d),
(75175,0x40140400d),(75185,0x40140400d),(75195,0x40140400d),(75205,0x40140400d),
(75215,0x40140400d),(75225,0x40140400d),(75235,0x40140400d),(75245,0x40140400d),
(75255,0x40140400d),(75265,0x40140400d),(75275,0x40140400d),(75285,0x40140400d)] = true := by
  decide +kernel

private def c6_181 : run g6 6 4096 256 cl6 75295 [
(75295,0x40140400d),(75305,0x40140400d),(75315,0x40140400d),(75325,0x40140400d),
(75335,0x40140400d),(75345,0x40140400d),(75355,0x30140400d),(75365,0x30140400d),
(75375,0x30140400d),(75385,0x30140400d),(75395,0x30140400d),(75405,0x30140400d),
(75415,0x30140400d),(75425,0x30140400d),(75435,0x30140400d),(75445,0x30140400d),
(75455,0x30140400d),(75465,0x30140400d),(75475,0x30140400d),(75485,0x30140300d),
(75495,0x30140300d),(75505,0x30140300d),(75515,0x30140300d),(75525,0x30140300d),
(75535,0x30140300d),(75545,0x30140300d),(75555,0x30140300d),(75565,0x30140300d),
(75575,0x30140300d),(75585,0x30140300d),(75595,0x30140300d),(75605,0x30140300d),
(75615,0x30140300d),(75625,0x30140300d),(75635,0x30140300d),(75645,0x30140300d),
(75655,0x30140300d),(75665,0x30140300d),(75675,0x30140300d),(75685,0x30140300d),
(75695,0x30140300d),(75705,0x30140300d),(75715,0x30140300d),(75725,0x30140300d),
(75735,0x30140300d),(75745,0x30140300d),(75755,0x30140300d),(75765,0x30140300d),
(75775,0x30140300d),(75785,0x40130300d),(75795,0x40130300d),(75805,0x40130300d),
(75815,0x40130300d),(75825,0x40130300d),(75835,0x40130300d),(75845,0x40130300d),
(75855,0x40130300d),(75865,0x40130300d),(75875,0x40130300d),(75885,0x40130300d),
(75895,0x40130300d),(75905,0x40130300d),(75915,0x40130300d),(75925,0x40130300d)] = true := by
  decide +kernel

private def c6_182 : run g6 6 4096 256 cl6 75935 [
(75935,0x40130300d),(75945,0x40130300d),(75955,0x40130300d),(75965,0x40130300d),
(75975,0x40130300d),(75985,0x40130300d),(75995,0x30130300d),(76005,0x30130300d),
(76015,0x30130300d),(76025,0x30130300d),(76035,0x30130300d),(76045,0x30130300d),
(76055,0x30130300d),(76065,0x30130300d),(76075,0x30130300d),(76085,0x30130300d),
(76095,0x30130300d),(76105,0x30130300d),(76115,0x30130300d),(76125,0x30130300d),
(76135,0x30130300d),(76145,0x30130300d),(76155,0x30130300d),(76165,0x30130400c),
(76175,0x30130400c),(76185,0x30130400c),(76195,0x30130400c),(76205,0x30130400c),
(76215,0x30130400c),(76225,0x30130400c),(76235,0x30130400c),(76245,0x30130400c),
(76255,0x30130400c),(76265,0x30130400c),(76275,0x30130400c),(76285,0x30130400c),
(76295,0x30130400c),(76305,0x30130400c),(76315,0x30130400c),(76325,0x30130400c),
(76335,0x30130400c),(76345,0x30130400c),(76355,0x30130400c),(76365,0x30130400c),
(76375,0x30130400c),(76385,0x30130400c),(76395,0x30130400c),(76405,0x30130300c),
(76415,0x30130300c),(76425,0x30130300c),(76435,0x30130300c),(76445,0x30130300c),
(76455,0x30130300c),(76465,0x30130300c),(76475,0x30130300c),(76485,0x30130300c),
(76495,0x30130300c),(76505,0x30130300c),(76515,0x30130300c),(76525,0x30130300c),
(76535,0x30130300c),(76545,0x30130300c),(76555,0x30130300c),(76565,0x40120300c)] = true := by
  decide +kernel

private def c6_183 : run g6 6 4096 256 cl6 76575 [
(76575,0x40120300c),(76585,0x40120300c),(76595,0x40120300c),(76605,0x40120300c),
(76615,0x40120300c),(76625,0x40120300c),(76635,0x40120300c),(76645,0x40120300c),
(76655,0x40120300c),(76665,0x40120300c),(76675,0x30120300c),(76685,0x30120300c),
(76695,0x30120300c),(76705,0x30120300c),(76715,0x30120300c),(76725,0x30120300c),
(76735,0x30120300c),(76745,0x30120300c),(76755,0x30120300c),(76765,0x30120300c),
(76775,0x30120300c),(76785,0x30120300c),(76795,0x30120300c),(76805,0x30120300c),
(76815,0x30120300c),(76825,0x30120300c),(76835,0x30120300c),(76845,0x30120300c),
(76855,0x30120300c),(76865,0x30120300c),(76875,0x30120300c),(76885,0x30120300c),
(76895,0x30120300c),(76905,0x30120300c),(76915,0x30120300c),(76925,0x30120300c),
(76935,0x30120300c),(76945,0x30120300c),(76955,0x30120300c),(76965,0x30120300c),
(76975,0x30120300c),(76985,0x30120300c),(76995,0x30120300c),(77005,0x30120300c),
(77015,0x30120300c),(77025,0x30120300c),(77035,0x30120300c),(77045,0x30120300c),
(77055,0x30120300c),(77065,0x30120300c),(77075,0x30120300c),(77085,0x30120300c),
(77095,0x30120300c),(77105,0x30120300c),(77115,0x30120300c),(77125,0x30120300c),
(77135,0x30120300c),(77145,0x30120300c),(77155,0x30120300c),(77165,0x30120300c),
(77175,0x30120300c),(77185,0x30120300c),(77195,0x30120300c),(77205,0x30120300c)] = true := by
  decide +kernel

private def c6_184 : run g6 6 4096 256 cl6 77215 [
(77215,0x30120300c),(77225,0x30120300c),(77235,0x30120300c),(77245,0x30120300c),
(77255,0x30120300c),(77265,0x30120300c),(77275,0x30120300c),(77285,0x30120300c),
(77295,0x30120300c),(77305,0x30120300c),(77315,0x30120300c),(77325,0x30120300c),
(77335,0x30120300c),(77345,0x30120300c),(77355,0x30120300c),(77365,0x30120300c),
(77375,0x30120300c),(77385,0x30120300c),(77395,0x30110300b),(77405,0x30110300b),
(77415,0x30110300b),(77425,0x30110300b),(77435,0x30110300b),(77445,0x30110300b),
(77455,0x30110300b),(77465,0x30110300b),(77475,0x30110300b),(77485,0x30110300b),
(77495,0x30110300b),(77505,0x30110300b),(77515,0x30110300b),(77525,0x30110300b),
(77535,0x30110300b),(77545,0x30110300b),(77555,0x30110300b),(77565,0x30110300b),
(77575,0x30110300b),(77585,0x30110300b),(77595,0x30110300b),(77605,0x30110300b),
(77615,0x30110300b),(77625,0x30110300b),(77635,0x30110300b),(77645,0x30110300b),
(77655,0x30110300b),(77665,0x30110300b),(77675,0x30110300b),(77685,0x30110300b),
(77695,0x30110300b),(77705,0x30110300b),(77715,0x30110300b),(77725,0x30110300b),
(77735,0x30110300b),(77745,0x30110300b),(77755,0x30110300b),(77765,0x30110300b),
(77775,0x30110300b),(77785,0x30110300b),(77795,0x30110300b),(77805,0x30110300b),
(77815,0x30110300b),(77825,0x30110300b),(77835,0x30110300b),(77845,0x30110300b)] = true := by
  decide +kernel

private def c6_185 : run g6 6 4096 256 cl6 77855 [
(77855,0x30110300b),(77865,0x30110300b),(77875,0x30110300b),(77885,0x30110300b),
(77895,0x30110300b),(77905,0x30110300b),(77915,0x30110300b),(77925,0x30110300b),
(77935,0x30110300b),(77945,0x30110300b),(77955,0x30110300b),(77965,0x30110300b),
(77975,0x30110300b),(77985,0x30110300b),(77995,0x30110300b),(78005,0x30110300b),
(78015,0x30110300b),(78025,0x30110300b),(78035,0x30110300b),(78045,0x30110300b),
(78055,0x30110300b),(78065,0x30110300b),(78075,0x30110300b),(78085,0x30110300b),
(78095,0x30110300b),(78105,0x30110300b),(78115,0x30110300b),(78125,0x30110300b),
(78135,0x30110300b),(78145,0x30110300b),(78155,0x20110300b),(78165,0x20110300b),
(78175,0x20110300b),(78185,0x20110300b),(78195,0x20110300b),(78205,0x20110300b),
(78215,0x20110300b),(78225,0x20110300b),(78235,0x20110300b),(78245,0x20110300b),
(78255,0x20110300b),(78265,0x20110300b),(78275,0x20110300b),(78285,0x30100300b),
(78295,0x30100300b),(78305,0x30100300b),(78315,0x30100300b),(78325,0x30100300b),
(78335,0x30100300b),(78345,0x30100300b),(78355,0x30100300b),(78365,0x30100300b),
(78375,0x30100300b),(78385,0x30100300b),(78395,0x30100300b),(78405,0x30100300b),
(78415,0x30100300b),(78425,0x30100300b),(78435,0x30100300b),(78445,0x30100300b),
(78455,0x30100300b),(78465,0x30100300b),(78475,0x30100200b),(78485,0x30100200b)] = true := by
  decide +kernel

private def c6_186 : run g6 6 4096 256 cl6 78495 [
(78495,0x30100200b),(78505,0x30100200b),(78515,0x30100200b),(78525,0x30100200b),
(78535,0x30100200b),(78545,0x30100200b),(78555,0x30100200b),(78565,0x30100200b),
(78575,0x30100200b),(78585,0x30100200b),(78595,0x30100200b),(78605,0x30100200b),
(78615,0x30100200b),(78625,0x30100200b),(78635,0x30100200b),(78645,0x30100200b),
(78655,0x30100200b),(78665,0x30100200b),(78675,0x30100200b),(78685,0x30100200b),
(78695,0x30100200b),(78705,0x30100200b),(78715,0x30100200b),(78725,0x30100200b),
(78735,0x30100200b),(78745,0x30100200b),(78755,0x30100300a),(78765,0x30100300a),
(78775,0x30100300a),(78785,0x30100300a),(78795,0x30100300a),(78805,0x30100300a),
(78815,0x30100300a),(78825,0x30100300a),(78835,0x30100300a),(78845,0x30100300a),
(78855,0x30100300a),(78865,0x30100300a),(78875,0x30100300a),(78885,0x30100300a),
(78895,0x30100300a),(78905,0x30100300a),(78915,0x30100300a),(78925,0x30100300a),
(78935,0x30100300a),(78945,0x30100300a),(78955,0x30100300a),(78965,0x20100300a),
(78975,0x20100300a),(78985,0x20100300a),(78995,0x20100300a),(79005,0x20100300a),
(79015,0x20100300a),(79025,0x20100300a),(79035,0x20100300a),(79045,0x20100300a),
(79055,0x20100300a),(79065,0x20100300a),(79075,0x20100300a),(79085,0x20100300a),
(79095,0x20100300a),(79105,0x20100300a),(79115,0x20100300a),(79125,0x20100300a)] = true := by
  decide +kernel

private def c6_187 : run g6 6 4096 256 cl6 79135 [
(79135,0x20100300a),(79145,0x20100300a),(79155,0x20100300a),(79165,0x20100300a),
(79175,0x20100300a),(79185,0x20100300a),(79195,0x20100300a),(79205,0x20100300a),
(79215,0x20100300a),(79225,0x20100300a),(79235,0x20100300a),(79245,0x300f0300a),
(79255,0x300f0300a),(79265,0x300f0300a),(79275,0x300f0300a),(79285,0x300f0300a),
(79295,0x300f0300a),(79305,0x300f0300a),(79315,0x300f0300a),(79325,0x300f0300a),
(79335,0x300f0300a),(79345,0x300f0300a),(79355,0x300f0300a),(79365,0x300f0300a),
(79375,0x300f0300a),(79385,0x300f0300a),(79395,0x300f0300a),(79405,0x300f0300a),
(79415,0x300f0300a),(79425,0x300f0300a),(79435,0x300f0300a),(79445,0x300f0300a),
(79455,0x300f0300a),(79465,0x300f0300a),(79475,0x300f0300a),(79485,0x300f0300a),
(79495,0x300f0300a),(79505,0x300f0300a),(79515,0x300f0300a),(79525,0x300f0300a),
(79535,0x300f0300a),(79545,0x300f0300a),(79555,0x300f0300a),(79565,0x300f0300a),
(79575,0x300f0300a),(79585,0x300f0300a),(79595,0x300f0300a),(79605,0x300f0300a),
(79615,0x300f0300a),(79625,0x300f0300a),(79635,0x300f0300a),(79645,0x300f0200a),
(79655,0x300f0200a),(79665,0x300f0200a),(79675,0x300f0200a),(79685,0x300f0200a),
(79695,0x300f0200a),(79705,0x300f0200a),(79715,0x300f0200a),(79725,0x300f0200a),
(79735,0x300f0200a),(79745,0x300f0200a),(79755,0x300f0200a),(79765,0x300f0200a)] = true := by
  decide +kernel

private def c6_188 : run g6 6 4096 256 cl6 79775 [
(79775,0x300f0200a),(79785,0x300f0200a),(79795,0x300f0200a),(79805,0x300f0200a),
(79815,0x200f0200a),(79825,0x200f0200a),(79835,0x200f0200a),(79845,0x200f0200a),
(79855,0x200f0200a),(79865,0x200f0200a),(79875,0x200f0200a),(79885,0x200f0200a),
(79895,0x200f0200a),(79905,0x200f0200a),(79915,0x200f0200a),(79925,0x200f0200a),
(79935,0x200f0200a),(79945,0x200f0200a),(79955,0x200f0200a),(79965,0x200f0200a),
(79975,0x200f0200a),(79985,0x200f0200a),(79995,0x200f0200a),(80005,0x200f0200a),
(80015,0x200f0200a),(80025,0x200f0200a),(80035,0x200f0200a),(80045,0x200f0200a),
(80055,0x200f0200a),(80065,0x200f0200a),(80075,0x200f0200a),(80085,0x200f0200a),
(80095,0x200f0200a),(80105,0x200f0200a),(80115,0x200f0200a),(80125,0x200f0200a),
(80135,0x200f0200a),(80145,0x200f0200a),(80155,0x200f0200a),(80165,0x200f0200a),
(80175,0x200f0200a),(80185,0x200f0200a),(80195,0x200f0200a),(80205,0x200f0200a),
(80215,0x200f0200a),(80225,0x200f0200a),(80235,0x200f0200a),(80245,0x200f0200a),
(80255,0x200f0200a),(80265,0x200f0200a),(80275,0x300e03009),(80285,0x300e03009),
(80295,0x300e03009),(80305,0x300e03009),(80315,0x300e03009),(80325,0x300e03009),
(80335,0x300e03009),(80345,0x300e03009),(80355,0x300e03009),(80365,0x300e03009),
(80375,0x300e03009),(80385,0x300e03009),(80395,0x300e03009),(80405,0x300e03009)] = true := by
  decide +kernel

private def c6_189 : run g6 6 4096 256 cl6 80415 [
(80415,0x300e03009),(80425,0x300e03009),(80435,0x300e03009),(80445,0x300e03009),
(80455,0x300e03009),(80465,0x300e03009),(80475,0x300e03009),(80485,0x300e03009),
(80495,0x300e03009),(80505,0x300e03009),(80515,0x300e03009),(80525,0x300e03009),
(80535,0x300e03009),(80545,0x300e03009),(80555,0x300e03009),(80565,0x300e03009),
(80575,0x300e03009),(80585,0x300e03009),(80595,0x300e03009),(80605,0x300e03009),
(80615,0x300e03009),(80625,0x300e03009),(80635,0x300e03009),(80645,0x300e03009),
(80655,0x300e03009),(80665,0x300e03009),(80675,0x300e03009),(80685,0x300e03009),
(80695,0x300e03009),(80705,0x300e03009),(80715,0x300e03009),(80725,0x300e03009),
(80735,0x200e03009),(80745,0x200e03009),(80755,0x200e03009),(80765,0x200e03009),
(80775,0x200e03009),(80785,0x200e03009),(80795,0x200e03009),(80805,0x200e03009),
(80815,0x200e03009),(80825,0x200e03009),(80835,0x200e03009),(80845,0x200e03009),
(80855,0x200e03009),(80865,0x200e03009),(80875,0x200e03009),(80885,0x200e03009),
(80895,0x200e03009),(80905,0x200e03009),(80915,0x200e03009),(80925,0x200e03009),
(80935,0x200e02009),(80945,0x200e02009),(80955,0x200e02009),(80965,0x200e02009),
(80975,0x200e02009),(80985,0x200e02009),(80995,0x200e02009),(81005,0x200e02009),
(81015,0x200e02009),(81025,0x200e02009),(81035,0x200e02009),(81045,0x200e02009)] = true := by
  decide +kernel

private def c6_190 : run g6 6 4096 256 cl6 81055 [
(81055,0x200e02009),(81065,0x200e02009),(81075,0x200e02009),(81085,0x200e02009),
(81095,0x200e02009),(81105,0x200e02009),(81115,0x200e02009),(81125,0x200e02009),
(81135,0x200e02009),(81145,0x200e02009),(81155,0x200e02009),(81165,0x200e02009),
(81175,0x200e02009),(81185,0x200e02009),(81195,0x200e02009),(81205,0x200e02009),
(81215,0x200e02009),(81225,0x200e02009),(81235,0x200e02009),(81245,0x200e02009),
(81255,0x200e02009),(81265,0x200e02009),(81275,0x200e02009),(81285,0x200e02009),
(81295,0x200e02009),(81305,0x200e02009),(81315,0x200e02009),(81325,0x200e02009),
(81335,0x200e02009),(81345,0x200e02009),(81355,0x200e02009),(81365,0x200e02009),
(81375,0x200e02009),(81385,0x300d02009),(81395,0x300d02009),(81405,0x300d02009),
(81415,0x300d02009),(81425,0x300d02009),(81435,0x300d02009),(81445,0x300d02009),
(81455,0x300d02009),(81465,0x300d02009),(81475,0x300d02009),(81485,0x300d02009),
(81495,0x300d02009),(81505,0x300d02009),(81515,0x300d02009),(81525,0x300d02009),
(81535,0x300d02009),(81545,0x300d02009),(81555,0x300d02009),(81565,0x300d02009),
(81575,0x300d02009),(81585,0x300d02009),(81595,0x300d02009),(81605,0x300d02009),
(81615,0x300d02009),(81625,0x300d02009),(81635,0x300d02009),(81645,0x300d02009),
(81655,0x300d02009),(81665,0x300d02009),(81675,0x300d02009),(81685,0x300d02009)] = true := by
  decide +kernel

private def c6_191 : run g6 6 4096 256 cl6 81695 [
(81695,0x300d02009),(81705,0x300d02009),(81715,0x300d02009),(81725,0x200d02009),
(81735,0x200d02009),(81745,0x200d02009),(81755,0x200d02009),(81765,0x200d02009),
(81775,0x200d02009),(81785,0x200d02009),(81795,0x200d02009),(81805,0x200d02009),
(81815,0x200d02009),(81825,0x200d02009),(81835,0x200d02009),(81845,0x200d02009),
(81855,0x200d02009),(81865,0x200d02009),(81875,0x200d02009),(81885,0x200d02009),
(81895,0x200d02009),(81905,0x200d02009),(81915,0x200d02009),(81925,0x200d02009),
(81935,0x200d02009),(81945,0x200d02009),(81955,0x200d02009),(81965,0x200d02009),
(81975,0x200d02009),(81985,0x200d03008),(81995,0x200d03008),(82005,0x200d03008),
(82015,0x200d03008),(82025,0x200d03008),(82035,0x200d03008),(82045,0x200d03008),
(82055,0x200d03008),(82065,0x200d03008),(82075,0x200d03008),(82085,0x200d03008),
(82095,0x200d03008),(82105,0x200d03008),(82115,0x200d03008),(82125,0x200d03008),
(82135,0x200d03008),(82145,0x200d03008),(82155,0x200d03008),(82165,0x200d03008),
(82175,0x200d03008),(82185,0x200d03008),(82195,0x200d03008),(82205,0x200d03008),
(82215,0x200d03008),(82225,0x200d03008),(82235,0x200d03008),(82245,0x200d03008),
(82255,0x200d03008),(82265,0x200d03008),(82275,0x200d03008),(82285,0x200d03008),
(82295,0x200d03008),(82305,0x200d03008),(82315,0x200d03008),(82325,0x200d03008)] = true := by
  decide +kernel

private def c6_192 : run g6 6 4096 256 cl6 82335 [
(82335,0x200d03008),(82345,0x200d03008),(82355,0x200d02008),(82365,0x200d02008),
(82375,0x200d02008),(82385,0x200d02008),(82395,0x200d02008),(82405,0x200d02008),
(82415,0x200d02008),(82425,0x200d02008),(82435,0x200d02008),(82445,0x200d02008),
(82455,0x200d02008),(82465,0x200d02008),(82475,0x200d02008),(82485,0x200d02008),
(82495,0x200d02008),(82505,0x200d02008),(82515,0x200d02008),(82525,0x200d02008),
(82535,0x200d02008),(82545,0x200d02008),(82555,0x200d02008),(82565,0x200d02008),
(82575,0x200d02008),(82585,0x200d02008),(82595,0x200d02008),(82605,0x300c02008),
(82615,0x300c02008),(82625,0x300c02008),(82635,0x300c02008),(82645,0x300c02008),
(82655,0x300c02008),(82665,0x300c02008),(82675,0x300c02008),(82685,0x300c02008),
(82695,0x300c02008),(82705,0x300c02008),(82715,0x300c02008),(82725,0x300c02008),
(82735,0x300c02008),(82745,0x300c02008),(82755,0x300c02008),(82765,0x300c02008),
(82775,0x300c02008),(82785,0x200c02008),(82795,0x200c02008),(82805,0x200c02008),
(82815,0x200c02008),(82825,0x200c02008),(82835,0x200c02008),(82845,0x200c02008),
(82855,0x200c02008),(82865,0x200c02008),(82875,0x200c02008),(82885,0x200c02008),
(82895,0x200c02008),(82905,0x200c02008),(82915,0x200c02008),(82925,0x200c02008),
(82935,0x200c02008),(82945,0x200c02008),(82955,0x200c02008),(82965,0x200c02008)] = true := by
  decide +kernel

private def c6_193 : run g6 6 4096 256 cl6 82975 [
(82975,0x200c02008),(82985,0x200c02008),(82995,0x200c02008),(83005,0x200c02008),
(83015,0x200c02008),(83025,0x200c02008),(83035,0x200c02008),(83045,0x200c02008),
(83055,0x200c02008),(83065,0x200c02008),(83075,0x200c02008),(83085,0x200c02008),
(83095,0x200c02008),(83105,0x200c02008),(83115,0x200c02008),(83125,0x200c02008),
(83135,0x200c02008),(83145,0x200c02008),(83155,0x200c02008),(83165,0x200c02008),
(83175,0x200c02008),(83185,0x200c02008),(83195,0x200c02008),(83205,0x200c02008),
(83215,0x200c02008),(83225,0x200c02008),(83235,0x200c02008),(83245,0x200c02008),
(83255,0x200c02008),(83265,0x200c02008),(83275,0x200c02008),(83285,0x200c02008),
(83295,0x200c02008),(83305,0x200c02008),(83315,0x200c02008),(83325,0x200c02008),
(83335,0x200c02008),(83345,0x200c02008),(83355,0x200c02008),(83365,0x200c02008),
(83375,0x200c02008),(83385,0x200c02008),(83395,0x200c02008),(83405,0x200c02008),
(83415,0x200c02008),(83425,0x200c02008),(83435,0x200c02008),(83445,0x200c02008),
(83455,0x200c02008),(83465,0x200c02008),(83475,0x200c02008),(83485,0x200c02008),
(83495,0x200c02008),(83505,0x200c02008),(83515,0x200c02008),(83525,0x200c02008),
(83535,0x200c02008),(83545,0x200c02008),(83555,0x200c02008),(83565,0x200c02008),
(83575,0x200c02008),(83585,0x200c02008),(83595,0x200c02008),(83605,0x200c02008)] = true := by
  decide +kernel

private def c6_194 : run g6 6 4096 256 cl6 83615 [
(83615,0x200c02008),(83625,0x200c02008),(83635,0x200c02008),(83645,0x200c02008),
(83655,0x200c02008),(83665,0x200c02008),(83675,0x200c02008),(83685,0x200c02008),
(83695,0x200c02008),(83705,0x200c02008),(83715,0x200c02008),(83725,0x200c02008),
(83735,0x200c02008),(83745,0x200c02008),(83755,0x200c02008),(83765,0x200c02008),
(83775,0x200c02008),(83785,0x200c02008),(83795,0x200c02008),(83805,0x200c02008),
(83815,0x200c02008),(83825,0x200c02008),(83835,0x200c02008),(83845,0x200c02008),
(83855,0x200c02008),(83865,0x200c02008),(83875,0x200c02008),(83885,0x200c02008),
(83895,0x200c02008),(83905,0x200c02008),(83915,0x200c02008),(83925,0x200c02008),
(83935,0x200b02007),(83945,0x200b02007),(83955,0x200b02007),(83965,0x200b02007),
(83975,0x200b02007),(83985,0x200b02007),(83995,0x200b02007),(84005,0x200b02007),
(84015,0x200b02007),(84025,0x200b02007),(84035,0x200b02007),(84045,0x200b02007),
(84055,0x200b02007),(84065,0x200b02007),(84075,0x200b02007),(84085,0x200b02007),
(84095,0x200b02007),(84105,0x200b02007),(84115,0x200b02007),(84125,0x200b02007),
(84135,0x200b02007),(84145,0x200b02007),(84155,0x200b02007),(84165,0x200b02007),
(84175,0x200b02007),(84185,0x200b02007),(84195,0x200b02007),(84205,0x200b02007),
(84215,0x200b02007),(84225,0x200b02007),(84235,0x200b02007),(84245,0x200b02007)] = true := by
  decide +kernel

private def c6_195 : run g6 6 4096 256 cl6 84255 [
(84255,0x200b02007),(84265,0x200b02007),(84275,0x200b02007),(84285,0x200b02007),
(84295,0x200b02007),(84305,0x200b02007),(84315,0x200b02007),(84325,0x200b02007),
(84335,0x200b02007),(84345,0x200b02007),(84355,0x200b02007),(84365,0x200b02007),
(84375,0x200b02007),(84385,0x200b02007),(84395,0x200b02007),(84405,0x200b02007),
(84415,0x200b02007),(84425,0x200b02007),(84435,0x200b02007),(84445,0x200b02007),
(84455,0x200b02007),(84465,0x200b02007),(84475,0x200b02007),(84485,0x200b02007),
(84495,0x200b02007),(84505,0x200b02007),(84515,0x200b02007),(84525,0x200b02007),
(84535,0x200b02007),(84545,0x200b02007),(84555,0x200b02007),(84565,0x200b02007),
(84575,0x200b02007),(84585,0x200b02007),(84595,0x200b02007),(84605,0x200b02007),
(84615,0x200b02007),(84625,0x200b02007),(84635,0x200b02007),(84645,0x200b02007),
(84655,0x200b02007),(84665,0x200b02007),(84675,0x200b02007),(84685,0x200b02007),
(84695,0x200b02007),(84705,0x200b02007),(84715,0x200b02007),(84725,0x200b02007),
(84735,0x200b02007),(84745,0x200b02007),(84755,0x200b02007),(84765,0x200b02007),
(84775,0x200b02007),(84785,0x200b02007),(84795,0x200b02007),(84805,0x200b02007),
(84815,0x200b02007),(84825,0x200b02007),(84835,0x200b02007),(84845,0x200b02007),
(84855,0x200b02007),(84865,0x200b02007),(84875,0x200b02007),(84885,0x200b02007)] = true := by
  decide +kernel

private def c6_196 : run g6 6 4096 256 cl6 84895 [
(84895,0x200b02007),(84905,0x200b02007),(84915,0x200b02007),(84925,0x200b02007),
(84935,0x200b02007),(84945,0x200b02007),(84955,0x200b02007),(84965,0x200b02007),
(84975,0x200b02007),(84985,0x200b02007),(84995,0x200b02007),(85005,0x200b02007),
(85015,0x200b02007),(85025,0x200b02007),(85035,0x200b02007),(85045,0x200b02007),
(85055,0x200b02007),(85065,0x200b02007),(85075,0x200b02007),(85085,0x200b02007),
(85095,0x200b02007),(85105,0x200b02007),(85115,0x200b02007),(85125,0x200b02007),
(85135,0x200b02007),(85145,0x200b02007),(85155,0x200b02007),(85165,0x200b02007),
(85175,0x200b02007),(85185,0x200b02007),(85195,0x100b02007),(85205,0x100b02007),
(85215,0x100b02007),(85225,0x100b02007),(85235,0x100b02007),(85245,0x100b02007),
(85255,0x100b02007),(85265,0x100b02007),(85275,0x100b02007),(85285,0x100b02007),
(85295,0x100b02007),(85305,0x100b02007),(85315,0x100b02007),(85325,0x100b02007),
(85335,0x100b02007),(85345,0x100b02007),(85355,0x100b02007),(85365,0x100b02007),
(85375,0x100b02007),(85385,0x100b02007),(85395,0x100b02007),(85405,0x100b02007),
(85415,0x200a02007),(85425,0x200a02007),(85435,0x200a02007),(85445,0x200a02007),
(85455,0x200a02007),(85465,0x200a02007),(85475,0x200a02007),(85485,0x200a02007),
(85495,0x200a02007),(85505,0x200a02007),(85515,0x200a02007),(85525,0x200a02007)] = true := by
  decide +kernel

private def c6_197 : run g6 6 4096 256 cl6 85535 [
(85535,0x200a02007),(85545,0x200a02007),(85555,0x200a02007),(85565,0x200a02007),
(85575,0x200a02007),(85585,0x200a02007),(85595,0x200a02007),(85605,0x200a02007),
(85615,0x200a02007),(85625,0x200a02007),(85635,0x200a02007),(85645,0x200a02007),
(85655,0x200a02007),(85665,0x200a02007),(85675,0x200a02007),(85685,0x200a02007),
(85695,0x200a02007),(85705,0x200a02007),(85715,0x200a02007),(85725,0x200a01007),
(85735,0x200a01007),(85745,0x200a01007),(85755,0x200a01007),(85765,0x200a01007),
(85775,0x200a01007),(85785,0x200a01007),(85795,0x200a01007),(85805,0x200a01007),
(85815,0x200a01007),(85825,0x200a01007),(85835,0x200a01007),(85845,0x200a01007),
(85855,0x200a01007),(85865,0x200a01007),(85875,0x200a01007),(85885,0x200a01007),
(85895,0x200a01007),(85905,0x200a01007),(85915,0x200a01007),(85925,0x200a01007),
(85935,0x200a01007),(85945,0x200a01007),(85955,0x200a01007),(85965,0x200a01007),
(85975,0x200a01007),(85985,0x200a01007),(85995,0x200a01007),(86005,0x200a01007),
(86015,0x200a01007),(86025,0x200a01007),(86035,0x200a01007),(86045,0x200a01007),
(86055,0x200a01007),(86065,0x200a01007),(86075,0x200a01007),(86085,0x200a01007),
(86095,0x200a01007),(86105,0x200a01007),(86115,0x200a01007),(86125,0x200a01007),
(86135,0x200a01007),(86145,0x200a01007),(86155,0x200a01007),(86165,0x200a01007)] = true := by
  decide +kernel

private def c6_198 : run g6 6 4096 256 cl6 86175 [
(86175,0x200a01007),(86185,0x200a01007),(86195,0x200a01007),(86205,0x200a01007),
(86215,0x200a02006),(86225,0x200a02006),(86235,0x200a02006),(86245,0x200a02006),
(86255,0x200a02006),(86265,0x200a02006),(86275,0x200a02006),(86285,0x200a02006),
(86295,0x200a02006),(86305,0x200a02006),(86315,0x200a02006),(86325,0x200a02006),
(86335,0x200a02006),(86345,0x200a02006),(86355,0x200a02006),(86365,0x200a02006),
(86375,0x200a02006),(86385,0x200a02006),(86395,0x200a02006),(86405,0x200a02006),
(86415,0x200a02006),(86425,0x200a02006),(86435,0x200a02006),(86445,0x200a02006),
(86455,0x200a02006),(86465,0x200a02006),(86475,0x200a02006),(86485,0x200a02006),
(86495,0x200a02006),(86505,0x200a02006),(86515,0x200a02006),(86525,0x200a02006),
(86535,0x200a02006),(86545,0x200a02006),(86555,0x200a02006),(86565,0x100a02006),
(86575,0x100a02006),(86585,0x100a02006),(86595,0x100a02006),(86605,0x100a02006),
(86615,0x100a02006),(86625,0x100a02006),(86635,0x100a02006),(86645,0x100a02006),
(86655,0x100a02006),(86665,0x100a02006),(86675,0x100a02006),(86685,0x100a02006),
(86695,0x100a02006),(86705,0x100a02006),(86715,0x100a02006),(86725,0x100a02006),
(86735,0x100a02006),(86745,0x100a02006),(86755,0x100a02006),(86765,0x100a02006),
(86775,0x100a02006),(86785,0x100a02006),(86795,0x100a02006),(86805,0x100a02006)] = true := by
  decide +kernel

private def c6_199 : run g6 6 4096 256 cl6 86815 [
(86815,0x100a02006),(86825,0x100a02006),(86835,0x100a02006),(86845,0x100a02006),
(86855,0x100a02006),(86865,0x100a02006),(86875,0x100a02006),(86885,0x100a02006),
(86895,0x100a02006),(86905,0x100a02006),(86915,0x100a02006),(86925,0x100a02006),
(86935,0x100a02006),(86945,0x100a02006),(86955,0x100a02006),(86965,0x100a02006),
(86975,0x100a02006),(86985,0x100a02006),(86995,0x100a02006),(87005,0x100a02006),
(87015,0x100a02006),(87025,0x100a02006),(87035,0x100a02006),(87045,0x100a02006),
(87055,0x200902006),(87065,0x200902006),(87075,0x200902006),(87085,0x200902006),
(87095,0x200902006),(87105,0x200902006),(87115,0x200902006),(87125,0x200902006),
(87135,0x200902006),(87145,0x200902006),(87155,0x200902006),(87165,0x200902006),
(87175,0x200902006),(87185,0x200902006),(87195,0x200902006),(87205,0x200902006),
(87215,0x200902006),(87225,0x200902006),(87235,0x200902006),(87245,0x200902006),
(87255,0x200902006),(87265,0x200902006),(87275,0x200902006),(87285,0x200902006),
(87295,0x200902006),(87305,0x200902006),(87315,0x200902006),(87325,0x200902006),
(87335,0x200902006),(87345,0x200902006),(87355,0x200902006),(87365,0x200902006),
(87375,0x200902006),(87385,0x200902006),(87395,0x200902006),(87405,0x200902006),
(87415,0x200902006),(87425,0x200902006),(87435,0x200902006),(87445,0x200902006)] = true := by
  decide +kernel

private def c6_200 : run g6 6 4096 256 cl6 87455 [
(87455,0x200902006),(87465,0x200902006),(87475,0x200902006),(87485,0x200902006),
(87495,0x200902006),(87505,0x200902006),(87515,0x200902006),(87525,0x200902006),
(87535,0x200902006),(87545,0x200902006),(87555,0x200902006),(87565,0x200902006),
(87575,0x200902006),(87585,0x200902006),(87595,0x200902006),(87605,0x200902006),
(87615,0x200902006),(87625,0x200902006),(87635,0x200902006),(87645,0x200902006),
(87655,0x200902006),(87665,0x200902006),(87675,0x200902006),(87685,0x200902006),
(87695,0x200902006),(87705,0x200902006),(87715,0x200902006),(87725,0x200902006),
(87735,0x200902006),(87745,0x200902006),(87755,0x200902006),(87765,0x200902006),
(87775,0x200901006),(87785,0x200901006),(87795,0x200901006),(87805,0x200901006),
(87815,0x200901006),(87825,0x200901006),(87835,0x200901006),(87845,0x200901006),
(87855,0x200901006),(87865,0x200901006),(87875,0x200901006),(87885,0x200901006),
(87895,0x200901006),(87905,0x200901006),(87915,0x200901006),(87925,0x200901006),
(87935,0x200901006),(87945,0x200901006),(87955,0x200901006),(87965,0x200901006),
(87975,0x200901006),(87985,0x200901006),(87995,0x200901006),(88005,0x200901006),
(88015,0x200901006),(88025,0x200901006),(88035,0x200901006),(88045,0x200901006),
(88055,0x200901006),(88065,0x200901006),(88075,0x200901006),(88085,0x100901006)] = true := by
  decide +kernel

private def c6_201 : run g6 6 4096 256 cl6 88095 [
(88095,0x100901006),(88105,0x100901006),(88115,0x100901006),(88125,0x100901006),
(88135,0x100901006),(88145,0x100901006),(88155,0x100901006),(88165,0x100901006),
(88175,0x100901006),(88185,0x100901006),(88195,0x100901006),(88205,0x100901006),
(88215,0x100901006),(88225,0x100901006),(88235,0x100901006),(88245,0x100901006),
(88255,0x100901006),(88265,0x100901006),(88275,0x100901006),(88285,0x100901006),
(88295,0x100901006),(88305,0x100901006),(88315,0x100901006),(88325,0x100901006),
(88335,0x100901006),(88345,0x100901006),(88355,0x100901006),(88365,0x100901006),
(88375,0x100901006),(88385,0x100901006),(88395,0x100901006),(88405,0x100901006),
(88415,0x100901006),(88425,0x100901006),(88435,0x100901006),(88445,0x100901006),
(88455,0x100901006),(88465,0x100901006),(88475,0x100901006),(88485,0x100901006),
(88495,0x100901006),(88505,0x100901006),(88515,0x100901006),(88525,0x100901006),
(88535,0x100901006),(88545,0x100901006),(88555,0x100901006),(88565,0x100901006),
(88575,0x100901006),(88585,0x100901006),(88595,0x100901006),(88605,0x100901006),
(88615,0x100901006),(88625,0x100901006),(88635,0x100901006),(88645,0x100901006),
(88655,0x100901006),(88665,0x100901006),(88675,0x100901006),(88685,0x100901006),
(88695,0x100901006),(88705,0x100901006),(88715,0x100901006),(88725,0x100901006)] = true := by
  decide +kernel

private def c6_202 : run g6 6 4096 256 cl6 88735 [
(88735,0x100901006),(88745,0x100901006),(88755,0x100901006),(88765,0x100901006),
(88775,0x100901006),(88785,0x100901006),(88795,0x100901006),(88805,0x100901006),
(88815,0x100901006),(88825,0x100901006),(88835,0x100901006),(88845,0x100901006),
(88855,0x100901006),(88865,0x100901006),(88875,0x100901006),(88885,0x100901006),
(88895,0x100901006),(88905,0x200801006),(88915,0x200802005),(88925,0x200802005),
(88935,0x200802005),(88945,0x200802005),(88955,0x200802005),(88965,0x200802005),
(88975,0x200802005),(88985,0x200802005),(88995,0x200802005),(89005,0x200802005),
(89015,0x200802005),(89025,0x200802005),(89035,0x200802005),(89045,0x200802005),
(89055,0x200802005),(89065,0x200802005),(89075,0x200802005),(89085,0x200802005),
(89095,0x200802005),(89105,0x200802005),(89115,0x200802005),(89125,0x200802005),
(89135,0x200802005),(89145,0x200802005),(89155,0x200802005),(89165,0x200802005),
(89175,0x200802005),(89185,0x200802005),(89195,0x200802005),(89205,0x200802005),
(89215,0x200802005),(89225,0x200802005),(89235,0x200802005),(89245,0x200802005),
(89255,0x200802005),(89265,0x200802005),(89275,0x200802005),(89285,0x200802005),
(89295,0x200802005),(89305,0x200802005),(89315,0x200802005),(89325,0x200802005),
(89335,0x200802005),(89345,0x200802005),(89355,0x200802005),(89365,0x200802005)] = true := by
  decide +kernel

private def c6_203 : run g6 6 4096 256 cl6 89375 [
(89375,0x200802005),(89385,0x200802005),(89395,0x200802005),(89405,0x200802005),
(89415,0x200802005),(89425,0x200802005),(89435,0x200802005),(89445,0x200802005),
(89455,0x200802005),(89465,0x200802005),(89475,0x200802005),(89485,0x200802005),
(89495,0x200802005),(89505,0x200802005),(89515,0x200802005),(89525,0x200802005),
(89535,0x200802005),(89545,0x200802005),(89555,0x200802005),(89565,0x200802005),
(89575,0x200802005),(89585,0x200802005),(89595,0x200802005),(89605,0x200802005),
(89615,0x200802005),(89625,0x200802005),(89635,0x200802005),(89645,0x200802005),
(89655,0x200802005),(89665,0x200802005),(89675,0x200802005),(89685,0x200802005),
(89695,0x200802005),(89705,0x200802005),(89715,0x200802005),(89725,0x200802005),
(89735,0x200802005),(89745,0x200802005),(89755,0x200802005),(89765,0x200802005),
(89775,0x200802005),(89785,0x100802005),(89795,0x100802005),(89805,0x100802005),
(89815,0x100802005),(89825,0x100802005),(89835,0x100802005),(89845,0x100802005),
(89855,0x100802005),(89865,0x100802005),(89875,0x100802005),(89885,0x100802005),
(89895,0x100802005),(89905,0x100802005),(89915,0x100802005),(89925,0x100802005),
(89935,0x100802005),(89945,0x100802005),(89955,0x100802005),(89965,0x100802005),
(89975,0x100802005),(89985,0x100802005),(89995,0x100802005),(90005,0x100802005)] = true := by
  decide +kernel

private def c6_204 : run g6 6 4096 256 cl6 90015 [
(90015,0x100802005),(90025,0x100802005),(90035,0x100802005),(90045,0x100802005),
(90055,0x100802005),(90065,0x100802005),(90075,0x100802005),(90085,0x100802005),
(90095,0x100802005),(90105,0x100802005),(90115,0x100802005),(90125,0x100802005),
(90135,0x100802005),(90145,0x100801005),(90155,0x100801005),(90165,0x100801005),
(90175,0x100801005),(90185,0x100801005),(90195,0x100801005),(90205,0x100801005),
(90215,0x100801005),(90225,0x100801005),(90235,0x100801005),(90245,0x100801005),
(90255,0x100801005),(90265,0x100801005),(90275,0x100801005),(90285,0x100801005),
(90295,0x100801005),(90305,0x100801005),(90315,0x100801005),(90325,0x100801005),
(90335,0x100801005),(90345,0x100801005),(90355,0x100801005),(90365,0x100801005),
(90375,0x100801005),(90385,0x100801005),(90395,0x100801005),(90405,0x100801005),
(90415,0x100801005),(90425,0x100801005),(90435,0x100801005),(90445,0x100801005),
(90455,0x100801005),(90465,0x100801005),(90475,0x100801005),(90485,0x100801005),
(90495,0x100801005),(90505,0x100801005),(90515,0x100801005),(90525,0x100801005),
(90535,0x100801005),(90545,0x100801005),(90555,0x100801005),(90565,0x100801005),
(90575,0x100801005),(90585,0x100801005),(90595,0x100801005),(90605,0x100801005),
(90615,0x100801005),(90625,0x100801005),(90635,0x100801005),(90645,0x100801005)] = true := by
  decide +kernel

private def c6_205 : run g6 6 4096 256 cl6 90655 [
(90655,0x100801005),(90665,0x100801005),(90675,0x100801005),(90685,0x100801005),
(90695,0x100801005),(90705,0x100801005),(90715,0x100801005),(90725,0x100801005),
(90735,0x100801005),(90745,0x100801005),(90755,0x100801005),(90765,0x100801005),
(90775,0x100801005),(90785,0x100801005),(90795,0x100801005),(90805,0x100801005),
(90815,0x100801005),(90825,0x100801005),(90835,0x100801005),(90845,0x100801005),
(90855,0x100801005),(90865,0x100801005),(90875,0x100801005),(90885,0x100801005),
(90895,0x100801005),(90905,0x100801005),(90915,0x100801005),(90925,0x100801005),
(90935,0x100801005),(90945,0x100801005),(90955,0x100801005),(90965,0x100801005),
(90975,0x100801005),(90985,0x100801005),(90995,0x100801005),(91005,0x100801005),
(91015,0x100801005),(91025,0x200701005),(91035,0x200701005),(91045,0x200701005),
(91055,0x200701005),(91065,0x200701005),(91075,0x200701005),(91085,0x200701005),
(91095,0x200701005),(91105,0x200701005),(91115,0x200701005),(91125,0x200701005),
(91135,0x200701005),(91145,0x200701005),(91155,0x200701005),(91165,0x200701005),
(91175,0x200701005),(91185,0x200701005),(91195,0x200701005),(91205,0x200701005),
(91215,0x200701005),(91225,0x200701005),(91235,0x200701005),(91245,0x200701005),
(91255,0x200701005),(91265,0x200701005),(91275,0x200701005),(91285,0x200701005)] = true := by
  decide +kernel

private def c6_206 : run g6 6 4096 256 cl6 91295 [
(91295,0x200701005),(91305,0x200701005),(91315,0x200701005),(91325,0x200701005),
(91335,0x200701005),(91345,0x200701005),(91355,0x200701005),(91365,0x200701005),
(91375,0x200701005),(91385,0x200701005),(91395,0x200701005),(91405,0x200701005),
(91415,0x200701005),(91425,0x200701005),(91435,0x200701005),(91445,0x200701005),
(91455,0x200701005),(91465,0x200701005),(91475,0x200701005),(91485,0x200701005),
(91495,0x200701005),(91505,0x200701005),(91515,0x200701005),(91525,0x200701005),
(91535,0x200701005),(91545,0x200701005),(91555,0x200701005),(91565,0x200701005),
(91575,0x200701005),(91585,0x200701005),(91595,0x200701005),(91605,0x200701005),
(91615,0x200701005),(91625,0x200701005),(91635,0x200701005),(91645,0x200701005),
(91655,0x200701005),(91665,0x200701005),(91675,0x200701005),(91685,0x200701005),
(91695,0x100701005),(91705,0x100701005),(91715,0x100701005),(91725,0x100701005),
(91735,0x100701005),(91745,0x100701005),(91755,0x100701005),(91765,0x100701005),
(91775,0x100701005),(91785,0x100701005),(91795,0x100701005),(91805,0x100701005),
(91815,0x100701005),(91825,0x100701005),(91835,0x100701005),(91845,0x100701005),
(91855,0x100701005),(91865,0x100701005),(91875,0x100701005),(91885,0x100701005),
(91895,0x100701005),(91905,0x100701005),(91915,0x100701005),(91925,0x100701005)] = true := by
  decide +kernel

private def c6_207 : run g6 6 4096 256 cl6 91935 [
(91935,0x100701005),(91945,0x100701005),(91955,0x100701005),(91965,0x100701005),
(91975,0x100701005),(91985,0x100701005),(91995,0x100701005),(92005,0x100701005),
(92015,0x100701005),(92025,0x100701005),(92035,0x100701005),(92045,0x100701005),
(92055,0x100701005),(92065,0x100701005),(92075,0x100701005),(92085,0x100701005),
(92095,0x100701005),(92105,0x100701005),(92115,0x100701005),(92125,0x100701005),
(92135,0x100701005),(92145,0x100701005),(92155,0x100701005),(92165,0x100701005),
(92175,0x100701005),(92185,0x100701005),(92195,0x100701005),(92205,0x100701005),
(92215,0x100702004),(92225,0x100702004),(92235,0x100702004),(92245,0x100702004),
(92255,0x100702004),(92265,0x100702004),(92275,0x100702004),(92285,0x100702004),
(92295,0x100702004),(92305,0x100702004),(92315,0x100702004),(92325,0x100702004),
(92335,0x100702004),(92345,0x100702004),(92355,0x100702004),(92365,0x100702004),
(92375,0x100702004),(92385,0x100702004),(92395,0x100702004),(92405,0x100702004),
(92415,0x100702004),(92425,0x100702004),(92435,0x100702004),(92445,0x100702004),
(92455,0x100702004),(92465,0x100702004),(92475,0x100702004),(92485,0x100702004),
(92495,0x100702004),(92505,0x100702004),(92515,0x100702004),(92525,0x100702004),
(92535,0x100702004),(92545,0x100702004),(92555,0x100702004),(92565,0x100702004)] = true := by
  decide +kernel

private def c6_208 : run g6 6 4096 256 cl6 92575 [
(92575,0x100702004),(92585,0x100702004),(92595,0x100702004),(92605,0x100702004),
(92615,0x100702004),(92625,0x100702004),(92635,0x100702004),(92645,0x100702004),
(92655,0x100702004),(92665,0x100702004),(92675,0x100702004),(92685,0x100702004),
(92695,0x100702004),(92705,0x100702004),(92715,0x100702004),(92725,0x100702004),
(92735,0x100702004),(92745,0x100702004),(92755,0x100702004),(92765,0x100702004),
(92775,0x100702004),(92785,0x100702004),(92795,0x100702004),(92805,0x100702004),
(92815,0x100702004),(92825,0x100702004),(92835,0x100702004),(92845,0x100702004),
(92855,0x100702004),(92865,0x100702004),(92875,0x100702004),(92885,0x100702004),
(92895,0x100702004),(92905,0x100702004),(92915,0x100702004),(92925,0x100702004),
(92935,0x100702004),(92945,0x100702004),(92955,0x100702004),(92965,0x100701004),
(92975,0x100701004),(92985,0x100701004),(92995,0x100701004),(93005,0x100701004),
(93015,0x100701004),(93025,0x100701004),(93035,0x100701004),(93045,0x100701004),
(93055,0x100701004),(93065,0x100701004),(93075,0x100701004),(93085,0x100701004),
(93095,0x100701004),(93105,0x100701004),(93115,0x100701004),(93125,0x100701004),
(93135,0x100701004),(93145,0x100701004),(93155,0x100701004),(93165,0x100701004),
(93175,0x100701004),(93185,0x100701004),(93195,0x100701004),(93205,0x100701004)] = true := by
  decide +kernel

private def c6_209 : run g6 6 4096 256 cl6 93215 [
(93215,0x100701004),(93225,0x100701004),(93235,0x100701004),(93245,0x100701004),
(93255,0x100701004),(93265,0x100701004),(93275,0x100701004),(93285,0x100701004),
(93295,0x100701004),(93305,0x100701004),(93315,0x100701004),(93325,0x100701004),
(93335,0x100701004),(93345,0x100701004),(93355,0x100701004),(93365,0x100701004),
(93375,0x100701004),(93385,0x100701004),(93395,0x100701004),(93405,0x100701004),
(93415,0x100701004),(93425,0x100701004),(93435,0x100701004),(93445,0x100701004),
(93455,0x100701004),(93465,0x100701004),(93475,0x100701004),(93485,0x100701004),
(93495,0x200601004),(93505,0x200601004),(93515,0x200601004),(93525,0x200601004),
(93535,0x200601004),(93545,0x200601004),(93555,0x200601004),(93565,0x200601004),
(93575,0x200601004),(93585,0x200601004),(93595,0x200601004),(93605,0x200601004),
(93615,0x200601004),(93625,0x200601004),(93635,0x200601004),(93645,0x200601004),
(93655,0x200601004),(93665,0x200601004),(93675,0x200601004),(93685,0x200601004),
(93695,0x200601004),(93705,0x200601004),(93715,0x200601004),(93725,0x200601004),
(93735,0x200601004),(93745,0x200601004),(93755,0x200601004),(93765,0x200601004),
(93775,0x200601004),(93785,0x200601004),(93795,0x200601004),(93805,0x200601004),
(93815,0x200601004),(93825,0x200601004),(93835,0x200601004),(93845,0x200601004)] = true := by
  decide +kernel

private def c6_210 : run g6 6 4096 256 cl6 93855 [
(93855,0x200601004),(93865,0x200601004),(93875,0x100601004),(93885,0x100601004),
(93895,0x100601004),(93905,0x100601004),(93915,0x100601004),(93925,0x100601004),
(93935,0x100601004),(93945,0x100601004),(93955,0x100601004),(93965,0x100601004),
(93975,0x100601004),(93985,0x100601004),(93995,0x100601004),(94005,0x100601004),
(94015,0x100601004),(94025,0x100601004),(94035,0x100601004),(94045,0x100601004),
(94055,0x100601004),(94065,0x100601004),(94075,0x100601004),(94085,0x100601004),
(94095,0x100601004),(94105,0x100601004),(94115,0x100601004),(94125,0x100601004),
(94135,0x100601004),(94145,0x100601004),(94155,0x100601004),(94165,0x100601004),
(94175,0x100601004),(94185,0x100601004),(94195,0x100601004),(94205,0x100601004),
(94215,0x100601004),(94225,0x100601004),(94235,0x100601004),(94245,0x100601004),
(94255,0x100601004),(94265,0x100601004),(94275,0x100601004),(94285,0x100601004),
(94295,0x100601004),(94305,0x100601004),(94315,0x100601004),(94325,0x100601004),
(94335,0x100601004),(94345,0x100601004),(94355,0x100601004),(94365,0x100601004),
(94375,0x100601004),(94385,0x100601004),(94395,0x100601004),(94405,0x100601004),
(94415,0x100601004),(94425,0x100601004),(94435,0x100601004),(94445,0x100601004),
(94455,0x100601004),(94465,0x100601004),(94475,0x100601004),(94485,0x100601004)] = true := by
  decide +kernel

private def c6_211 : run g6 6 4096 256 cl6 94495 [
(94495,0x100601004),(94505,0x100601004),(94515,0x100601004),(94525,0x100601004),
(94535,0x100601004),(94545,0x100601004),(94555,0x100601004),(94565,0x100601004),
(94575,0x100601004),(94585,0x100601004),(94595,0x100601004),(94605,0x100601004),
(94615,0x100601004),(94625,0x100601004),(94635,0x100601004),(94645,0x100601004),
(94655,0x100601004),(94665,0x100601004),(94675,0x100601004),(94685,0x100601004),
(94695,0x100601004),(94705,0x100601004),(94715,0x100601004),(94725,0x100601004),
(94735,0x100601004),(94745,0x100601004),(94755,0x100601004),(94765,0x100601004),
(94775,0x100601004),(94785,0x100601004),(94795,0x100601004),(94805,0x100601004),
(94815,0x100601004),(94825,0x100601004),(94835,0x100601004),(94845,0x100601004),
(94855,0x100601004),(94865,0x100601004),(94875,0x100601004),(94885,0x100601004),
(94895,0x100601004),(94905,0x100601004),(94915,0x100601004),(94925,0x100601004),
(94935,0x100601004),(94945,0x100601004),(94955,0x100601004),(94965,0x100601004),
(94975,0x100601004),(94985,0x100601004),(94995,0x100601004),(95005,0x100601004),
(95015,0x100601004),(95025,0x100601004),(95035,0x100601004),(95045,0x100601004),
(95055,0x100601004),(95065,0x100601004),(95075,0x100601004),(95085,0x100601004),
(95095,0x100601004),(95105,0x100601004),(95115,0x100601004),(95125,0x100601004)] = true := by
  decide +kernel

private def c6_212 : run g6 6 4096 256 cl6 95135 [
(95135,0x100601004),(95145,0x100601004),(95155,0x100601004),(95165,0x100601004),
(95175,0x100601004),(95185,0x100601004),(95195,0x100601004),(95205,0x100601004),
(95215,0x100601004),(95225,0x100601004),(95235,0x100601004),(95245,0x100601004),
(95255,0x100601004),(95265,0x100601004),(95275,0x100601004),(95285,0x100601004),
(95295,0x100601004),(95305,0x100601004),(95315,0x100601004),(95325,0x100601004),
(95335,0x100601004),(95345,0x100601004),(95355,0x100601004),(95365,0x100601004),
(95375,0x100601004),(95385,0x100601004),(95395,0x100601004),(95405,0x100601004),
(95415,0x100601004),(95425,0x100601004),(95435,0x100601004),(95445,0x100601004),
(95455,0x100601004),(95465,0x100601004),(95475,0x100601004),(95485,0x100601004),
(95495,0x100601004),(95505,0x100601004),(95515,0x100601004),(95525,0x100601004),
(95535,0x100601004),(95545,0x100601004),(95555,0x100601004),(95565,0x100601004),
(95575,0x100601004),(95585,0x100601004),(95595,0x100601004),(95605,0x100601004),
(95615,0x100601004),(95625,0x100601004),(95635,0x100601004),(95645,0x100601004),
(95655,0x100601004),(95665,0x100601004),(95675,0x100601004),(95685,0x100601004),
(95695,0x100601004),(95705,0x100601004),(95715,0x100601004),(95725,0x100601004),
(95735,0x100601004),(95745,0x100601004),(95755,0x100601004),(95765,0x100601004)] = true := by
  decide +kernel

private def c6_213 : run g6 6 4096 256 cl6 95775 [
(95775,0x100601004),(95785,0x100601004),(95795,0x100601004),(95805,0x100601004),
(95815,0x100601004),(95825,0x100601004),(95835,0x100601004),(95845,0x100601004),
(95855,0x100601004),(95865,0x100601004),(95875,0x100601004),(95885,0x100601004),
(95895,0x100601004),(95905,0x100601004),(95915,0x100601004),(95925,0x100601004),
(95935,0x100601004),(95945,0x100601004),(95955,0x100601004),(95965,0x100601004),
(95975,0x100601004),(95985,0x100601004),(95995,0x100601004),(96005,0x100601004),
(96015,0x100601004),(96025,0x100601004),(96035,0x100601004),(96045,0x100601004),
(96055,0x100601004),(96065,0x100601004),(96075,0x100601004),(96085,0x100601004),
(96095,0x100601004),(96105,0x100601004),(96115,0x100601004),(96125,0x100601004),
(96135,0x100601004),(96145,0x100601004),(96155,0x100601004),(96165,0x100601004),
(96175,0x100601004),(96185,0x100601004),(96195,0x100601004),(96205,0x100601004),
(96215,0x100601004),(96225,0x100601004),(96235,0x100601004),(96245,0x100601004),
(96255,0x100601004),(96265,0x100601004),(96275,0x100601004),(96285,0x100601004),
(96295,0x100601004),(96305,0x100601004),(96315,0x100601004),(96325,0x100601004),
(96335,0x100601004),(96345,0x100601004),(96355,0x100601004),(96365,0x100601004),
(96375,0x100601004),(96385,0x100601004),(96395,0x100601004),(96405,0x100601004)] = true := by
  decide +kernel

private def c6_214 : run g6 6 4096 256 cl6 96415 [
(96415,0x100601004),(96425,0x100501003),(96435,0x100501003),(96445,0x100501003),
(96455,0x100501003),(96465,0x100501003),(96475,0x100501003),(96485,0x100501003),
(96495,0x100501003),(96505,0x100501003),(96515,0x100501003),(96525,0x100501003),
(96535,0x100501003),(96545,0x100501003),(96555,0x100501003),(96565,0x100501003),
(96575,0x100501003),(96585,0x100501003),(96595,0x100501003),(96605,0x100501003),
(96615,0x100501003),(96625,0x100501003),(96635,0x100501003),(96645,0x100501003),
(96655,0x100501003),(96665,0x100501003),(96675,0x100501003),(96685,0x100501003),
(96695,0x100501003),(96705,0x100501003),(96715,0x100501003),(96725,0x100501003),
(96735,0x100501003),(96745,0x100501003),(96755,0x100501003),(96765,0x100501003),
(96775,0x100501003),(96785,0x100501003),(96795,0x100501003),(96805,0x100501003),
(96815,0x100501003),(96825,0x100501003),(96835,0x100501003),(96845,0x100501003),
(96855,0x100501003),(96865,0x100501003),(96875,0x100501003),(96885,0x100501003),
(96895,0x100501003),(96905,0x100501003),(96915,0x100501003),(96925,0x100501003),
(96935,0x100501003),(96945,0x100501003),(96955,0x100501003),(96965,0x100501003),
(96975,0x100501003),(96985,0x100501003),(96995,0x100501003),(97005,0x100501003),
(97015,0x100501003),(97025,0x100501003),(97035,0x100501003),(97045,0x100501003)] = true := by
  decide +kernel

private def c6_215 : run g6 6 4096 256 cl6 97055 [
(97055,0x100501003),(97065,0x100501003),(97075,0x100501003),(97085,0x100501003),
(97095,0x100501003),(97105,0x100501003),(97115,0x100501003),(97125,0x100501003),
(97135,0x100501003),(97145,0x100501003),(97155,0x100501003),(97165,0x100501003),
(97175,0x100501003),(97185,0x100501003),(97195,0x100501003),(97205,0x100501003),
(97215,0x100501003),(97225,0x100501003),(97235,0x100501003),(97245,0x100501003),
(97255,0x100501003),(97265,0x100501003),(97275,0x100501003),(97285,0x100501003),
(97295,0x100501003),(97305,0x100501003),(97315,0x100501003),(97325,0x100501003),
(97335,0x100501003),(97345,0x100501003),(97355,0x100501003),(97365,0x100501003),
(97375,0x100501003),(97385,0x100501003),(97395,0x100501003),(97405,0x100501003),
(97415,0x100501003),(97425,0x100501003),(97435,0x100501003),(97445,0x100501003),
(97455,0x100501003),(97465,0x100501003),(97475,0x100501003),(97485,0x100501003),
(97495,0x100501003),(97505,0x100501003),(97515,0x100501003),(97525,0x100501003),
(97535,0x100501003),(97545,0x100501003),(97555,0x100501003),(97565,0x100501003),
(97575,0x100501003),(97585,0x100501003),(97595,0x100501003),(97605,0x100501003),
(97615,0x100501003),(97625,0x100501003),(97635,0x100501003),(97645,0x100501003),
(97655,0x100501003),(97665,0x100501003),(97675,0x100501003),(97685,0x100501003)] = true := by
  decide +kernel

private def c6_216 : run g6 6 4096 256 cl6 97695 [
(97695,0x100501003),(97705,0x100501003),(97715,0x100501003),(97725,0x100501003),
(97735,0x100501003),(97745,0x100501003),(97755,0x100501003),(97765,0x100501003),
(97775,0x100501003),(97785,0x100501003),(97795,0x100501003),(97805,0x100501003),
(97815,0x100501003),(97825,0x100501003),(97835,0x100501003),(97845,0x100501003),
(97855,0x100501003),(97865,0x100501003),(97875,0x100501003),(97885,0x100501003),
(97895,0x100501003),(97905,0x100501003),(97915,0x100501003),(97925,0x100501003),
(97935,0x100501003),(97945,0x100501003),(97955,0x100501003),(97965,0x100501003),
(97975,0x100501003),(97985,0x100501003),(97995,0x100501003),(98005,0x100501003),
(98015,0x100501003),(98025,0x100501003),(98035,0x100501003),(98045,0x100501003),
(98055,0x100501003),(98065,0x100501003),(98075,0x100501003),(98085,0x100501003),
(98095,0x100501003),(98105,0x100501003),(98115,0x100501003),(98125,0x100501003),
(98135,0x100501003),(98145,0x100501003),(98155,0x100501003),(98165,0x100501003),
(98175,0x100501003),(98185,0x100501003),(98195,0x100501003),(98205,0x100501003),
(98215,0x100501003),(98225,0x100501003),(98235,0x100501003),(98245,0x100501003),
(98255,0x100501003),(98265,0x100501003),(98275,0x100501003),(98285,0x100501003),
(98295,0x100501003),(98305,0x100501003),(98315,0x100501003),(98325,0x100501003)] = true := by
  decide +kernel

private def c6_217 : run g6 6 4096 256 cl6 98335 [
(98335,0x100501003),(98345,0x100501003),(98355,0x100501003),(98365,0x100501003),
(98375,0x100501003),(98385,0x100501003),(98395,0x100501003),(98405,0x100501003),
(98415,0x100501003),(98425,0x100501003),(98435,0x100501003),(98445,0x100501003),
(98455,0x100501003),(98465,0x100501003),(98475,0x100501003),(98485,0x100501003),
(98495,0x100501003),(98505,0x100501003),(98515,0x100501003),(98525,0x100501003),
(98535,0x100501003),(98545,0x100501003),(98555,0x100501003),(98565,0x100501003),
(98575,0x100501003),(98585,0x100501003),(98595,0x100501003),(98605,0x100501003),
(98615,0x100501003),(98625,0x100501003),(98635,0x100501003),(98645,0x100501003),
(98655,0x100501003),(98665,0x100501003),(98675,0x100501003),(98685,0x100501003),
(98695,0x100501003),(98705,0x100501003),(98715,0x100501003),(98725,0x100501003),
(98735,0x100501003),(98745,0x100501003),(98755,0x100501003),(98765,0x100501003),
(98775,0x100501003),(98785,0x100501003),(98795,0x100501003),(98805,0x100501003),
(98815,0x100501003),(98825,0x100501003),(98835,0x100501003),(98845,0x100501003),
(98855,0x100501003),(98865,0x100501003),(98875,0x100501003),(98885,0x100501003),
(98895,0x100501003),(98905,0x100501003),(98915,0x100501003),(98925,0x100501003),
(98935,0x100501003),(98945,0x100501003),(98955,0x100501003),(98965,0x100501003)] = true := by
  decide +kernel

private def c6_218 : run g6 6 4096 256 cl6 98975 [
(98975,0x100501003),(98985,0x100501003),(98995,0x100501003),(99005,0x100501003),
(99015,0x100501003),(99025,0x100501003),(99035,0x100501003),(99045,0x100501003),
(99055,0x100501003),(99065,0x100501003),(99075,0x100501003),(99085,0x100501003),
(99095,0x100501003),(99105,0x100501003),(99115,0x100501003),(99125,0x100501003),
(99135,0x100501003),(99145,0x100501003),(99155,0x100501003),(99165,0x100501003),
(99175,0x100501003),(99185,0x100501003),(99195,0x100501003),(99205,0x100501003),
(99215,0x100501003),(99225,0x100501003),(99235,0x100501003),(99245,0x100501003),
(99255,0x100501003),(99265,0x100501003),(99275,0x100501003),(99285,0x100501003),
(99295,0x100501003),(99305,0x100501003),(99315,0x100501003),(99325,0x100501003),
(99335,0x100501003),(99345,0x100501003),(99355,0x100501003),(99365,0x100501003),
(99375,0x100501003),(99385,0x100501003),(99395,0x100501003),(99405,0x100501003),
(99415,0x100501003),(99425,0x100501003),(99435,0x100501003),(99445,0x501003),
(99455,0x501003),(99465,0x501003),(99475,0x501003),(99485,0x501003),
(99495,0x501003),(99505,0x501003),(99515,0x501003),(99525,0x501003),
(99535,0x501003),(99545,0x501003),(99555,0x501003),(99565,0x501003),
(99575,0x501003),(99585,0x501003),(99595,0x501003),(99605,0x501003)] = true := by
  decide +kernel

private def c6_219 : run g6 6 4096 256 cl6 99615 [
(99615,0x501003),(99625,0x501003),(99635,0x501003),(99645,0x501003),
(99655,0x501003),(99665,0x501003),(99675,0x501003),(99685,0x501003),
(99695,0x501003),(99705,0x501003),(99715,0x501003),(99725,0x501003),
(99735,0x501003),(99745,0x501003),(99755,0x501003),(99765,0x501003),
(99775,0x501003),(99785,0x501003),(99795,0x501003),(99805,0x501003),
(99815,0x501003),(99825,0x501003),(99835,0x501003),(99845,0x501003),
(99855,0x501003),(99865,0x501003),(99875,0x501003),(99885,0x501003),
(99895,0x501003),(99905,0x501003),(99915,0x501003),(99925,0x501003),
(99935,0x501003),(99945,0x501003),(99955,0x501003),(99965,0x501003),
(99975,0x501003),(99985,0x501003),(99995,0x501003),(100005,0x100401003),
(100015,0x100401003),(100025,0x100401003),(100035,0x100401003),(100045,0x100401003),
(100055,0x100401003),(100065,0x100401003),(100075,0x100401003),(100085,0x100401003),
(100095,0x100401003),(100105,0x100401003),(100115,0x100401003),(100125,0x100401003),
(100135,0x100401003),(100145,0x100401003),(100155,0x100401003),(100165,0x100401003),
(100175,0x100401003),(100185,0x100401003),(100195,0x100401003),(100205,0x100401003),
(100215,0x100401003),(100225,0x100401003),(100235,0x100401003),(100245,0x100401003)] = true := by
  decide +kernel

private def c6_220 : run g6 6 4096 256 cl6 100255 [
(100255,0x100401003),(100265,0x100401003),(100275,0x100401003),(100285,0x100401003),
(100295,0x100401003),(100305,0x100401003),(100315,0x100401003),(100325,0x100401003),
(100335,0x100401003),(100345,0x100401003),(100355,0x100401003),(100365,0x100401003),
(100375,0x100401003),(100385,0x100401003),(100395,0x100401003),(100405,0x100401003),
(100415,0x100401003),(100425,0x100401003),(100435,0x100401003),(100445,0x100401003),
(100455,0x100401003),(100465,0x100401003),(100475,0x100401003),(100485,0x100401003),
(100495,0x100401003),(100505,0x100401003),(100515,0x100401003),(100525,0x100401003),
(100535,0x100401003),(100545,0x100401003),(100555,0x100401003),(100565,0x100401003),
(100575,0x100401003),(100585,0x100401003),(100595,0x100401003),(100605,0x100401003),
(100615,0x100401003),(100625,0x100401003),(100635,0x100401003),(100645,0x100401003),
(100655,0x100401003),(100665,0x100401003),(100675,0x100401003),(100685,0x100401003),
(100695,0x100401003),(100705,0x100401003),(100715,0x100401003),(100725,0x100401003),
(100735,0x100401003),(100745,0x100401003),(100755,0x100401003),(100765,0x100401003),
(100775,0x100401003),(100785,0x100401003),(100795,0x100401003),(100805,0x100401003),
(100815,0x100401003),(100825,0x100400003),(100835,0x100400003),(100845,0x100400003),
(100855,0x100400003),(100865,0x100400003),(100875,0x100400003),(100885,0x100400003)] = true := by
  decide +kernel

private def c6_221 : run g6 6 4096 256 cl6 100895 [
(100895,0x100400003),(100905,0x100400003),(100915,0x100400003),(100925,0x100400003),
(100935,0x100400003),(100945,0x100400003),(100955,0x100400003),(100965,0x100400003),
(100975,0x100400003),(100985,0x100400003),(100995,0x100400003),(101005,0x100400003),
(101015,0x100400003),(101025,0x100400003),(101035,0x100400003),(101045,0x100400003),
(101055,0x100400003),(101065,0x100400003),(101075,0x100400003),(101085,0x100400003),
(101095,0x100400003),(101105,0x100400003),(101115,0x100400003),(101125,0x100400003),
(101135,0x100400003),(101145,0x100400003),(101155,0x100400003),(101165,0x100400003),
(101175,0x100400003),(101185,0x100400003),(101195,0x100400003),(101205,0x100400003),
(101215,0x100400003),(101225,0x100400003),(101235,0x100400003),(101245,0x100400003),
(101255,0x100400003),(101265,0x100400003),(101275,0x100400003),(101285,0x100400003),
(101295,0x100400003),(101305,0x100400003),(101315,0x100400003),(101325,0x100400003),
(101335,0x100400003),(101345,0x100400003),(101355,0x100400003),(101365,0x100400003),
(101375,0x100400003),(101385,0x100400003),(101395,0x100400003),(101405,0x100400003),
(101415,0x100400003),(101425,0x100400003),(101435,0x100400003),(101445,0x100400003),
(101455,0x100400003),(101465,0x100400003),(101475,0x100400003),(101485,0x100400003),
(101495,0x100400003),(101505,0x100400003),(101515,0x100400003),(101525,0x100400003)] = true := by
  decide +kernel

private def c6_222 : run g6 6 4096 256 cl6 101535 [
(101535,0x100400003),(101545,0x100400003),(101555,0x100400003),(101565,0x100400003),
(101575,0x100400003),(101585,0x100400003),(101595,0x100400003),(101605,0x100400003),
(101615,0x100400003),(101625,0x100400003),(101635,0x100400003),(101645,0x100400003),
(101655,0x100400003),(101665,0x100400003),(101675,0x100400003),(101685,0x100400003),
(101695,0x100400003),(101705,0x100400003),(101715,0x100400003),(101725,0x100400003),
(101735,0x100400003),(101745,0x100400003),(101755,0x100400003),(101765,0x100400003),
(101775,0x100400003),(101785,0x100400003),(101795,0x100400003),(101805,0x100400003),
(101815,0x100400003),(101825,0x100400003),(101835,0x100400003),(101845,0x100400003),
(101855,0x100400003),(101865,0x100400003),(101875,0x100400003),(101885,0x100400003),
(101895,0x100400003),(101905,0x100400003),(101915,0x100400003),(101925,0x100400003),
(101935,0x100400003),(101945,0x100400003),(101955,0x100400003),(101965,0x100400003),
(101975,0x100400003),(101985,0x100400003),(101995,0x100400003),(102005,0x100400003),
(102015,0x100400003),(102025,0x100400003),(102035,0x100400003),(102045,0x100400003),
(102055,0x100400003),(102065,0x100400003),(102075,0x100400003),(102085,0x100400003),
(102095,0x100400003),(102105,0x100400003),(102115,0x100400003),(102125,0x100400003),
(102135,0x100401002),(102145,0x100401002),(102155,0x100401002),(102165,0x100401002)] = true := by
  decide +kernel

private def c6_223 : run g6 6 4096 256 cl6 102175 [
(102175,0x100401002),(102185,0x100401002),(102195,0x100401002),(102205,0x100401002),
(102215,0x100401002),(102225,0x100401002),(102235,0x100401002),(102245,0x100401002),
(102255,0x100401002),(102265,0x100401002),(102275,0x100401002),(102285,0x100401002),
(102295,0x100401002),(102305,0x100401002),(102315,0x100401002),(102325,0x100401002),
(102335,0x100401002),(102345,0x100401002),(102355,0x100401002),(102365,0x100401002),
(102375,0x100401002),(102385,0x100401002),(102395,0x100401002),(102405,0x100401002),
(102415,0x100401002),(102425,0x100401002),(102435,0x100401002),(102445,0x100401002),
(102455,0x100401002),(102465,0x100401002),(102475,0x100401002),(102485,0x100401002),
(102495,0x100401002),(102505,0x100401002),(102515,0x100401002),(102525,0x100401002),
(102535,0x100401002),(102545,0x100401002),(102555,0x100401002),(102565,0x100401002),
(102575,0x100401002),(102585,0x100401002),(102595,0x100401002),(102605,0x100401002),
(102615,0x100401002),(102625,0x100401002),(102635,0x100401002),(102645,0x100401002),
(102655,0x100401002),(102665,0x100401002),(102675,0x100401002),(102685,0x100401002),
(102695,0x100401002),(102705,0x100401002),(102715,0x100401002),(102725,0x100401002),
(102735,0x100401002),(102745,0x100401002),(102755,0x100401002),(102765,0x100401002),
(102775,0x100401002),(102785,0x100401002),(102795,0x100401002),(102805,0x100401002)] = true := by
  decide +kernel

private def c6_224 : run g6 6 4096 256 cl6 102815 [
(102815,0x100401002),(102825,0x100401002),(102835,0x100401002),(102845,0x100401002),
(102855,0x100401002),(102865,0x100401002),(102875,0x100401002),(102885,0x100401002),
(102895,0x100401002),(102905,0x100401002),(102915,0x100401002),(102925,0x100401002),
(102935,0x100401002),(102945,0x100401002),(102955,0x100401002),(102965,0x100401002),
(102975,0x100401002),(102985,0x100401002),(102995,0x100401002),(103005,0x100401002),
(103015,0x100401002),(103025,0x100401002),(103035,0x100401002),(103045,0x100401002),
(103055,0x100401002),(103065,0x100401002),(103075,0x100401002),(103085,0x100401002),
(103095,0x100401002),(103105,0x100401002),(103115,0x100401002),(103125,0x100401002),
(103135,0x401002),(103145,0x401002),(103155,0x401002),(103165,0x401002),
(103175,0x401002),(103185,0x401002),(103195,0x401002),(103205,0x401002),
(103215,0x401002),(103225,0x401002),(103235,0x401002),(103245,0x401002),
(103255,0x401002),(103265,0x401002),(103275,0x401002),(103285,0x401002),
(103295,0x401002),(103305,0x401002),(103315,0x401002),(103325,0x401002),
(103335,0x401002),(103345,0x401002),(103355,0x401002),(103365,0x401002),
(103375,0x401002),(103385,0x401002),(103395,0x401002),(103405,0x401002),
(103415,0x401002),(103425,0x401002),(103435,0x401002),(103445,0x401002)] = true := by
  decide +kernel

private def c6_225 : run g6 6 4096 256 cl6 103455 [
(103455,0x401002),(103465,0x401002),(103475,0x401002),(103485,0x401002),
(103495,0x401002),(103505,0x401002),(103515,0x401002),(103525,0x401002),
(103535,0x401002),(103545,0x401002),(103555,0x401002),(103565,0x401002),
(103575,0x401002),(103585,0x401002),(103595,0x401002),(103605,0x401002),
(103615,0x401002),(103625,0x401002),(103635,0x401002),(103645,0x401002),
(103655,0x401002),(103665,0x401002),(103675,0x401002),(103685,0x401002),
(103695,0x401002),(103705,0x401002),(103715,0x401002),(103725,0x401002),
(103735,0x401002),(103745,0x401002),(103755,0x401002),(103765,0x401002),
(103775,0x401002),(103785,0x401002),(103795,0x401002),(103805,0x401002),
(103815,0x401002),(103825,0x401002),(103835,0x401002),(103845,0x401002),
(103855,0x401002),(103865,0x401002),(103875,0x401002),(103885,0x401002),
(103895,0x401002),(103905,0x401002),(103915,0x401002),(103925,0x401002),
(103935,0x401002),(103945,0x401002),(103955,0x401002),(103965,0x401002),
(103975,0x401002),(103985,0x401002),(103995,0x401002),(104005,0x401002),
(104015,0x401002),(104025,0x401002),(104035,0x401002),(104045,0x401002),
(104055,0x401002),(104065,0x401002),(104075,0x401002),(104085,0x401002)] = true := by
  decide +kernel

private def c6_226 : run g6 6 4096 256 cl6 104095 [
(104095,0x401002),(104105,0x401002),(104115,0x401002),(104125,0x401002),
(104135,0x401002),(104145,0x401002),(104155,0x401002),(104165,0x401002),
(104175,0x401002),(104185,0x401002),(104195,0x401002),(104205,0x401002),
(104215,0x401002),(104225,0x401002),(104235,0x401002),(104245,0x401002),
(104255,0x401002),(104265,0x401002),(104275,0x401002),(104285,0x401002),
(104295,0x401002),(104305,0x401002),(104315,0x401002),(104325,0x401002),
(104335,0x401002),(104345,0x401002),(104355,0x401002),(104365,0x401002),
(104375,0x401002),(104385,0x401002),(104395,0x401002),(104405,0x401002),
(104415,0x401002),(104425,0x401002),(104435,0x401002),(104445,0x401002),
(104455,0x401002),(104465,0x401002),(104475,0x401002),(104485,0x401002),
(104495,0x401002),(104505,0x401002),(104515,0x401002),(104525,0x401002),
(104535,0x401002),(104545,0x401002),(104555,0x401002),(104565,0x100301002),
(104575,0x100301002),(104585,0x100301002),(104595,0x100301002),(104605,0x100301002),
(104615,0x100301002),(104625,0x100301002),(104635,0x100301002),(104645,0x100301002),
(104655,0x100301002),(104665,0x100301002),(104675,0x100301002),(104685,0x100301002),
(104695,0x100301002),(104705,0x100301002),(104715,0x100301002),(104725,0x100301002)] = true := by
  decide +kernel

private def c6_227 : run g6 6 4096 256 cl6 104735 [
(104735,0x100301002),(104745,0x100301002),(104755,0x100301002),(104765,0x100301002),
(104775,0x100301002),(104785,0x100301002),(104795,0x100301002),(104805,0x100301002),
(104815,0x100301002),(104825,0x100301002),(104835,0x100301002),(104845,0x100301002),
(104855,0x100301002),(104865,0x100301002),(104875,0x100301002),(104885,0x100301002),
(104895,0x100301002),(104905,0x100301002),(104915,0x100301002),(104925,0x100301002),
(104935,0x100301002),(104945,0x100301002),(104955,0x100301002),(104965,0x100301002),
(104975,0x100301002),(104985,0x100301002),(104995,0x100301002),(105005,0x100301002),
(105015,0x100301002),(105025,0x100301002),(105035,0x100301002),(105045,0x100301002),
(105055,0x100301002),(105065,0x100301002),(105075,0x100301002),(105085,0x100301002),
(105095,0x100301002),(105105,0x100301002),(105115,0x100301002),(105125,0x100301002),
(105135,0x100301002),(105145,0x100301002),(105155,0x100301002),(105165,0x100301002),
(105175,0x100301002),(105185,0x100301002),(105195,0x100301002),(105205,0x100301002),
(105215,0x100301002),(105225,0x100301002),(105235,0x100301002),(105245,0x100301002),
(105255,0x100301002),(105265,0x100301002),(105275,0x100301002),(105285,0x100301002),
(105295,0x100301002),(105305,0x100301002),(105315,0x100301002),(105325,0x100301002),
(105335,0x100301002),(105345,0x100301002),(105355,0x100301002),(105365,0x100301002)] = true := by
  decide +kernel

private def c6_228 : run g6 6 4096 256 cl6 105375 [
(105375,0x100301002),(105385,0x100301002),(105395,0x100301002),(105405,0x100301002),
(105415,0x100301002),(105425,0x100301002),(105435,0x100301002),(105445,0x100301002),
(105455,0x100301002),(105465,0x100301002),(105475,0x100301002),(105485,0x100301002),
(105495,0x100301002),(105505,0x100301002),(105515,0x100301002),(105525,0x100301002),
(105535,0x100301002),(105545,0x100301002),(105555,0x100301002),(105565,0x100301002),
(105575,0x100301002),(105585,0x100301002),(105595,0x100301002),(105605,0x100301002),
(105615,0x100301002),(105625,0x100301002),(105635,0x100301002),(105645,0x100301002),
(105655,0x100301002),(105665,0x100301002),(105675,0x100301002),(105685,0x100301002),
(105695,0x100301002),(105705,0x100301002),(105715,0x100301002),(105725,0x100301002),
(105735,0x100301002),(105745,0x100301002),(105755,0x100301002),(105765,0x100301002),
(105775,0x100301002),(105785,0x100301002),(105795,0x100301002),(105805,0x100301002),
(105815,0x100301002),(105825,0x100301002),(105835,0x100301002),(105845,0x100301002),
(105855,0x100301002),(105865,0x100301002),(105875,0x100301002),(105885,0x100301002),
(105895,0x100301002),(105905,0x100301002),(105915,0x100301002),(105925,0x100301002),
(105935,0x100301002),(105945,0x100301002),(105955,0x100301002),(105965,0x100301002),
(105975,0x100301002),(105985,0x100301002),(105995,0x100301002),(106005,0x100301002)] = true := by
  decide +kernel

private def c6_229 : run g6 6 4096 256 cl6 106015 [
(106015,0x100301002),(106025,0x100301002),(106035,0x100301002),(106045,0x100301002),
(106055,0x100301002),(106065,0x100301002),(106075,0x100301002),(106085,0x100301002),
(106095,0x100301002),(106105,0x100301002),(106115,0x100301002),(106125,0x100301002),
(106135,0x100301002),(106145,0x100301002),(106155,0x100301002),(106165,0x100301002),
(106175,0x100301002),(106185,0x100301002),(106195,0x100301002),(106205,0x100301002),
(106215,0x100301002),(106225,0x100301002),(106235,0x100301002),(106245,0x100301002),
(106255,0x100301002),(106265,0x100301002),(106275,0x100301002),(106285,0x100301002),
(106295,0x100301002),(106305,0x100301002),(106315,0x100301002),(106325,0x100301002),
(106335,0x100301002),(106345,0x100301002),(106355,0x100301002),(106365,0x100301002),
(106375,0x100301002),(106385,0x100301002),(106395,0x100301002),(106405,0x100301002),
(106415,0x100301002),(106425,0x100301002),(106435,0x100301002),(106445,0x100301002),
(106455,0x100301002),(106465,0x100301002),(106475,0x100301002),(106485,0x100301002),
(106495,0x100301002),(106505,0x100301002),(106515,0x100301002),(106525,0x100301002),
(106535,0x100301002),(106545,0x100301002),(106555,0x100301002),(106565,0x100301002),
(106575,0x100301002),(106585,0x100301002),(106595,0x100301002),(106605,0x100301002),
(106615,0x100301002),(106625,0x100301002),(106635,0x100301002),(106645,0x100301002)] = true := by
  decide +kernel

private def c6_230 : run g6 6 4096 256 cl6 106655 [
(106655,0x100301002),(106665,0x100301002),(106675,0x100301002),(106685,0x100301002),
(106695,0x100301002),(106705,0x100301002),(106715,0x100301002),(106725,0x100301002),
(106735,0x100301002),(106745,0x100301002),(106755,0x100301002),(106765,0x100301002),
(106775,0x100301002),(106785,0x100301002),(106795,0x100300002),(106805,0x100300002),
(106815,0x100300002),(106825,0x100300002),(106835,0x100300002),(106845,0x100300002),
(106855,0x100300002),(106865,0x100300002),(106875,0x100300002),(106885,0x100300002),
(106895,0x100300002),(106905,0x100300002),(106915,0x100300002),(106925,0x100300002),
(106935,0x100300002),(106945,0x100300002),(106955,0x100300002),(106965,0x100300002),
(106975,0x100300002),(106985,0x100300002),(106995,0x100300002),(107005,0x100300002),
(107015,0x100300002),(107025,0x100300002),(107035,0x100300002),(107045,0x100300002),
(107055,0x100300002),(107065,0x100300002),(107075,0x100300002),(107085,0x100300002),
(107095,0x100300002),(107105,0x100300002),(107115,0x100300002),(107125,0x100300002),
(107135,0x100300002),(107145,0x100300002),(107155,0x100300002),(107165,0x100300002),
(107175,0x100300002),(107185,0x100300002),(107195,0x100300002),(107205,0x100300002),
(107215,0x100300002),(107225,0x100300002),(107235,0x100300002),(107245,0x100300002),
(107255,0x100300002),(107265,0x100300002),(107275,0x100300002),(107285,0x100300002)] = true := by
  decide +kernel

private def c6_231 : run g6 6 4096 256 cl6 107295 [
(107295,0x100300002),(107305,0x100300002),(107315,0x100300002),(107325,0x100300002),
(107335,0x100300002),(107345,0x100300002),(107355,0x100300002),(107365,0x100300002),
(107375,0x100300002),(107385,0x100300002),(107395,0x100300002),(107405,0x100300002),
(107415,0x100300002),(107425,0x100300002),(107435,0x100300002),(107445,0x100300002),
(107455,0x100300002),(107465,0x100300002),(107475,0x100300002),(107485,0x100300002),
(107495,0x100300002),(107505,0x100300002),(107515,0x100300002),(107525,0x100300002),
(107535,0x100300002),(107545,0x100300002),(107555,0x100300002),(107565,0x100300002),
(107575,0x100300002),(107585,0x100300002),(107595,0x100300002),(107605,0x100300002),
(107615,0x100300002),(107625,0x100300002),(107635,0x100300002),(107645,0x100300002),
(107655,0x100300002),(107665,0x100300002),(107675,0x100300002),(107685,0x100300002),
(107695,0x100300002),(107705,0x100300002),(107715,0x100300002),(107725,0x100300002),
(107735,0x100300002),(107745,0x100300002),(107755,0x100300002),(107765,0x100300002),
(107775,0x100300002),(107785,0x100300002),(107795,0x100300002),(107805,0x100300002),
(107815,0x100300002),(107825,0x100300002),(107835,0x100300002),(107845,0x300002),
(107855,0x300002),(107865,0x300002),(107875,0x300002),(107885,0x300002),
(107895,0x300002),(107905,0x300002),(107915,0x300002),(107925,0x300002)] = true := by
  decide +kernel

private def c6_232 : run g6 6 4096 256 cl6 107935 [
(107935,0x300002),(107945,0x300002),(107955,0x300002),(107965,0x300002),
(107975,0x300002),(107985,0x300002),(107995,0x300002),(108005,0x300002),
(108015,0x300002),(108025,0x300002),(108035,0x300002),(108045,0x300002),
(108055,0x300002),(108065,0x300002),(108075,0x300002),(108085,0x300002),
(108095,0x300002),(108105,0x300002),(108115,0x300002),(108125,0x300002),
(108135,0x300002),(108145,0x300002),(108155,0x300002),(108165,0x300002),
(108175,0x300002),(108185,0x300002),(108195,0x300002),(108205,0x300002),
(108215,0x300002),(108225,0x300002),(108235,0x300002),(108245,0x300002),
(108255,0x300002),(108265,0x300002),(108275,0x300002),(108285,0x300002),
(108295,0x300002),(108305,0x300002),(108315,0x300002),(108325,0x300002),
(108335,0x300002),(108345,0x300002),(108355,0x300002),(108365,0x300002),
(108375,0x300002),(108385,0x300002),(108395,0x300002),(108405,0x300002),
(108415,0x300002),(108425,0x300002),(108435,0x300002),(108445,0x300002),
(108455,0x300002),(108465,0x300002),(108475,0x300002),(108485,0x300002),
(108495,0x300002),(108505,0x300002),(108515,0x300002),(108525,0x300002),
(108535,0x300002),(108545,0x300002),(108555,0x300002),(108565,0x300002)] = true := by
  decide +kernel

private def c6_233 : run g6 6 4096 256 cl6 108575 [
(108575,0x300002),(108585,0x300002),(108595,0x300002),(108605,0x300002),
(108615,0x300002),(108625,0x300002),(108635,0x300002),(108645,0x300002),
(108655,0x300002),(108665,0x300002),(108675,0x300002),(108685,0x300002),
(108695,0x300002),(108705,0x300002),(108715,0x300002),(108725,0x300002),
(108735,0x300002),(108745,0x300002),(108755,0x300002),(108765,0x300002),
(108775,0x300002),(108785,0x300002),(108795,0x300002),(108805,0x300002),
(108815,0x300002),(108825,0x300002),(108835,0x300002),(108845,0x300002),
(108855,0x300002),(108865,0x300002),(108875,0x300002),(108885,0x300002),
(108895,0x300002),(108905,0x300002),(108915,0x300002),(108925,0x300002),
(108935,0x300002),(108945,0x300002),(108955,0x300002),(108965,0x300002),
(108975,0x300002),(108985,0x300002),(108995,0x300002),(109005,0x300002),
(109015,0x300002),(109025,0x300002),(109035,0x300002),(109045,0x300002),
(109055,0x300002),(109065,0x300002),(109075,0x300002),(109085,0x300002),
(109095,0x300002),(109105,0x300002),(109115,0x300002),(109125,0x300002),
(109135,0x300002),(109145,0x300002),(109155,0x300002),(109165,0x300002),
(109175,0x300002),(109185,0x300002),(109195,0x300002),(109205,0x300002)] = true := by
  decide +kernel

private def c6_234 : run g6 6 4096 256 cl6 109215 [
(109215,0x300002),(109225,0x300002),(109235,0x300002),(109245,0x300002),
(109255,0x300002),(109265,0x300002),(109275,0x300002),(109285,0x300002),
(109295,0x300002),(109305,0x300002),(109315,0x300002),(109325,0x300002),
(109335,0x300002),(109345,0x300002),(109355,0x300002),(109365,0x300002),
(109375,0x300002),(109385,0x300002),(109395,0x300002),(109405,0x300002),
(109415,0x300002),(109425,0x300002),(109435,0x300002),(109445,0x300002),
(109455,0x300002),(109465,0x300002),(109475,0x300002),(109485,0x300002),
(109495,0x300002),(109505,0x300002),(109515,0x300002),(109525,0x300002),
(109535,0x300002),(109545,0x300002),(109555,0x300002),(109565,0x300002),
(109575,0x300002),(109585,0x300002),(109595,0x300002),(109605,0x300002),
(109615,0x300002),(109625,0x300002),(109635,0x300002),(109645,0x300002),
(109655,0x300002),(109665,0x300002),(109675,0x300002),(109685,0x300002),
(109695,0x300002),(109705,0x300002),(109715,0x300002),(109725,0x300002),
(109735,0x300002),(109745,0x300002),(109755,0x300002),(109765,0x300002),
(109775,0x300002),(109785,0x300002),(109795,0x300002),(109805,0x300002),
(109815,0x300002),(109825,0x300002),(109835,0x300002),(109845,0x300002)] = true := by
  decide +kernel

private def c6_235 : run g6 6 4096 256 cl6 109855 [
(109855,0x300002),(109865,0x300002),(109875,0x300002),(109885,0x300002),
(109895,0x300002),(109905,0x300002),(109915,0x300002),(109925,0x300002),
(109935,0x300002),(109945,0x300002),(109955,0x300002),(109965,0x300002),
(109975,0x300002),(109985,0x300002),(109995,0x300002),(110005,0x300002),
(110015,0x300002),(110025,0x300002),(110035,0x300002),(110045,0x300002),
(110055,0x300002),(110065,0x300002),(110075,0x300002),(110085,0x300002),
(110095,0x300002),(110105,0x300002),(110115,0x300002),(110125,0x300002),
(110135,0x300002),(110145,0x300002),(110155,0x300002),(110165,0x300002),
(110175,0x300002),(110185,0x300002),(110195,0x300002),(110205,0x300002),
(110215,0x300002),(110225,0x300002),(110235,0x300002),(110245,0x300002),
(110255,0x300002),(110265,0x300002),(110275,0x300002),(110285,0x300002),
(110295,0x300002),(110305,0x300002),(110315,0x300002),(110325,0x300002),
(110335,0x300002),(110345,0x300002),(110355,0x300002),(110365,0x300002),
(110375,0x300002),(110385,0x300002),(110395,0x300002),(110405,0x300002),
(110415,0x300002),(110425,0x300002),(110435,0x300002),(110445,0x300002),
(110455,0x300002),(110465,0x300002),(110475,0x300002),(110485,0x300002)] = true := by
  decide +kernel

private def c6_236 : run g6 6 4096 256 cl6 110495 [
(110495,0x300002),(110505,0x300002),(110515,0x300002),(110525,0x300002),
(110535,0x300002),(110545,0x300002),(110555,0x300002),(110565,0x300002),
(110575,0x300002),(110585,0x300002),(110595,0x300002),(110605,0x300002),
(110615,0x300002),(110625,0x300002),(110635,0x300002),(110645,0x300002),
(110655,0x300002),(110665,0x300002),(110675,0x300002),(110685,0x300002),
(110695,0x300002),(110705,0x300002),(110715,0x300002),(110725,0x300002),
(110735,0x300002),(110745,0x300002),(110755,0x300002),(110765,0x100201001),
(110775,0x100201001),(110785,0x100201001),(110795,0x100201001),(110805,0x100201001),
(110815,0x100201001),(110825,0x100201001),(110835,0x100201001),(110845,0x100201001),
(110855,0x100201001),(110865,0x100201001),(110875,0x100201001),(110885,0x100201001),
(110895,0x100201001),(110905,0x100201001),(110915,0x100201001),(110925,0x100201001),
(110935,0x100201001),(110945,0x100201001),(110955,0x100201001),(110965,0x100201001),
(110975,0x100201001),(110985,0x100201001),(110995,0x100201001),(111005,0x100201001),
(111015,0x100201001),(111025,0x100201001),(111035,0x100201001),(111045,0x100201001),
(111055,0x100201001),(111065,0x100201001),(111075,0x100201001),(111085,0x100201001),
(111095,0x100201001),(111105,0x100201001),(111115,0x100201001),(111125,0x100201001)] = true := by
  decide +kernel

private def c6_237 : run g6 6 4096 256 cl6 111135 [
(111135,0x100201001),(111145,0x100201001),(111155,0x100201001),(111165,0x100201001),
(111175,0x100201001),(111185,0x100201001),(111195,0x100201001),(111205,0x100201001),
(111215,0x100201001),(111225,0x100201001),(111235,0x100201001),(111245,0x100201001),
(111255,0x100201001),(111265,0x100201001),(111275,0x100201001),(111285,0x100201001),
(111295,0x100201001),(111305,0x100201001),(111315,0x100201001),(111325,0x100201001),
(111335,0x100201001),(111345,0x100201001),(111355,0x100201001),(111365,0x100201001),
(111375,0x100201001),(111385,0x100201001),(111395,0x100201001),(111405,0x100201001),
(111415,0x100201001),(111425,0x100201001),(111435,0x100201001),(111445,0x100201001),
(111455,0x100201001),(111465,0x100201001),(111475,0x100201001),(111485,0x100201001),
(111495,0x100201001),(111505,0x100201001),(111515,0x100201001),(111525,0x100201001),
(111535,0x100201001),(111545,0x100201001),(111555,0x100201001),(111565,0x100201001),
(111575,0x100201001),(111585,0x100201001),(111595,0x100201001),(111605,0x100201001),
(111615,0x100201001),(111625,0x100201001),(111635,0x100201001),(111645,0x100201001),
(111655,0x100201001),(111665,0x100201001),(111675,0x100201001),(111685,0x100201001),
(111695,0x100201001),(111705,0x100201001),(111715,0x100201001),(111725,0x100201001),
(111735,0x100201001),(111745,0x100201001),(111755,0x100201001),(111765,0x100201001)] = true := by
  decide +kernel

private def c6_238 : run g6 6 4096 256 cl6 111775 [
(111775,0x100201001),(111785,0x100201001),(111795,0x100201001),(111805,0x100201001),
(111815,0x100201001),(111825,0x100201001),(111835,0x100201001),(111845,0x100201001),
(111855,0x100201001),(111865,0x100201001),(111875,0x100201001),(111885,0x100201001),
(111895,0x100201001),(111905,0x100201001),(111915,0x100201001),(111925,0x100201001),
(111935,0x100201001),(111945,0x100201001),(111955,0x100201001),(111965,0x100201001),
(111975,0x100201001),(111985,0x100201001),(111995,0x100201001),(112005,0x100201001),
(112015,0x100201001),(112025,0x100201001),(112035,0x100201001),(112045,0x100201001),
(112055,0x100201001),(112065,0x100201001),(112075,0x100201001),(112085,0x100201001),
(112095,0x100201001),(112105,0x100201001),(112115,0x100201001),(112125,0x100201001),
(112135,0x100201001),(112145,0x100201001),(112155,0x100201001),(112165,0x100201001),
(112175,0x100201001),(112185,0x100201001),(112195,0x100201001),(112205,0x100201001),
(112215,0x100201001),(112225,0x100201001),(112235,0x100201001),(112245,0x100201001),
(112255,0x100201001),(112265,0x100201001),(112275,0x100201001),(112285,0x100201001),
(112295,0x100201001),(112305,0x100201001),(112315,0x100201001),(112325,0x100201001),
(112335,0x100201001),(112345,0x100201001),(112355,0x100201001),(112365,0x100201001),
(112375,0x100201001),(112385,0x100201001),(112395,0x100201001),(112405,0x100201001)] = true := by
  decide +kernel

private def c6_239 : run g6 6 4096 256 cl6 112415 [
(112415,0x100201001),(112425,0x100201001),(112435,0x100201001),(112445,0x100201001),
(112455,0x100201001),(112465,0x100201001),(112475,0x100201001),(112485,0x100201001),
(112495,0x100201001),(112505,0x100201001),(112515,0x100201001),(112525,0x100201001),
(112535,0x100201001),(112545,0x100201001),(112555,0x100201001),(112565,0x100201001),
(112575,0x100201001),(112585,0x100201001),(112595,0x100201001),(112605,0x100201001),
(112615,0x100201001),(112625,0x100201001),(112635,0x100201001),(112645,0x100201001),
(112655,0x100201001),(112665,0x100201001),(112675,0x100201001),(112685,0x100201001),
(112695,0x100201001),(112705,0x100201001),(112715,0x100201001),(112725,0x100201001),
(112735,0x100201001),(112745,0x100201001),(112755,0x100201001),(112765,0x100201001),
(112775,0x100201001),(112785,0x100201001),(112795,0x100201001),(112805,0x100201001),
(112815,0x100201001),(112825,0x100201001),(112835,0x100201001),(112845,0x100201001),
(112855,0x100201001),(112865,0x100201001),(112875,0x100201001),(112885,0x100201001),
(112895,0x100201001),(112905,0x100201001),(112915,0x100201001),(112925,0x100201001),
(112935,0x100201001),(112945,0x100201001),(112955,0x100201001),(112965,0x100201001),
(112975,0x100201001),(112985,0x100201001),(112995,0x100201001),(113005,0x100201001),
(113015,0x100201001),(113025,0x100201001),(113035,0x100201001),(113045,0x100201001)] = true := by
  decide +kernel

private def c6_240 : run g6 6 4096 256 cl6 113055 [
(113055,0x100201001),(113065,0x100201001),(113075,0x100201001),(113085,0x100201001),
(113095,0x100201001),(113105,0x100201001),(113115,0x100201001),(113125,0x100201001),
(113135,0x100201001),(113145,0x100201001),(113155,0x100201001),(113165,0x100201001),
(113175,0x100201001),(113185,0x100201001),(113195,0x100201001),(113205,0x100201001),
(113215,0x100201001),(113225,0x100201001),(113235,0x100201001),(113245,0x100201001),
(113255,0x100201001),(113265,0x100201001),(113275,0x100201001),(113285,0x100201001),
(113295,0x100201001),(113305,0x100201001),(113315,0x100201001),(113325,0x100201001),
(113335,0x100201001),(113345,0x100201001),(113355,0x100201001),(113365,0x100201001),
(113375,0x100201001),(113385,0x100201001),(113395,0x100201001),(113405,0x100201001),
(113415,0x100201001),(113425,0x100201001),(113435,0x100201001),(113445,0x100201001),
(113455,0x100201001),(113465,0x100201001),(113475,0x100201001),(113485,0x100201001),
(113495,0x100201001),(113505,0x100201001),(113515,0x100201001),(113525,0x100201001),
(113535,0x100201001),(113545,0x100201001),(113555,0x100201001),(113565,0x100201001),
(113575,0x100201001),(113585,0x100201001),(113595,0x100201001),(113605,0x100201001),
(113615,0x100201001),(113625,0x100201001),(113635,0x100201001),(113645,0x100201001),
(113655,0x100201001),(113665,0x100201001),(113675,0x100201001),(113685,0x100201001)] = true := by
  decide +kernel

private def c6_241 : run g6 6 4096 256 cl6 113695 [
(113695,0x100201001),(113705,0x100201001),(113715,0x100201001),(113725,0x100201001),
(113735,0x100201001),(113745,0x100201001),(113755,0x100201001),(113765,0x100201001),
(113775,0x100201001),(113785,0x100201001),(113795,0x100201001),(113805,0x100201001),
(113815,0x100201001),(113825,0x100201001),(113835,0x100201001),(113845,0x100201001),
(113855,0x100201001),(113865,0x100201001),(113875,0x100201001),(113885,0x100201001),
(113895,0x100201001),(113905,0x100201001),(113915,0x100201001),(113925,0x100201001),
(113935,0x100201001),(113945,0x100201001),(113955,0x100201001),(113965,0x100201001),
(113975,0x100201001),(113985,0x100201001),(113995,0x100201001),(114005,0x100201001),
(114015,0x100201001),(114025,0x100201001),(114035,0x100201001),(114045,0x100201001),
(114055,0x100201001),(114065,0x100201001),(114075,0x100201001),(114085,0x100201001),
(114095,0x100201001),(114105,0x100201001),(114115,0x100201001),(114125,0x100201001),
(114135,0x100201001),(114145,0x100201001),(114155,0x100201001),(114165,0x100201001),
(114175,0x100201001),(114185,0x100201001),(114195,0x100201001),(114205,0x100201001),
(114215,0x100201001),(114225,0x201001),(114235,0x201001),(114245,0x201001),
(114255,0x201001),(114265,0x201001),(114275,0x201001),(114285,0x201001),
(114295,0x201001),(114305,0x201001),(114315,0x201001),(114325,0x201001)] = true := by
  decide +kernel

private def c6_242 : run g6 6 4096 256 cl6 114335 [
(114335,0x201001),(114345,0x201001),(114355,0x201001),(114365,0x201001),
(114375,0x201001),(114385,0x201001),(114395,0x201001),(114405,0x201001),
(114415,0x201001),(114425,0x201001),(114435,0x201001),(114445,0x201001),
(114455,0x201001),(114465,0x201001),(114475,0x201001),(114485,0x201001),
(114495,0x201001),(114505,0x201001),(114515,0x201001),(114525,0x201001),
(114535,0x201001),(114545,0x201001),(114555,0x201001),(114565,0x201001),
(114575,0x201001),(114585,0x201001),(114595,0x201001),(114605,0x201001),
(114615,0x201001),(114625,0x201001),(114635,0x201001),(114645,0x201001),
(114655,0x201001),(114665,0x201001),(114675,0x201001),(114685,0x201001),
(114695,0x201001),(114705,0x201001),(114715,0x201001),(114725,0x201001),
(114735,0x201001),(114745,0x201001),(114755,0x201001),(114765,0x201001),
(114775,0x201001),(114785,0x201001),(114795,0x201001),(114805,0x201001),
(114815,0x201001),(114825,0x201001),(114835,0x201001),(114845,0x201001),
(114855,0x201001),(114865,0x201001),(114875,0x201001),(114885,0x201001),
(114895,0x201001),(114905,0x201001),(114915,0x201001),(114925,0x201001),
(114935,0x201001),(114945,0x201001),(114955,0x201001),(114965,0x201001)] = true := by
  decide +kernel

private def c6_243 : run g6 6 4096 256 cl6 114975 [
(114975,0x201001),(114985,0x201001),(114995,0x201001),(115005,0x201001),
(115015,0x201001),(115025,0x201001),(115035,0x201001),(115045,0x201001),
(115055,0x201001),(115065,0x201001),(115075,0x201001),(115085,0x201001),
(115095,0x201001),(115105,0x201001),(115115,0x201001),(115125,0x201001),
(115135,0x201001),(115145,0x201001),(115155,0x201001),(115165,0x201001),
(115175,0x201001),(115185,0x201001),(115195,0x201001),(115205,0x201001),
(115215,0x201001),(115225,0x201001),(115235,0x201001),(115245,0x201001),
(115255,0x201001),(115265,0x201001),(115275,0x201001),(115285,0x201001),
(115295,0x201001),(115305,0x201001),(115315,0x201001),(115325,0x201001),
(115335,0x201001),(115345,0x201001),(115355,0x201001),(115365,0x201001),
(115375,0x201001),(115385,0x201001),(115395,0x201001),(115405,0x201001),
(115415,0x201001),(115425,0x201001),(115435,0x201001),(115445,0x201001),
(115455,0x201001),(115465,0x201001),(115475,0x201001),(115485,0x201001),
(115495,0x201001),(115505,0x201001),(115515,0x201001),(115525,0x201001),
(115535,0x201001),(115545,0x201001),(115555,0x201001),(115565,0x201001),
(115575,0x201001),(115585,0x201001),(115595,0x201001),(115605,0x201001)] = true := by
  decide +kernel

private def c6_244 : run g6 6 4096 256 cl6 115615 [
(115615,0x201001),(115625,0x201001),(115635,0x201001),(115645,0x201001),
(115655,0x201001),(115665,0x201001),(115675,0x201001),(115685,0x201001),
(115695,0x201001),(115705,0x201001),(115715,0x201001),(115725,0x201001),
(115735,0x201001),(115745,0x201001),(115755,0x201001),(115765,0x201001),
(115775,0x201001),(115785,0x201001),(115795,0x201001),(115805,0x201001),
(115815,0x200001),(115825,0x200001),(115835,0x200001),(115845,0x200001),
(115855,0x200001),(115865,0x200001),(115875,0x200001),(115885,0x200001),
(115895,0x200001),(115905,0x200001),(115915,0x200001),(115925,0x200001),
(115935,0x200001),(115945,0x200001),(115955,0x200001),(115965,0x200001),
(115975,0x200001),(115985,0x200001),(115995,0x200001),(116005,0x200001),
(116015,0x200001),(116025,0x200001),(116035,0x200001),(116045,0x200001),
(116055,0x200001),(116065,0x200001),(116075,0x200001),(116085,0x200001),
(116095,0x200001),(116105,0x200001),(116115,0x200001),(116125,0x200001),
(116135,0x200001),(116145,0x200001),(116155,0x200001),(116165,0x200001),
(116175,0x200001),(116185,0x200001),(116195,0x200001),(116205,0x200001),
(116215,0x200001),(116225,0x200001),(116235,0x200001),(116245,0x200001)] = true := by
  decide +kernel

private def c6_245 : run g6 6 4096 256 cl6 116255 [
(116255,0x200001),(116265,0x200001),(116275,0x200001),(116285,0x200001),
(116295,0x200001),(116305,0x200001),(116315,0x200001),(116325,0x200001),
(116335,0x200001),(116345,0x200001),(116355,0x200001),(116365,0x200001),
(116375,0x200001),(116385,0x200001),(116395,0x200001),(116405,0x200001),
(116415,0x200001),(116425,0x200001),(116435,0x200001),(116445,0x200001),
(116455,0x200001),(116465,0x200001),(116475,0x200001),(116485,0x200001),
(116495,0x200001),(116505,0x200001),(116515,0x200001),(116525,0x200001),
(116535,0x200001),(116545,0x200001),(116555,0x200001),(116565,0x200001),
(116575,0x200001),(116585,0x200001),(116595,0x200001),(116605,0x200001),
(116615,0x200001),(116625,0x200001),(116635,0x200001),(116645,0x200001),
(116655,0x200001),(116665,0x200001),(116675,0x200001),(116685,0x200001),
(116695,0x200001),(116705,0x200001),(116715,0x200001),(116725,0x200001),
(116735,0x200001),(116745,0x200001),(116755,0x200001),(116765,0x200001),
(116775,0x200001),(116785,0x200001),(116795,0x200001),(116805,0x200001),
(116815,0x200001),(116825,0x200001),(116835,0x200001),(116845,0x200001),
(116855,0x200001),(116865,0x200001),(116875,0x200001),(116885,0x200001)] = true := by
  decide +kernel

private def c6_246 : run g6 6 4096 256 cl6 116895 [
(116895,0x200001),(116905,0x200001),(116915,0x200001),(116925,0x200001),
(116935,0x200001),(116945,0x200001),(116955,0x200001),(116965,0x200001),
(116975,0x200001),(116985,0x200001),(116995,0x200001),(117005,0x200001),
(117015,0x200001),(117025,0x200001),(117035,0x200001),(117045,0x200001),
(117055,0x200001),(117065,0x200001),(117075,0x200001),(117085,0x200001),
(117095,0x200001),(117105,0x200001),(117115,0x200001),(117125,0x200001),
(117135,0x200001),(117145,0x200001),(117155,0x200001),(117165,0x200001),
(117175,0x200001),(117185,0x200001),(117195,0x200001),(117205,0x200001),
(117215,0x200001),(117225,0x200001),(117235,0x200001),(117245,0x200001),
(117255,0x200001),(117265,0x200001),(117275,0x200001),(117285,0x200001),
(117295,0x200001),(117305,0x200001),(117315,0x200001),(117325,0x200001),
(117335,0x200001),(117345,0x200001),(117355,0x200001),(117365,0x200001),
(117375,0x200001),(117385,0x200001),(117395,0x200001),(117405,0x200001),
(117415,0x200001),(117425,0x200001),(117435,0x200001),(117445,0x200001),
(117455,0x200001),(117465,0x200001),(117475,0x200001),(117485,0x200001),
(117495,0x200001),(117505,0x200001),(117515,0x200001),(117525,0x200001)] = true := by
  decide +kernel

private def c6_247 : run g6 6 4096 256 cl6 117535 [
(117535,0x200001),(117545,0x200001),(117555,0x200001),(117565,0x200001),
(117575,0x200001),(117585,0x200001),(117595,0x200001),(117605,0x200001),
(117615,0x200001),(117625,0x200001),(117635,0x200001),(117645,0x200001),
(117655,0x200001),(117665,0x200001),(117675,0x200001),(117685,0x200001),
(117695,0x200001),(117705,0x200001),(117715,0x200001),(117725,0x200001),
(117735,0x200001),(117745,0x200001),(117755,0x200001),(117765,0x200001),
(117775,0x200001),(117785,0x200001),(117795,0x200001),(117805,0x200001),
(117815,0x200001),(117825,0x200001),(117835,0x200001),(117845,0x200001),
(117855,0x200001),(117865,0x200001),(117875,0x200001),(117885,0x200001),
(117895,0x200001),(117905,0x200001),(117915,0x200001),(117925,0x200001),
(117935,0x200001),(117945,0x200001),(117955,0x200001),(117965,0x200001),
(117975,0x200001),(117985,0x200001),(117995,0x200001),(118005,0x200001),
(118015,0x200001),(118025,0x200001),(118035,0x200001),(118045,0x200001),
(118055,0x200001),(118065,0x200001),(118075,0x200001),(118085,0x200001),
(118095,0x200001),(118105,0x200001),(118115,0x200001),(118125,0x200001),
(118135,0x200001),(118145,0x200001),(118155,0x200001),(118165,0x200001)] = true := by
  decide +kernel

private def c6_248 : run g6 6 4096 256 cl6 118175 [
(118175,0x200001),(118185,0x200001),(118195,0x200001),(118205,0x200001),
(118215,0x200001),(118225,0x200001),(118235,0x200001),(118245,0x200001),
(118255,0x200001),(118265,0x200001),(118275,0x200001),(118285,0x200001),
(118295,0x200001),(118305,0x200001),(118315,0x200001),(118325,0x200001),
(118335,0x200001),(118345,0x200001),(118355,0x200001),(118365,0x200001),
(118375,0x200001),(118385,0x200001),(118395,0x200001),(118405,0x200001),
(118415,0x200001),(118425,0x200001),(118435,0x200001),(118445,0x200001),
(118455,0x200001),(118465,0x200001),(118475,0x200001),(118485,0x200001),
(118495,0x200001),(118505,0x200001),(118515,0x200001),(118525,0x200001),
(118535,0x200001),(118545,0x200001),(118555,0x200001),(118565,0x200001),
(118575,0x200001),(118585,0x200001),(118595,0x200001),(118605,0x200001),
(118615,0x200001),(118625,0x200001),(118635,0x200001),(118645,0x200001),
(118655,0x200001),(118665,0x200001),(118675,0x200001),(118685,0x200001),
(118695,0x200001),(118705,0x200001),(118715,0x200001),(118725,0x200001),
(118735,0x200001),(118745,0x200001),(118755,0x200001),(118765,0x200001),
(118775,0x200001),(118785,0x200001),(118795,0x200001),(118805,0x200001)] = true := by
  decide +kernel

private def c6_249 : run g6 6 4096 256 cl6 118815 [
(118815,0x200001),(118825,0x200001),(118835,0x200001),(118845,0x200001),
(118855,0x200001),(118865,0x200001),(118875,0x200001),(118885,0x200001),
(118895,0x200001),(118905,0x200001),(118915,0x200001),(118925,0x200001),
(118935,0x200001),(118945,0x200001),(118955,0x200001),(118965,0x200001),
(118975,0x200001),(118985,0x200001),(118995,0x200001),(119005,0x200001),
(119015,0x200001),(119025,0x200001),(119035,0x200001),(119045,0x200001),
(119055,0x200001),(119065,0x200001),(119075,0x200001),(119085,0x200001),
(119095,0x200001),(119105,0x200001),(119115,0x200001),(119125,0x200001),
(119135,0x200001),(119145,0x200001),(119155,0x200001),(119165,0x200001),
(119175,0x200001),(119185,0x200001),(119195,0x200001),(119205,0x200001),
(119215,0x200001),(119225,0x200001),(119235,0x200001),(119245,0x200001),
(119255,0x200001),(119265,0x200001),(119275,0x200001),(119285,0x200001),
(119295,0x200001),(119305,0x200001),(119315,0x200001),(119325,0x200001),
(119335,0x200001),(119345,0x200001),(119355,0x200001),(119365,0x200001),
(119375,0x200001),(119385,0x200001),(119395,0x200001),(119405,0x200001),
(119415,0x200001),(119425,0x200001),(119435,0x200001),(119445,0x200001)] = true := by
  decide +kernel

private def c6_250 : run g6 6 4096 256 cl6 119455 [
(119455,0x200001),(119465,0x200001),(119475,0x200001),(119485,0x200001),
(119495,0x200001),(119505,0x200001),(119515,0x200001),(119525,0x200001),
(119535,0x200001),(119545,0x200001),(119555,0x200001),(119565,0x200001),
(119575,0x200001),(119585,0x200001),(119595,0x200001),(119605,0x200001),
(119615,0x200001),(119625,0x200001),(119635,0x200001),(119645,0x200001),
(119655,0x200001),(119665,0x200001),(119675,0x200001),(119685,0x200001),
(119695,0x200001),(119705,0x200001),(119715,0x200001),(119725,0x200001),
(119735,0x200001),(119745,0x200001),(119755,0x200001),(119765,0x200001),
(119775,0x200001),(119785,0x200001),(119795,0x200001),(119805,0x200001),
(119815,0x200001),(119825,0x200001),(119835,0x200001),(119845,0x200001),
(119855,0x200001),(119865,0x200001),(119875,0x200001),(119885,0x200001),
(119895,0x200001),(119905,0x200001),(119915,0x200001),(119925,0x200001),
(119935,0x200001),(119945,0x200001),(119955,0x200001),(119965,0x200001),
(119975,0x200001),(119985,0x200001),(119995,0x200001),(120005,0x200001),
(120015,0x200001),(120025,0x200001),(120035,0x200001),(120045,0x200001),
(120055,0x200001),(120065,0x200001),(120075,0x200001),(120085,0x200001)] = true := by
  decide +kernel

private def c6_251 : run g6 6 4096 256 cl6 120095 [
(120095,0x200001),(120105,0x200001),(120115,0x100100001),(120125,0x100100001),
(120135,0x100100001),(120145,0x100100001),(120155,0x100100001),(120165,0x100100001),
(120175,0x100100001),(120185,0x100100001),(120195,0x100100001),(120205,0x100100001),
(120215,0x100100001),(120225,0x100100001),(120235,0x100100001),(120245,0x100100001),
(120255,0x100100001),(120265,0x100100001),(120275,0x100100001),(120285,0x100100001),
(120295,0x100100001),(120305,0x100100001),(120315,0x100100001),(120325,0x100100001),
(120335,0x100100001),(120345,0x100100001),(120355,0x100100001),(120365,0x100100001),
(120375,0x100100001),(120385,0x100100001),(120395,0x100100001),(120405,0x100100001),
(120415,0x100100001),(120425,0x100100001),(120435,0x100100001),(120445,0x100100001),
(120455,0x100100001),(120465,0x100100001),(120475,0x100100001),(120485,0x100100001),
(120495,0x100100001),(120505,0x100100001),(120515,0x100100001),(120525,0x100100001),
(120535,0x100100001),(120545,0x100100001),(120555,0x100100001),(120565,0x100100001),
(120575,0x100100001),(120585,0x100100001),(120595,0x100100001),(120605,0x100100001),
(120615,0x100100001),(120625,0x100100001),(120635,0x100100001),(120645,0x100100001),
(120655,0x100100001),(120665,0x100100001),(120675,0x100100001),(120685,0x100100001),
(120695,0x100100001),(120705,0x100100001),(120715,0x100100001),(120725,0x100100001)] = true := by
  decide +kernel

private def c6_252 : run g6 6 4096 256 cl6 120735 [
(120735,0x100100001),(120745,0x100100001),(120755,0x100100001),(120765,0x100100001),
(120775,0x100100001),(120785,0x100100001),(120795,0x100100001),(120805,0x100100001),
(120815,0x100100001),(120825,0x100100001),(120835,0x100100001),(120845,0x100100001),
(120855,0x100100001),(120865,0x100100001),(120875,0x100100001),(120885,0x100100001),
(120895,0x100100001),(120905,0x100100001),(120915,0x100100001),(120925,0x100100001),
(120935,0x100100001),(120945,0x100100001),(120955,0x100100001),(120965,0x100100001),
(120975,0x100100001),(120985,0x100100001),(120995,0x100100001),(121005,0x100100001),
(121015,0x100100001),(121025,0x100100001),(121035,0x100100001),(121045,0x100100001),
(121055,0x100100001),(121065,0x100100001),(121075,0x100100001),(121085,0x100100001),
(121095,0x100100001),(121105,0x100100001),(121115,0x100100001),(121125,0x100100001),
(121135,0x100100001),(121145,0x100100001),(121155,0x100100001),(121165,0x100100001),
(121175,0x100100001),(121185,0x100100001),(121195,0x100100001),(121205,0x100100001),
(121215,0x100100001),(121225,0x100100001),(121235,0x100100001),(121245,0x100100001),
(121255,0x100100001),(121265,0x100100001),(121275,0x100100001),(121285,0x100100001),
(121295,0x100100001),(121305,0x100100001),(121315,0x100100001),(121325,0x100100001),
(121335,0x100100001),(121345,0x100100001),(121355,0x100100001),(121365,0x100100001)] = true := by
  decide +kernel

private def c6_253 : run g6 6 4096 256 cl6 121375 [
(121375,0x100100001),(121385,0x100100001),(121395,0x100100001),(121405,0x100100001),
(121415,0x100100001),(121425,0x100100001),(121435,0x100100001),(121445,0x100100001),
(121455,0x100100001),(121465,0x100100001),(121475,0x100100001),(121485,0x100100001),
(121495,0x100100001),(121505,0x100100001),(121515,0x100100001),(121525,0x100100001),
(121535,0x100100001),(121545,0x100100001),(121555,0x100100001),(121565,0x100100001),
(121575,0x100100001),(121585,0x100100001),(121595,0x100100001),(121605,0x100100001),
(121615,0x100100001),(121625,0x100100001),(121635,0x100100001),(121645,0x100100001),
(121655,0x100100001),(121665,0x100100001),(121675,0x100100001),(121685,0x100100001),
(121695,0x100100001),(121705,0x100100001),(121715,0x100100001),(121725,0x100100001),
(121735,0x100100001),(121745,0x100100001),(121755,0x100100001),(121765,0x100100001),
(121775,0x100100001),(121785,0x100100001),(121795,0x100100001),(121805,0x100100001),
(121815,0x100100001),(121825,0x100100001),(121835,0x100100001),(121845,0x100100001),
(121855,0x100100001),(121865,0x100100001),(121875,0x100100001),(121885,0x100100001),
(121895,0x100100001),(121905,0x100100001),(121915,0x100100001),(121925,0x100100001),
(121935,0x100100001),(121945,0x100100001),(121955,0x100100001),(121965,0x100100001),
(121975,0x100100001),(121985,0x100100001),(121995,0x100100001),(122005,0x100100001)] = true := by
  decide +kernel

private def c6_254 : run g6 6 4096 256 cl6 122015 [
(122015,0x100100001),(122025,0x100100001),(122035,0x100100001),(122045,0x100100001),
(122055,0x100100001),(122065,0x100100001),(122075,0x100100001),(122085,0x100100001),
(122095,0x100100001),(122105,0x100100001),(122115,0x100100001),(122125,0x100100001),
(122135,0x100100001),(122145,0x100100001),(122155,0x100100001),(122165,0x100100001),
(122175,0x100100001),(122185,0x100100001),(122195,0x100100001),(122205,0x100100001),
(122215,0x100100001),(122225,0x100100001),(122235,0x100100001),(122245,0x100100001),
(122255,0x100100001),(122265,0x100100001),(122275,0x100100001),(122285,0x100100001),
(122295,0x100100001),(122305,0x100100001),(122315,0x100100001),(122325,0x100100001),
(122335,0x100100001),(122345,0x100100001),(122355,0x100100001),(122365,0x100100001),
(122375,0x100100001),(122385,0x100100001),(122395,0x100100001),(122405,0x100100001),
(122415,0x100100001),(122425,0x100100001),(122435,0x100100001),(122445,0x100100001),
(122455,0x100100001),(122465,0x100100001),(122475,0x100100001),(122485,0x100100001),
(122495,0x100100001),(122505,0x100100001),(122515,0x100100001),(122525,0x100100001),
(122535,0x100100001),(122545,0x100100001),(122555,0x100100001),(122565,0x100100001),
(122575,0x100100001),(122585,0x100100001),(122595,0x100100001),(122605,0x100100001),
(122615,0x100100001),(122625,0x100100001),(122635,0x100100001),(122645,0x100100001)] = true := by
  decide +kernel

private def c6_255 : run g6 6 4096 256 cl6 122655 [
(122655,0x100100001),(122665,0x100100001),(122675,0x100100001),(122685,0x100100001),
(122695,0x100100001),(122705,0x100100001),(122715,0x100100001),(122725,0x100100001),
(122735,0x100100001),(122745,0x100100001),(122755,0x100100001),(122765,0x100100001),
(122775,0x100100001),(122785,0x100100001),(122795,0x100100001),(122805,0x100100001),
(122815,0x100100001),(122825,0x100100001),(122835,0x100100001),(122845,0x100100001),
(122855,0x100100001),(122865,0x100100001),(122875,0x100100001),(122885,0x100100001),
(122895,0x100100001),(122905,0x100100001),(122915,0x100100001),(122925,0x100100001),
(122935,0x100100001),(122945,0x100100001),(122955,0x100100001),(122965,0x100100001),
(122975,0x100100001),(122985,0x100100001),(122995,0x100100001),(123005,0x100100001),
(123015,0x100100001),(123025,0x100100001),(123035,0x100100001),(123045,0x100100001),
(123055,0x100100001),(123065,0x100100001),(123075,0x100100001),(123085,0x100100001),
(123095,0x100100001),(123105,0x100100001),(123115,0x100100001),(123125,0x100100001),
(123135,0x100100001),(123145,0x100100001),(123155,0x100100001),(123165,0x100100001),
(123175,0x100100001),(123185,0x100100001),(123195,0x100100001),(123205,0x100100001),
(123215,0x100100001),(123225,0x100100001),(123235,0x100100001),(123245,0x100100001),
(123255,0x100100001),(123265,0x100100001),(123275,0x100100001),(123285,0x100100001)] = true := by
  decide +kernel

private def c6_256 : run g6 6 4096 256 cl6 123295 [
(123295,0x100100001),(123305,0x100100001),(123315,0x100100001),(123325,0x100100001),
(123335,0x100100001),(123345,0x100100001),(123355,0x100100001),(123365,0x100100001),
(123375,0x100100001),(123385,0x100100001),(123395,0x100100001),(123405,0x100100001),
(123415,0x100100001),(123425,0x100100001),(123435,0x100100001),(123445,0x100100001),
(123455,0x100100001),(123465,0x100100001),(123475,0x100100001),(123485,0x100100001),
(123495,0x100100001),(123505,0x100100001),(123515,0x100100001),(123525,0x100100001),
(123535,0x100100001),(123545,0x100100001),(123555,0x100100001),(123565,0x100100001),
(123575,0x100100001),(123585,0x100100001),(123595,0x100100001),(123605,0x100100001),
(123615,0x100100001),(123625,0x100100001),(123635,0x100100001),(123645,0x100100001),
(123655,0x100100001),(123665,0x100100001),(123675,0x100100001),(123685,0x100100001),
(123695,0x100100001),(123705,0x100100001),(123715,0x100100001),(123725,0x100100001),
(123735,0x100100001),(123745,0x100100001),(123755,0x100100001),(123765,0x100100001),
(123775,0x100100001),(123785,0x100100001),(123795,0x100100001),(123805,0x100100001),
(123815,0x100100001),(123825,0x100100001),(123835,0x100100001),(123845,0x100100001),
(123855,0x100100001),(123865,0x100100001),(123875,0x100001),(123885,0x100001),
(123895,0x100001),(123905,0x100001),(123915,0x100001),(123925,0x100001)] = true := by
  decide +kernel

private def c6_257 : run g6 6 4096 256 cl6 123935 [
(123935,0x100001),(123945,0x100001),(123955,0x100001),(123965,0x100001),
(123975,0x100001),(123985,0x100001),(123995,0x100001),(124005,0x100001),
(124015,0x100001),(124025,0x100001),(124035,0x100001),(124045,0x100001),
(124055,0x100001),(124065,0x100001),(124075,0x100001),(124085,0x100001),
(124095,0x100001),(124105,0x100001),(124115,0x100001),(124125,0x100001),
(124135,0x100001),(124145,0x100001),(124155,0x100001),(124165,0x100001),
(124175,0x100001),(124185,0x100001),(124195,0x100001),(124205,0x100001),
(124215,0x100001),(124225,0x100001),(124235,0x100001),(124245,0x100001),
(124255,0x100001),(124265,0x100001),(124275,0x100001),(124285,0x100001),
(124295,0x100001),(124305,0x100001),(124315,0x100001),(124325,0x100001),
(124335,0x100001),(124345,0x100001),(124355,0x100001),(124365,0x100001),
(124375,0x100001),(124385,0x100001),(124395,0x100001),(124405,0x100001),
(124415,0x100001),(124425,0x100001),(124435,0x100001),(124445,0x100001),
(124455,0x100001),(124465,0x100001),(124475,0x100001),(124485,0x100001),
(124495,0x100001),(124505,0x100001),(124515,0x100001),(124525,0x100001),
(124535,0x100001),(124545,0x100001),(124555,0x100001),(124565,0x100001)] = true := by
  decide +kernel

private def c6_258 : run g6 6 4096 256 cl6 124575 [
(124575,0x100001),(124585,0x100001),(124595,0x100001),(124605,0x100001),
(124615,0x100001),(124625,0x100001),(124635,0x100001),(124645,0x100001),
(124655,0x100001),(124665,0x100001),(124675,0x100001),(124685,0x100001),
(124695,0x100001),(124705,0x100001),(124715,0x100001),(124725,0x100001),
(124735,0x100001),(124745,0x100001),(124755,0x100001),(124765,0x100001),
(124775,0x100001),(124785,0x100001),(124795,0x100001),(124805,0x100001),
(124815,0x100001),(124825,0x100001),(124835,0x100001),(124845,0x100001),
(124855,0x100001),(124865,0x100001),(124875,0x100001),(124885,0x100001),
(124895,0x100001),(124905,0x100001),(124915,0x100001),(124925,0x100001),
(124935,0x100001),(124945,0x100001),(124955,0x100001),(124965,0x100001),
(124975,0x100001),(124985,0x100001),(124995,0x100001),(125005,0x100001),
(125015,0x100001),(125025,0x100001),(125035,0x100001),(125045,0x100001),
(125055,0x100001),(125065,0x100001),(125075,0x100001),(125085,0x100001),
(125095,0x100001),(125105,0x100001),(125115,0x100001),(125125,0x100001),
(125135,0x100001),(125145,0x100001),(125155,0x100001),(125165,0x100001),
(125175,0x100001),(125185,0x100001),(125195,0x100001),(125205,0x100001)] = true := by
  decide +kernel

private def c6_259 : run g6 6 4096 256 cl6 125215 [
(125215,0x100001),(125225,0x100001),(125235,0x100001),(125245,0x100001),
(125255,0x100001),(125265,0x100001),(125275,0x100001),(125285,0x100001),
(125295,0x100001),(125305,0x100001),(125315,0x100001),(125325,0x100001),
(125335,0x100001),(125345,0x100001),(125355,0x100001),(125365,0x100001),
(125375,0x100001),(125385,0x100001),(125395,0x100001),(125405,0x100001),
(125415,0x100001),(125425,0x100001),(125435,0x100001),(125445,0x100001),
(125455,0x100001),(125465,0x100001),(125475,0x100001),(125485,0x100001),
(125495,0x100001),(125505,0x100001),(125515,0x100001),(125525,0x100001),
(125535,0x100001),(125545,0x100001),(125555,0x100001),(125565,0x100001),
(125575,0x100001),(125585,0x100001),(125595,0x100001),(125605,0x100001),
(125615,0x100001),(125625,0x100001),(125635,0x100001),(125645,0x100001),
(125655,0x100001),(125665,0x100001),(125675,0x100001),(125685,0x100001),
(125695,0x100001),(125705,0x100001),(125715,0x100001),(125725,0x100001),
(125735,0x100001),(125745,0x100001),(125755,0x100001),(125765,0x100001),
(125775,0x100001),(125785,0x100001),(125795,0x100001),(125805,0x100001),
(125815,0x100001),(125825,0x100001),(125835,0x100001),(125845,0x100001)] = true := by
  decide +kernel

private def c6_260 : run g6 6 4096 256 cl6 125855 [
(125855,0x100001),(125865,0x100001),(125875,0x100001),(125885,0x100001),
(125895,0x100001),(125905,0x100001),(125915,0x100001),(125925,0x100001),
(125935,0x100001),(125945,0x100001),(125955,0x100001),(125965,0x100001),
(125975,0x100001),(125985,0x100001),(125995,0x100001),(126005,0x100001),
(126015,0x100001),(126025,0x100001),(126035,0x100001),(126045,0x100001),
(126055,0x100001),(126065,0x100001),(126075,0x100001),(126085,0x100001),
(126095,0x100001),(126105,0x100001),(126115,0x100001),(126125,0x100001),
(126135,0x100001),(126145,0x100001),(126155,0x100001),(126165,0x100001),
(126175,0x100001),(126185,0x100001),(126195,0x100001),(126205,0x100001),
(126215,0x100001),(126225,0x100001),(126235,0x100001),(126245,0x100001),
(126255,0x100001),(126265,0x100001),(126275,0x100001),(126285,0x100001),
(126295,0x100001),(126305,0x100001),(126315,0x100001),(126325,0x100001),
(126335,0x100001),(126345,0x100001),(126355,0x100001),(126365,0x100001),
(126375,0x100001),(126385,0x100001),(126395,0x100001),(126405,0x100001),
(126415,0x100001),(126425,0x100001),(126435,0x100001),(126445,0x100001),
(126455,0x100001),(126465,0x100001),(126475,0x100001),(126485,0x100001)] = true := by
  decide +kernel

private def c6_261 : run g6 6 4096 256 cl6 126495 [
(126495,0x100001),(126505,0x100001),(126515,0x100001),(126525,0x100001),
(126535,0x100001),(126545,0x100001),(126555,0x100001),(126565,0x100001),
(126575,0x100001),(126585,0x100001),(126595,0x100001),(126605,0x100001),
(126615,0x100001),(126625,0x100001),(126635,0x100001),(126645,0x100001),
(126655,0x100001),(126665,0x100001),(126675,0x100001),(126685,0x100001),
(126695,0x100001),(126705,0x100001),(126715,0x100001),(126725,0x100001),
(126735,0x100001),(126745,0x100001),(126755,0x100001),(126765,0x100001),
(126775,0x100001),(126785,0x100001),(126795,0x100001),(126805,0x100001),
(126815,0x100001),(126825,0x100001),(126835,0x100001),(126845,0x100001),
(126855,0x100001),(126865,0x100001),(126875,0x100001),(126885,0x100001),
(126895,0x100001),(126905,0x100001),(126915,0x100001),(126925,0x100001),
(126935,0x100001),(126945,0x100001),(126955,0x100001),(126965,0x100001),
(126975,0x100001),(126985,0x100001),(126995,0x100001),(127005,0x100001),
(127015,0x100001),(127025,0x100001),(127035,0x100001),(127045,0x100001),
(127055,0x100001),(127065,0x100001),(127075,0x100001),(127085,0x100001),
(127095,0x100001),(127105,0x100001),(127115,0x100001),(127125,0x100001)] = true := by
  decide +kernel

private def c6_262 : run g6 6 4096 256 cl6 127135 [
(127135,0x100001),(127145,0x100001),(127155,0x100001),(127165,0x100001),
(127175,0x100001),(127185,0x100001),(127195,0x100001),(127205,0x100001),
(127215,0x100001),(127225,0x100001),(127235,0x101000),(127245,0x101000),
(127255,0x101000),(127265,0x101000),(127275,0x101000),(127285,0x101000),
(127295,0x101000),(127305,0x101000),(127315,0x101000),(127325,0x101000),
(127335,0x101000),(127345,0x101000),(127355,0x101000),(127365,0x101000),
(127375,0x101000),(127385,0x101000),(127395,0x101000),(127405,0x101000),
(127415,0x101000),(127425,0x101000),(127435,0x101000),(127445,0x101000),
(127455,0x101000),(127465,0x101000),(127475,0x101000),(127485,0x101000),
(127495,0x101000),(127505,0x101000),(127515,0x101000),(127525,0x101000),
(127535,0x101000),(127545,0x101000),(127555,0x101000),(127565,0x101000),
(127575,0x101000),(127585,0x101000),(127595,0x101000),(127605,0x101000),
(127615,0x101000),(127625,0x101000),(127635,0x101000),(127645,0x101000),
(127655,0x101000),(127665,0x101000),(127675,0x101000),(127685,0x101000),
(127695,0x101000),(127705,0x101000),(127715,0x101000),(127725,0x101000),
(127735,0x101000),(127745,0x101000),(127755,0x101000),(127765,0x101000)] = true := by
  decide +kernel

private def c6_263 : run g6 6 4096 256 cl6 127775 [
(127775,0x101000),(127785,0x101000),(127795,0x101000),(127805,0x101000),
(127815,0x101000),(127825,0x101000),(127835,0x101000),(127845,0x101000),
(127855,0x101000),(127865,0x101000),(127875,0x101000),(127885,0x101000),
(127895,0x101000),(127905,0x101000),(127915,0x101000),(127925,0x101000),
(127935,0x101000),(127945,0x101000),(127955,0x101000),(127965,0x101000),
(127975,0x101000),(127985,0x101000),(127995,0x101000),(128005,0x101000),
(128015,0x101000),(128025,0x101000),(128035,0x101000),(128045,0x101000),
(128055,0x101000),(128065,0x101000),(128075,0x101000),(128085,0x101000),
(128095,0x101000),(128105,0x101000),(128115,0x101000),(128125,0x101000),
(128135,0x101000),(128145,0x101000),(128155,0x101000),(128165,0x101000),
(128175,0x101000),(128185,0x101000),(128195,0x101000),(128205,0x101000),
(128215,0x101000),(128225,0x101000),(128235,0x101000),(128245,0x101000),
(128255,0x101000),(128265,0x101000),(128275,0x101000),(128285,0x101000),
(128295,0x101000),(128305,0x101000),(128315,0x101000),(128325,0x101000),
(128335,0x101000),(128345,0x101000),(128355,0x101000),(128365,0x101000),
(128375,0x101000),(128385,0x101000),(128395,0x101000),(128405,0x101000)] = true := by
  decide +kernel

private def c6_264 : run g6 6 4096 256 cl6 128415 [
(128415,0x101000),(128425,0x101000),(128435,0x101000),(128445,0x101000),
(128455,0x101000),(128465,0x101000),(128475,0x101000),(128485,0x101000),
(128495,0x101000),(128505,0x101000),(128515,0x101000),(128525,0x101000),
(128535,0x101000),(128545,0x101000),(128555,0x101000),(128565,0x101000),
(128575,0x101000),(128585,0x101000),(128595,0x101000),(128605,0x101000),
(128615,0x101000),(128625,0x101000),(128635,0x101000),(128645,0x101000),
(128655,0x101000),(128665,0x101000),(128675,0x101000),(128685,0x101000),
(128695,0x101000),(128705,0x101000),(128715,0x101000),(128725,0x101000),
(128735,0x101000),(128745,0x101000),(128755,0x101000),(128765,0x101000),
(128775,0x101000),(128785,0x101000),(128795,0x101000),(128805,0x101000),
(128815,0x101000),(128825,0x101000),(128835,0x101000),(128845,0x101000),
(128855,0x101000),(128865,0x101000),(128875,0x101000),(128885,0x101000),
(128895,0x101000),(128905,0x101000),(128915,0x101000),(128925,0x101000),
(128935,0x101000),(128945,0x101000),(128955,0x101000),(128965,0x101000),
(128975,0x101000),(128985,0x101000),(128995,0x101000),(129005,0x101000),
(129015,0x101000),(129025,0x101000),(129035,0x101000),(129045,0x101000)] = true := by
  decide +kernel

private def c6_265 : run g6 6 4096 256 cl6 129055 [
(129055,0x101000),(129065,0x101000),(129075,0x101000),(129085,0x101000),
(129095,0x101000),(129105,0x101000),(129115,0x101000),(129125,0x101000),
(129135,0x101000),(129145,0x101000),(129155,0x101000),(129165,0x101000),
(129175,0x101000),(129185,0x101000),(129195,0x101000),(129205,0x101000),
(129215,0x101000),(129225,0x101000),(129235,0x101000),(129245,0x101000),
(129255,0x101000),(129265,0x101000),(129275,0x101000),(129285,0x101000),
(129295,0x101000),(129305,0x101000),(129315,0x101000),(129325,0x101000),
(129335,0x101000),(129345,0x101000),(129355,0x101000),(129365,0x101000),
(129375,0x101000),(129385,0x101000),(129395,0x101000),(129405,0x101000),
(129415,0x101000),(129425,0x101000),(129435,0x101000),(129445,0x101000),
(129455,0x101000),(129465,0x101000),(129475,0x101000),(129485,0x101000),
(129495,0x101000),(129505,0x101000),(129515,0x101000),(129525,0x101000),
(129535,0x101000),(129545,0x101000),(129555,0x101000),(129565,0x101000),
(129575,0x101000),(129585,0x101000),(129595,0x101000),(129605,0x101000),
(129615,0x101000),(129625,0x101000),(129635,0x101000),(129645,0x101000),
(129655,0x101000),(129665,0x101000),(129675,0x101000),(129685,0x101000)] = true := by
  decide +kernel

private def c6_266 : run g6 6 4096 256 cl6 129695 [
(129695,0x101000),(129705,0x101000),(129715,0x101000),(129725,0x101000),
(129735,0x101000),(129745,0x101000),(129755,0x101000),(129765,0x101000),
(129775,0x101000),(129785,0x101000),(129795,0x101000),(129805,0x101000),
(129815,0x101000),(129825,0x101000),(129835,0x101000),(129845,0x101000),
(129855,0x101000),(129865,0x101000),(129875,0x101000),(129885,0x101000),
(129895,0x101000),(129905,0x101000),(129915,0x101000),(129925,0x101000),
(129935,0x101000),(129945,0x101000),(129955,0x101000),(129965,0x101000),
(129975,0x101000),(129985,0x101000),(129995,0x101000),(130005,0x101000),
(130015,0x101000),(130025,0x101000),(130035,0x101000),(130045,0x101000),
(130055,0x101000),(130065,0x101000),(130075,0x101000),(130085,0x101000),
(130095,0x101000),(130105,0x101000),(130115,0x101000),(130125,0x101000),
(130135,0x101000),(130145,0x101000),(130155,0x101000),(130165,0x101000),
(130175,0x101000),(130185,0x101000),(130195,0x101000),(130205,0x101000),
(130215,0x101000),(130225,0x101000),(130235,0x101000),(130245,0x101000),
(130255,0x101000),(130265,0x101000),(130275,0x101000),(130285,0x101000),
(130295,0x101000),(130305,0x101000),(130315,0x101000),(130325,0x101000)] = true := by
  decide +kernel

private def c6_267 : run g6 6 4096 256 cl6 130335 [
(130335,0x101000),(130345,0x101000),(130355,0x101000),(130365,0x101000),
(130375,0x101000),(130385,0x101000),(130395,0x101000),(130405,0x101000),
(130415,0x101000),(130425,0x101000),(130435,0x101000),(130445,0x101000),
(130455,0x101000),(130465,0x101000),(130475,0x101000),(130485,0x101000),
(130495,0x101000),(130505,0x101000),(130515,0x101000),(130525,0x101000),
(130535,0x101000),(130545,0x101000),(130555,0x101000),(130565,0x101000),
(130575,0x101000),(130585,0x101000),(130595,0x101000),(130605,0x101000),
(130615,0x101000),(130625,0x101000),(130635,0x101000),(130645,0x101000),
(130655,0x101000),(130665,0x101000),(130675,0x101000),(130685,0x101000),
(130695,0x101000),(130705,0x101000),(130715,0x101000),(130725,0x101000),
(130735,0x101000),(130745,0x101000),(130755,0x101000),(130765,0x101000),
(130775,0x101000),(130785,0x101000),(130795,0x101000),(130805,0x101000),
(130815,0x101000),(130825,0x101000),(130835,0x101000),(130845,0x101000),
(130855,0x101000),(130865,0x101000),(130875,0x101000),(130885,0x101000),
(130895,0x101000),(130905,0x101000),(130915,0x101000),(130925,0x101000),
(130935,0x101000),(130945,0x101000),(130955,0x101000),(130965,0x101000)] = true := by
  decide +kernel

private def c6_268 : run g6 6 4096 256 cl6 130975 [
(130975,0x101000),(130985,0x101000),(130995,0x101000),(131005,0x101000),
(131015,0x101000),(131025,0x101000),(131035,0x101000),(131045,0x101000),
(131055,0x101000),(131065,0x101000),(131075,0x101000),(131085,0x101000),
(131095,0x101000),(131105,0x101000),(131115,0x101000),(131125,0x101000),
(131135,0x101000),(131145,0x101000),(131155,0x101000),(131165,0x101000),
(131175,0x101000),(131185,0x101000),(131195,0x101000),(131205,0x101000),
(131215,0x101000),(131225,0x101000),(131235,0x101000),(131245,0x101000),
(131255,0x101000),(131265,0x101000),(131275,0x101000),(131285,0x101000),
(131295,0x101000),(131305,0x101000),(131315,0x101000),(131325,0x101000),
(131335,0x101000),(131345,0x101000),(131355,0x101000),(131365,0x101000),
(131375,0x101000),(131385,0x101000),(131395,0x101000),(131405,0x101000),
(131415,0x101000),(131425,0x101000),(131435,0x101000),(131445,0x101000),
(131455,0x101000),(131465,0x101000),(131475,0x101000),(131485,0x101000),
(131495,0x101000),(131505,0x101000),(131515,0x101000),(131525,0x101000),
(131535,0x101000),(131545,0x101000),(131555,0x101000),(131565,0x101000),
(131575,0x101000),(131585,0x101000),(131595,0x101000),(131605,0x101000)] = true := by
  decide +kernel

private def c6_269 : run g6 6 4096 256 cl6 131615 [
(131615,0x101000),(131625,0x101000),(131635,0x101000),(131645,0x101000),
(131655,0x101000),(131665,0x101000),(131675,0x101000),(131685,0x101000),
(131695,0x101000),(131705,0x101000),(131715,0x101000),(131725,0x101000),
(131735,0x101000),(131745,0x101000),(131755,0x101000),(131765,0x101000),
(131775,0x101000),(131785,0x101000),(131795,0x101000),(131805,0x101000),
(131815,0x101000),(131825,0x101000),(131835,0x101000),(131845,0x101000),
(131855,0x101000),(131865,0x101000),(131875,0x101000),(131885,0x101000),
(131895,0x101000),(131905,0x101000),(131915,0x101000),(131925,0x101000),
(131935,0x101000),(131945,0x101000),(131955,0x101000),(131965,0x101000),
(131975,0x101000),(131985,0x101000),(131995,0x101000),(132005,0x101000),
(132015,0x101000),(132025,0x101000),(132035,0x101000),(132045,0x101000),
(132055,0x101000),(132065,0x101000),(132075,0x101000),(132085,0x101000),
(132095,0x101000),(132105,0x101000),(132115,0x101000),(132125,0x101000),
(132135,0x101000),(132145,0x101000),(132155,0x101000),(132165,0x101000),
(132175,0x101000),(132185,0x101000),(132195,0x101000),(132205,0x101000),
(132215,0x101000),(132225,0x101000),(132235,0x101000),(132245,0x101000)] = true := by
  decide +kernel

private def c6_270 : run g6 6 4096 256 cl6 132255 [
(132255,0x101000),(132265,0x101000),(132275,0x101000),(132285,0x101000),
(132295,0x101000),(132305,0x101000),(132315,0x101000),(132325,0x101000),
(132335,0x101000),(132345,0x101000),(132355,0x101000),(132365,0x101000),
(132375,0x101000),(132385,0x101000),(132395,0x101000),(132405,0x101000),
(132415,0x101000),(132425,0x101000),(132435,0x101000),(132445,0x101000),
(132455,0x101000),(132465,0x101000),(132475,0x101000),(132485,0x101000),
(132495,0x101000),(132505,0x101000),(132515,0x101000),(132525,0x101000),
(132535,0x101000),(132545,0x101000),(132555,0x101000),(132565,0x101000),
(132575,0x101000),(132585,0x101000),(132595,0x101000),(132605,0x101000),
(132615,0x101000),(132625,0x101000),(132635,0x101000),(132645,0x101000),
(132655,0x101000),(132665,0x101000),(132675,0x101000),(132685,0x101000),
(132695,0x101000),(132705,0x101000),(132715,0x101000),(132725,0x101000),
(132735,0x101000),(132745,0x101000),(132755,0x101000),(132765,0x101000),
(132775,0x101000),(132785,0x101000),(132795,0x101000),(132805,0x101000),
(132815,0x101000),(132825,0x101000),(132835,0x101000),(132845,0x101000),
(132855,0x101000),(132865,0x101000),(132875,0x101000),(132885,0x101000)] = true := by
  decide +kernel

private def c6_271 : run g6 6 4096 256 cl6 132895 [
(132895,0x101000),(132905,0x101000),(132915,0x101000),(132925,0x101000),
(132935,0x101000),(132945,0x101000),(132955,0x101000),(132965,0x101000),
(132975,0x101000),(132985,0x101000),(132995,0x101000),(133005,0x101000),
(133015,0x101000),(133025,0x101000),(133035,0x100000),(133045,0x100000),
(133055,0x100000),(133065,0x100000),(133075,0x100000),(133085,0x100000),
(133095,0x100000),(133105,0x100000),(133115,0x100000),(133125,0x100000),
(133135,0x100000),(133145,0x100000),(133155,0x100000),(133165,0x100000),
(133175,0x100000),(133185,0x100000),(133195,0x100000),(133205,0x100000),
(133215,0x100000),(133225,0x100000),(133235,0x100000),(133245,0x100000),
(133255,0x100000),(133265,0x100000),(133275,0x100000),(133285,0x100000),
(133295,0x100000),(133305,0x100000),(133315,0x100000),(133325,0x100000),
(133335,0x100000),(133345,0x100000),(133355,0x100000),(133365,0x100000),
(133375,0x100000),(133385,0x100000),(133395,0x100000),(133405,0x100000),
(133415,0x100000),(133425,0x100000),(133435,0x100000),(133445,0x100000),
(133455,0x100000),(133465,0x100000),(133475,0x100000),(133485,0x100000),
(133495,0x100000),(133505,0x100000),(133515,0x100000),(133525,0x100000)] = true := by
  decide +kernel

private def c6_272 : run g6 6 4096 256 cl6 133535 [
(133535,0x100000),(133545,0x100000),(133555,0x100000),(133565,0x100000),
(133575,0x100000),(133585,0x100000),(133595,0x100000),(133605,0x100000),
(133615,0x100000),(133625,0x100000),(133635,0x100000),(133645,0x100000),
(133655,0x100000),(133665,0x100000),(133675,0x100000),(133685,0x100000),
(133695,0x100000),(133705,0x100000),(133715,0x100000),(133725,0x100000),
(133735,0x100000),(133745,0x100000),(133755,0x100000),(133765,0x100000),
(133775,0x100000),(133785,0x100000),(133795,0x100000),(133805,0x100000),
(133815,0x100000),(133825,0x100000),(133835,0x100000),(133845,0x100000),
(133855,0x100000),(133865,0x100000),(133875,0x100000),(133885,0x100000),
(133895,0x100000),(133905,0x100000),(133915,0x100000),(133925,0x100000),
(133935,0x100000),(133945,0x100000),(133955,0x100000),(133965,0x100000),
(133975,0x100000),(133985,0x100000),(133995,0x100000),(134005,0x100000),
(134015,0x100000),(134025,0x100000),(134035,0x100000),(134045,0x100000),
(134055,0x100000),(134065,0x100000),(134075,0x100000),(134085,0x100000),
(134095,0x100000),(134105,0x100000),(134115,0x100000),(134125,0x100000),
(134135,0x100000),(134145,0x100000),(134155,0x100000),(134165,0x100000)] = true := by
  decide +kernel

private def c6_273 : run g6 6 4096 256 cl6 134175 [
(134175,0x100000),(134185,0x100000),(134195,0x100000),(134205,0x100000),
(134215,0x100000),(134225,0x100000),(134235,0x100000),(134245,0x100000),
(134255,0x100000),(134265,0x100000),(134275,0x100000),(134285,0x100000),
(134295,0x100000),(134305,0x100000),(134315,0x100000),(134325,0x100000),
(134335,0x100000),(134345,0x100000),(134355,0x100000),(134365,0x100000),
(134375,0x100000),(134385,0x100000),(134395,0x100000),(134405,0x100000),
(134415,0x100000),(134425,0x100000),(134435,0x100000),(134445,0x100000),
(134455,0x100000),(134465,0x100000),(134475,0x100000),(134485,0x100000),
(134495,0x100000),(134505,0x100000),(134515,0x100000),(134525,0x100000),
(134535,0x100000),(134545,0x100000),(134555,0x100000),(134565,0x100000),
(134575,0x100000),(134585,0x100000),(134595,0x100000),(134605,0x100000),
(134615,0x100000),(134625,0x100000),(134635,0x100000),(134645,0x100000),
(134655,0x100000),(134665,0x100000),(134675,0x100000),(134685,0x100000),
(134695,0x100000),(134705,0x100000),(134715,0x100000),(134725,0x100000),
(134735,0x100000),(134745,0x100000),(134755,0x100000),(134765,0x100000),
(134775,0x100000),(134785,0x100000),(134795,0x100000),(134805,0x100000)] = true := by
  decide +kernel

private def c6_274 : run g6 6 4096 256 cl6 134815 [
(134815,0x100000),(134825,0x100000),(134835,0x100000),(134845,0x100000),
(134855,0x100000),(134865,0x100000),(134875,0x100000),(134885,0x100000),
(134895,0x100000),(134905,0x100000),(134915,0x100000),(134925,0x100000),
(134935,0x100000),(134945,0x100000),(134955,0x100000),(134965,0x100000),
(134975,0x100000),(134985,0x100000),(134995,0x100000),(135005,0x100000),
(135015,0x100000),(135025,0x100000),(135035,0x100000),(135045,0x100000),
(135055,0x100000),(135065,0x100000),(135075,0x100000),(135085,0x100000),
(135095,0x100000),(135105,0x100000),(135115,0x100000),(135125,0x100000),
(135135,0x100000),(135145,0x100000),(135155,0x100000),(135165,0x100000),
(135175,0x100000),(135185,0x100000),(135195,0x100000),(135205,0x100000),
(135215,0x100000),(135225,0x100000),(135235,0x100000),(135245,0x100000),
(135255,0x100000),(135265,0x100000),(135275,0x100000),(135285,0x100000),
(135295,0x100000),(135305,0x100000),(135315,0x100000),(135325,0x100000),
(135335,0x100000),(135345,0x100000),(135355,0x100000),(135365,0x100000),
(135375,0x100000),(135385,0x100000),(135395,0x100000),(135405,0x100000),
(135415,0x100000),(135425,0x100000),(135435,0x100000),(135445,0x100000)] = true := by
  decide +kernel

private def c6_275 : run g6 6 4096 256 cl6 135455 [
(135455,0x100000),(135465,0x100000),(135475,0x100000),(135485,0x100000),
(135495,0x100000),(135505,0x100000),(135515,0x100000),(135525,0x100000),
(135535,0x100000),(135545,0x100000),(135555,0x100000),(135565,0x100000),
(135575,0x100000),(135585,0x100000),(135595,0x100000),(135605,0x100000),
(135615,0x100000),(135625,0x100000),(135635,0x100000),(135645,0x100000),
(135655,0x100000),(135665,0x100000),(135675,0x100000),(135685,0x100000),
(135695,0x100000),(135705,0x100000),(135715,0x100000),(135725,0x100000),
(135735,0x100000),(135745,0x100000),(135755,0x100000),(135765,0x100000),
(135775,0x100000),(135785,0x100000),(135795,0x100000),(135805,0x100000),
(135815,0x100000),(135825,0x100000),(135835,0x100000),(135845,0x100000),
(135855,0x100000),(135865,0x100000),(135875,0x100000),(135885,0x100000),
(135895,0x100000),(135905,0x100000),(135915,0x100000),(135925,0x100000),
(135935,0x100000),(135945,0x100000),(135955,0x100000),(135965,0x100000),
(135975,0x100000),(135985,0x100000),(135995,0x100000),(136005,0x100000),
(136015,0x100000),(136025,0x100000),(136035,0x100000),(136045,0x100000),
(136055,0x100000),(136065,0x100000),(136075,0x100000),(136085,0x100000)] = true := by
  decide +kernel

private def c6_276 : run g6 6 4096 256 cl6 136095 [
(136095,0x100000),(136105,0x100000),(136115,0x100000),(136125,0x100000),
(136135,0x100000),(136145,0x100000),(136155,0x100000),(136165,0x100000),
(136175,0x100000),(136185,0x100000),(136195,0x100000),(136205,0x100000),
(136215,0x100000),(136225,0x100000),(136235,0x100000),(136245,0x100000),
(136255,0x100000),(136265,0x100000),(136275,0x100000),(136285,0x100000),
(136295,0x100000),(136305,0x100000),(136315,0x100000),(136325,0x100000),
(136335,0x100000),(136345,0x100000),(136355,0x100000),(136365,0x100000),
(136375,0x100000),(136385,0x100000),(136395,0x100000),(136405,0x100000),
(136415,0x100000),(136425,0x100000),(136435,0x100000),(136445,0x100000),
(136455,0x100000),(136465,0x100000),(136475,0x100000),(136485,0x100000),
(136495,0x100000),(136505,0x100000),(136515,0x100000),(136525,0x100000),
(136535,0x100000),(136545,0x100000),(136555,0x100000),(136565,0x100000),
(136575,0x100000),(136585,0x100000),(136595,0x100000),(136605,0x100000),
(136615,0x100000),(136625,0x100000),(136635,0x100000),(136645,0x100000),
(136655,0x100000),(136665,0x100000),(136675,0x100000),(136685,0x100000),
(136695,0x100000),(136705,0x100000),(136715,0x100000),(136725,0x100000)] = true := by
  decide +kernel

private def c6_277 : run g6 6 4096 256 cl6 136735 [
(136735,0x100000),(136745,0x100000),(136755,0x100000),(136765,0x100000),
(136775,0x100000),(136785,0x100000),(136795,0x100000),(136805,0x100000),
(136815,0x100000),(136825,0x100000),(136835,0x100000),(136845,0x100000),
(136855,0x100000),(136865,0x100000),(136875,0x100000),(136885,0x100000),
(136895,0x100000),(136905,0x100000),(136915,0x100000),(136925,0x100000),
(136935,0x100000),(136945,0x100000),(136955,0x100000),(136965,0x100000),
(136975,0x100000),(136985,0x100000),(136995,0x100000),(137005,0x100000),
(137015,0x100000),(137025,0x100000),(137035,0x100000),(137045,0x100000),
(137055,0x100000),(137065,0x100000),(137075,0x100000),(137085,0x100000),
(137095,0x100000),(137105,0x100000),(137115,0x100000),(137125,0x100000),
(137135,0x100000),(137145,0x100000),(137155,0x100000),(137165,0x100000),
(137175,0x100000),(137185,0x100000),(137195,0x100000),(137205,0x100000),
(137215,0x100000),(137225,0x100000),(137235,0x100000),(137245,0x100000),
(137255,0x100000),(137265,0x100000),(137275,0x100000),(137285,0x100000),
(137295,0x100000),(137305,0x100000),(137315,0x100000),(137325,0x100000),
(137335,0x100000),(137345,0x100000),(137355,0x100000),(137365,0x100000)] = true := by
  decide +kernel

private def c6_278 : run g6 6 4096 256 cl6 137375 [
(137375,0x100000),(137385,0x100000),(137395,0x100000),(137405,0x100000),
(137415,0x100000),(137425,0x100000),(137435,0x100000),(137445,0x100000),
(137455,0x100000),(137465,0x100000),(137475,0x100000),(137485,0x100000),
(137495,0x100000),(137505,0x100000),(137515,0x100000),(137525,0x100000),
(137535,0x100000),(137545,0x100000),(137555,0x100000),(137565,0x100000),
(137575,0x100000),(137585,0x100000),(137595,0x100000),(137605,0x100000),
(137615,0x100000),(137625,0x100000),(137635,0x100000),(137645,0x100000),
(137655,0x100000),(137665,0x100000),(137675,0x100000),(137685,0x100000),
(137695,0x100000),(137705,0x100000),(137715,0x100000),(137725,0x100000),
(137735,0x100000),(137745,0x100000),(137755,0x100000),(137765,0x100000),
(137775,0x100000),(137785,0x100000),(137795,0x100000),(137805,0x100000),
(137815,0x100000),(137825,0x100000),(137835,0x100000),(137845,0x100000),
(137855,0x100000),(137865,0x100000),(137875,0x100000),(137885,0x100000),
(137895,0x100000),(137905,0x100000),(137915,0x100000),(137925,0x100000),
(137935,0x100000),(137945,0x100000),(137955,0x100000),(137965,0x100000),
(137975,0x100000000),(137985,0x100000000),(137995,0x100000000),(138005,0x100000000)] = true := by
  decide +kernel

private def c6_279 : run g6 6 4096 256 cl6 138015 [
(138015,0x100000000),(138025,0x100000000),(138035,0x100000000),(138045,0x100000000),
(138055,0x100000000),(138065,0x100000000),(138075,0x100000000),(138085,0x100000000),
(138095,0x100000000),(138105,0x100000000),(138115,0x100000000),(138125,0x100000000),
(138135,0x100000000),(138145,0x100000000),(138155,0x100000000),(138165,0x100000000),
(138175,0x100000000),(138185,0x100000000),(138195,0x100000000),(138205,0x100000000),
(138215,0x100000000),(138225,0x100000000),(138235,0x100000000),(138245,0x100000000),
(138255,0x100000000),(138265,0x100000000),(138275,0x100000000),(138285,0x100000000),
(138295,0x100000000),(138305,0x100000000),(138315,0x100000000),(138325,0x100000000),
(138335,0x100000000),(138345,0x100000000),(138355,0x100000000),(138365,0x100000000),
(138375,0x100000000),(138385,0x100000000),(138395,0x100000000),(138405,0x100000000),
(138415,0x100000000),(138425,0x100000000),(138435,0x100000000),(138445,0x100000000),
(138455,0x100000000),(138465,0x100000000),(138475,0x100000000),(138485,0x100000000),
(138495,0x100000000),(138505,0x100000000),(138515,0x100000000),(138525,0x100000000),
(138535,0x100000000),(138545,0x100000000),(138555,0x100000000),(138565,0x100000000),
(138575,0x100000000),(138585,0x100000000),(138595,0x100000000),(138605,0x100000000),
(138615,0x100000000),(138625,0x100000000),(138635,0x100000000),(138645,0x100000000)] = true := by
  decide +kernel

private def c6_280 : run g6 6 4096 256 cl6 138655 [
(138655,0x100000000),(138665,0x100000000),(138675,0x100000000),(138685,0x100000000),
(138695,0x100000000),(138705,0x100000000),(138715,0x100000000),(138725,0x100000000),
(138735,0x100000000),(138745,0x100000000),(138755,0x100000000),(138765,0x100000000),
(138775,0x100000000),(138785,0x100000000),(138795,0x100000000),(138805,0x100000000),
(138815,0x100000000),(138825,0x100000000),(138835,0x100000000),(138845,0x100000000),
(138855,0x100000000),(138865,0x100000000),(138875,0x100000000),(138885,0x100000000),
(138895,0x100000000),(138905,0x100000000),(138915,0x100000000),(138925,0x100000000),
(138935,0x100000000),(138945,0x100000000),(138955,0x100000000),(138965,0x100000000),
(138975,0x100000000),(138985,0x100000000),(138995,0x100000000),(139005,0x100000000),
(139015,0x100000000),(139025,0x100000000),(139035,0x100000000),(139045,0x100000000),
(139055,0x100000000),(139065,0x100000000),(139075,0x100000000),(139085,0x100000000),
(139095,0x100000000),(139105,0x100000000),(139115,0x100000000),(139125,0x100000000),
(139135,0x100000000),(139145,0x100000000),(139155,0x100000000),(139165,0x100000000),
(139175,0x100000000),(139185,0x100000000),(139195,0x100000000),(139205,0x100000000),
(139215,0x100000000),(139225,0x100000000),(139235,0x100000000),(139245,0x100000000),
(139255,0x100000000),(139265,0x100000000),(139275,0x100000000),(139285,0x100000000)] = true := by
  decide +kernel

private def c6_281 : run g6 6 4096 256 cl6 139295 [
(139295,0x100000000),(139305,0x100000000),(139315,0x100000000),(139325,0x100000000),
(139335,0x100000000),(139345,0x100000000),(139355,0x100000000),(139365,0x100000000),
(139375,0x100000000),(139385,0x100000000),(139395,0x100000000),(139405,0x100000000),
(139415,0x100000000),(139425,0x100000000),(139435,0x100000000),(139445,0x100000000),
(139455,0x100000000),(139465,0x100000000),(139475,0x100000000),(139485,0x100000000),
(139495,0x100000000),(139505,0x100000000),(139515,0x100000000),(139525,0x100000000),
(139535,0x100000000),(139545,0x100000000),(139555,0x100000000),(139565,0x100000000),
(139575,0x100000000),(139585,0x100000000),(139595,0x100000000),(139605,0x100000000),
(139615,0x100000000),(139625,0x100000000),(139635,0x100000000),(139645,0x100000000),
(139655,0x100000000),(139665,0x100000000),(139675,0x100000000),(139685,0x100000000),
(139695,0x100000000),(139705,0x100000000),(139715,0x100000000),(139725,0x100000000),
(139735,0x100000000),(139745,0x100000000),(139755,0x100000000),(139765,0x100000000),
(139775,0x100000000),(139785,0x100000000),(139795,0x100000000),(139805,0x100000000),
(139815,0x100000000),(139825,0x100000000),(139835,0x100000000),(139845,0x100000000),
(139855,0x100000000),(139865,0x100000000),(139875,0x100000000),(139885,0x100000000),
(139895,0x100000000),(139905,0x100000000),(139915,0x100000000),(139925,0x100000000)] = true := by
  decide +kernel

private def c6_282 : run g6 6 4096 256 cl6 139935 [
(139935,0x100000000),(139945,0x100000000),(139955,0x100000000),(139965,0x100000000),
(139975,0x100000000),(139985,0x100000000),(139995,0x100000000),(140005,0x100000000),
(140015,0x100000000),(140025,0x100000000),(140035,0x100000000),(140045,0x100000000),
(140055,0x100000000),(140065,0x100000000),(140075,0x100000000),(140085,0x100000000),
(140095,0x100000000),(140105,0x100000000),(140115,0x100000000),(140125,0x100000000),
(140135,0x100000000),(140145,0x100000000),(140155,0x100000000),(140165,0x100000000),
(140175,0x100000000),(140185,0x100000000),(140195,0x100000000),(140205,0x100000000),
(140215,0x100000000),(140225,0x100000000),(140235,0x100000000),(140245,0x100000000),
(140255,0x100000000),(140265,0x100000000),(140275,0x100000000),(140285,0x100000000),
(140295,0x100000000),(140305,0x100000000),(140315,0x100000000),(140325,0x100000000),
(140335,0x100000000),(140345,0x100000000),(140355,0x100000000),(140365,0x100000000),
(140375,0x100000000),(140385,0x100000000),(140395,0x100000000),(140405,0x100000000),
(140415,0x100000000),(140425,0x100000000),(140435,0x100000000),(140445,0x100000000),
(140455,0x100000000),(140465,0x100000000),(140475,0x100000000),(140485,0x100000000),
(140495,0x100000000),(140505,0x100000000),(140515,0x100000000),(140525,0x100000000),
(140535,0x100000000),(140545,0x100000000),(140555,0x100000000),(140565,0x100000000)] = true := by
  decide +kernel

private def c6_283 : run g6 6 4096 256 cl6 140575 [
(140575,0x100000000),(140585,0x100000000),(140595,0x100000000),(140605,0x100000000),
(140615,0x100000000),(140625,0x100000000),(140635,0x100000000),(140645,0x100000000),
(140655,0x100000000),(140665,0x100000000),(140675,0x100000000),(140685,0x100000000),
(140695,0x100000000),(140705,0x100000000),(140715,0x100000000),(140725,0x100000000),
(140735,0x100000000),(140745,0x100000000),(140755,0x100000000),(140765,0x100000000),
(140775,0x100000000),(140785,0x100000000),(140795,0x100000000),(140805,0x100000000),
(140815,0x100000000),(140825,0x100000000),(140835,0x100000000),(140845,0x100000000),
(140855,0x100000000),(140865,0x100000000),(140875,0x100000000),(140885,0x100000000),
(140895,0x100000000),(140905,0x100000000),(140915,0x100000000),(140925,0x100000000),
(140935,0x100000000),(140945,0x100000000),(140955,0x100000000),(140965,0x100000000),
(140975,0x100000000),(140985,0x100000000),(140995,0x100000000),(141005,0x100000000),
(141015,0x100000000),(141025,0x100000000),(141035,0x100000000),(141045,0x100000000),
(141055,0x100000000),(141065,0x100000000),(141075,0x100000000),(141085,0x100000000),
(141095,0x100000000),(141105,0x100000000),(141115,0x100000000),(141125,0x100000000),
(141135,0x100000000),(141145,0x100000000),(141155,0x100000000),(141165,0x100000000),
(141175,0x100000000),(141185,0x100000000),(141195,0x100000000),(141205,0x100000000)] = true := by
  decide +kernel

private def c6_284 : run g6 6 4096 256 cl6 141215 [
(141215,0x100000000),(141225,0x100000000),(141235,0x100000000),(141245,0x100000000),
(141255,0x100000000),(141265,0x100000000),(141275,0x100000000),(141285,0x100000000),
(141295,0x100000000),(141305,0x100000000),(141315,0x100000000),(141325,0x100000000),
(141335,0x100000000),(141345,0x100000000),(141355,0x100000000),(141365,0x100000000),
(141375,0x100000000),(141385,0x100000000),(141395,0x100000000),(141405,0x100000000),
(141415,0x100000000),(141425,0x100000000),(141435,0x100000000),(141445,0x100000000),
(141455,0x100000000),(141465,0x100000000),(141475,0x100000000),(141485,0x100000000),
(141495,0x100000000),(141505,0x100000000),(141515,0x100000000),(141525,0x100000000),
(141535,0x100000000),(141545,0x100000000),(141555,0x100000000),(141565,0x100000000),
(141575,0x100000000),(141585,0x100000000),(141595,0x100000000),(141605,0x100000000),
(141615,0x100000000),(141625,0x100000000),(141635,0x100000000),(141645,0x100000000),
(141655,0x100000000),(141665,0x100000000),(141675,0x100000000),(141685,0x100000000),
(141695,0x100000000),(141705,0x100000000),(141715,0x100000000),(141725,0x100000000),
(141735,0x100000000),(141745,0x100000000),(141755,0x100000000),(141765,0x100000000),
(141775,0x100000000),(141785,0x100000000),(141795,0x100000000),(141805,0x100000000),
(141815,0x100000000),(141825,0x100000000),(141835,0x100000000),(141845,0x100000000)] = true := by
  decide +kernel

private def c6_285 : run g6 6 4096 256 cl6 141855 [
(141855,0x100000000),(141865,0x100000000),(141875,0x100000000),(141885,0x100000000),
(141895,0x100000000),(141905,0x100000000),(141915,0x100000000),(141925,0x100000000),
(141935,0x100000000),(141945,0x100000000),(141955,0x100000000),(141965,0x100000000),
(141975,0x100000000),(141985,0x100000000),(141995,0x100000000),(142005,0x100000000),
(142015,0x100000000),(142025,0x100000000),(142035,0x100000000),(142045,0x100000000),
(142055,0x100000000),(142065,0x100000000),(142075,0x100000000),(142085,0x100000000),
(142095,0x100000000),(142105,0x100000000),(142115,0x100000000),(142125,0x100000000),
(142135,0x100000000),(142145,0x100000000),(142155,0x100000000),(142165,0x100000000),
(142175,0x100000000),(142185,0x100000000),(142195,0x100000000),(142205,0x100000000),
(142215,0x100000000),(142225,0x100000000),(142235,0x100000000),(142245,0x100000000),
(142255,0x100000000),(142265,0x100000000),(142275,0x100000000),(142285,0x100000000),
(142295,0x0),(142305,0x0),(142315,0x0),(142325,0x0),
(142335,0x0),(142345,0x0),(142355,0x0),(142365,0x0),
(142375,0x0),(142385,0x0),(142395,0x0),(142405,0x0),
(142415,0x0),(142425,0x0),(142435,0x0),(142445,0x0),
(142455,0x0),(142465,0x0),(142475,0x0),(142485,0x0)] = true := by
  decide +kernel

private def c6_286 : run g6 6 4096 256 cl6 142495 [
(142495,0x0),(142505,0x0),(142515,0x0),(142525,0x0),
(142535,0x0),(142545,0x0),(142555,0x0),(142565,0x0),
(142575,0x0),(142585,0x0),(142595,0x0),(142605,0x0),
(142615,0x0),(142625,0x0),(142635,0x0),(142645,0x0),
(142655,0x0),(142665,0x0),(142675,0x0),(142685,0x0),
(142695,0x0),(142705,0x0),(142715,0x0),(142725,0x0),
(142735,0x0),(142745,0x0),(142755,0x0),(142765,0x0),
(142775,0x0),(142785,0x0),(142795,0x0),(142805,0x0),
(142815,0x0),(142825,0x0),(142835,0x0),(142845,0x0),
(142855,0x0),(142865,0x0),(142875,0x0),(142885,0x0),
(142895,0x0),(142905,0x0),(142915,0x0),(142925,0x0),
(142935,0x0),(142945,0x0),(142955,0x0),(142965,0x0),
(142975,0x0),(142985,0x0),(142995,0x0),(143005,0x0),
(143015,0x0),(143025,0x0),(143035,0x0),(143045,0x0),
(143055,0x0),(143065,0x0),(143075,0x0),(143085,0x0),
(143095,0x0),(143105,0x0),(143115,0x0),(143125,0x0)] = true := by
  decide +kernel

private def c6_287 : run g6 6 4096 256 cl6 143135 [
(143135,0x0),(143145,0x0),(143155,0x0),(143165,0x0),
(143175,0x0),(143185,0x0),(143195,0x0),(143205,0x0),
(143215,0x0),(143225,0x0),(143235,0x0),(143245,0x0),
(143255,0x0),(143265,0x0),(143275,0x0),(143285,0x0),
(143295,0x0),(143305,0x0),(143315,0x0),(143325,0x0),
(143335,0x0),(143345,0x0),(143355,0x0),(143365,0x0),
(143375,0x0),(143385,0x0),(143395,0x0),(143405,0x0),
(143415,0x0),(143425,0x0),(143435,0x0),(143445,0x0),
(143455,0x0),(143465,0x0),(143475,0x0),(143485,0x0),
(143495,0x0),(143505,0x0),(143515,0x0),(143525,0x0),
(143535,0x0),(143545,0x0),(143555,0x0),(143565,0x0),
(143575,0x0),(143585,0x0),(143595,0x0),(143605,0x0),
(143615,0x0),(143625,0x0),(143635,0x0),(143645,0x0),
(143655,0x0),(143665,0x0),(143675,0x0),(143685,0x0),
(143695,0x0),(143705,0x0),(143715,0x0),(143725,0x0),
(143735,0x0),(143745,0x0),(143755,0x0),(143765,0x0)] = true := by
  decide +kernel

private def c6_288 : run g6 6 4096 256 cl6 143775 [
(143775,0x0),(143785,0x0),(143795,0x0),(143805,0x0),
(143815,0x0),(143825,0x0),(143835,0x0),(143845,0x0),
(143855,0x0),(143865,0x0),(143875,0x0),(143885,0x0),
(143895,0x0),(143905,0x0),(143915,0x0),(143925,0x0),
(143935,0x0),(143945,0x0),(143955,0x0),(143965,0x0),
(143975,0x0),(143985,0x0),(143995,0x0),(144005,0x0),
(144015,0x0),(144025,0x0),(144035,0x0),(144045,0x0),
(144055,0x0),(144065,0x0),(144075,0x0),(144085,0x0),
(144095,0x0),(144105,0x0),(144115,0x0),(144125,0x0),
(144135,0x0),(144145,0x0),(144155,0x0),(144165,0x0),
(144175,0x0),(144185,0x0),(144195,0x0),(144205,0x0),
(144215,0x0),(144225,0x0),(144235,0x0),(144245,0x0),
(144255,0x0),(144265,0x0),(144275,0x0),(144285,0x0),
(144295,0x0),(144305,0x0),(144315,0x0),(144325,0x0),
(144335,0x0),(144345,0x0),(144355,0x0),(144365,0x0),
(144375,0x0),(144385,0x0),(144395,0x0),(144405,0x0)] = true := by
  decide +kernel

private def c6_289 : run g6 6 4096 256 cl6 144415 [
(144415,0x0),(144425,0x0),(144435,0x0),(144445,0x0),
(144455,0x0),(144465,0x0),(144475,0x0),(144485,0x0),
(144495,0x0),(144505,0x0),(144515,0x0),(144525,0x0),
(144535,0x0),(144545,0x0),(144555,0x0),(144565,0x0),
(144575,0x0),(144585,0x0),(144595,0x0),(144605,0x0),
(144615,0x0),(144625,0x0),(144635,0x0),(144645,0x0),
(144655,0x0),(144665,0x0),(144675,0x0),(144685,0x0),
(144695,0x0),(144705,0x0),(144715,0x0),(144725,0x0),
(144735,0x0),(144745,0x0),(144755,0x0),(144765,0x0),
(144775,0x0),(144785,0x0),(144795,0x0),(144805,0x0),
(144815,0x0),(144825,0x0),(144835,0x0),(144845,0x0),
(144855,0x0),(144865,0x0),(144875,0x0),(144885,0x0),
(144895,0x0),(144905,0x0),(144915,0x0),(144925,0x0),
(144935,0x0),(144945,0x0),(144955,0x0),(144965,0x0),
(144975,0x0),(144985,0x0),(144995,0x0),(145005,0x0),
(145015,0x0),(145025,0x0),(145035,0x0),(145045,0x0)] = true := by
  decide +kernel

private def c6_290 : run g6 6 4096 256 cl6 145055 [
(145055,0x0),(145065,0x0),(145075,0x0),(145085,0x0),
(145095,0x0),(145105,0x0),(145115,0x0),(145125,0x0),
(145135,0x0),(145145,0x0),(145155,0x0),(145165,0x0),
(145175,0x0),(145185,0x0),(145195,0x0),(145205,0x0),
(145215,0x0),(145225,0x0),(145235,0x0),(145245,0x0),
(145255,0x0),(145265,0x0),(145275,0x0),(145285,0x0),
(145295,0x0),(145305,0x0),(145315,0x0),(145325,0x0),
(145335,0x0),(145345,0x0),(145355,0x0),(145365,0x0),
(145375,0x0),(145385,0x0),(145395,0x0),(145405,0x0),
(145415,0x0),(145425,0x0),(145435,0x0),(145445,0x0),
(145455,0x0),(145465,0x0),(145475,0x0),(145485,0x0),
(145495,0x0),(145505,0x0),(145515,0x0),(145525,0x0),
(145535,0x0),(145545,0x0),(145555,0x0),(145565,0x0),
(145575,0x0),(145585,0x0),(145595,0x0),(145605,0x0),
(145615,0x0),(145625,0x0),(145635,0x0),(145645,0x0),
(145655,0x0),(145665,0x0),(145675,0x0),(145685,0x0)] = true := by
  decide +kernel

private def c6_291 : run g6 6 4096 256 cl6 145695 [
(145695,0x0),(145705,0x0),(145715,0x0),(145725,0x0),
(145735,0x0),(145745,0x0),(145755,0x0),(145765,0x0),
(145775,0x0),(145785,0x0),(145795,0x0),(145805,0x0),
(145815,0x0),(145825,0x0),(145835,0x0),(145845,0x0),
(145855,0x0),(145865,0x0),(145875,0x0),(145885,0x0),
(145895,0x0),(145905,0x0),(145915,0x0),(145925,0x0),
(145935,0x0),(145945,0x0),(145955,0x0),(145965,0x0),
(145975,0x0),(145985,0x0),(145995,0x0),(146005,0x0),
(146015,0x0),(146025,0x0),(146035,0x0),(146045,0x0),
(146055,0x0),(146065,0x0),(146075,0x0),(146085,0x0),
(146095,0x0),(146105,0x0),(146115,0x0),(146125,0x0),
(146135,0x0),(146145,0x0),(146155,0x0),(146165,0x0),
(146175,0x0),(146185,0x0),(146195,0x0),(146205,0x0),
(146215,0x0),(146225,0x0),(146235,0x0),(146245,0x0),
(146255,0x0),(146265,0x0),(146275,0x0),(146285,0x0),
(146295,0x0),(146305,0x0),(146315,0x0),(146325,0x0)] = true := by
  decide +kernel

private def c6_292 : run g6 6 4096 256 cl6 146335 [
(146335,0x0),(146345,0x0),(146355,0x0),(146365,0x0),
(146375,0x0),(146385,0x0),(146395,0x0),(146405,0x0),
(146415,0x0),(146425,0x0),(146435,0x0),(146445,0x0),
(146455,0x0),(146465,0x0),(146475,0x0),(146485,0x0),
(146495,0x0),(146505,0x0),(146515,0x0),(146525,0x0),
(146535,0x0),(146545,0x0),(146555,0x0),(146565,0x0),
(146575,0x0),(146585,0x0),(146595,0x0),(146605,0x0),
(146615,0x0),(146625,0x0),(146635,0x0),(146645,0x0),
(146655,0x0),(146665,0x0),(146675,0x0),(146685,0x0),
(146695,0x0),(146705,0x0),(146715,0x0),(146725,0x0),
(146735,0x0),(146745,0x0),(146755,0x0),(146765,0x0),
(146775,0x0),(146785,0x0),(146795,0x0),(146805,0x0),
(146815,0x0),(146825,0x0),(146835,0x0),(146845,0x0),
(146855,0x0),(146865,0x0),(146875,0x0),(146885,0x0),
(146895,0x0),(146905,0x0),(146915,0x0),(146925,0x0),
(146935,0x0),(146945,0x0),(146955,0x0),(146965,0x0)] = true := by
  decide +kernel

private def c6_293 : run g6 6 4096 256 cl6 146975 [
(146975,0x0),(146985,0x0),(146995,0x0),(147005,0x0),
(147015,0x0),(147025,0x0),(147035,0x0),(147045,0x0),
(147055,0x0),(147065,0x0),(147075,0x0),(147085,0x0),
(147095,0x0),(147105,0x0),(147115,0x0),(147125,0x0),
(147135,0x0),(147145,0x0),(147155,0x0),(147165,0x0),
(147175,0x0),(147185,0x0),(147195,0x0),(147205,0x0),
(147215,0x0),(147225,0x0),(147235,0x0),(147245,0x0),
(147255,0x0),(147265,0x0),(147275,0x0),(147285,0x0),
(147295,0x0),(147305,0x0),(147315,0x0),(147325,0x0),
(147335,0x0),(147345,0x0),(147355,0x0),(147365,0x0),
(147375,0x0),(147385,0x0),(147395,0x0),(147405,0x0),
(147415,0x0),(147425,0x0),(147435,0x0),(147445,0x0),
(147455,0x0),(147465,0x0),(147475,0x0),(147485,0x0),
(147495,0x0),(147505,0x0),(147515,0x0),(147525,0x0),
(147535,0x0),(147545,0x0),(147555,0x0),(147565,0x0),
(147575,0x0),(147585,0x0),(147595,0x0),(147605,0x0)] = true := by
  decide +kernel

private def c6_294 : run g6 6 4096 256 cl6 147615 [
(147615,0x0),(147625,0x0),(147635,0x0),(147645,0x0),
(147655,0x0),(147665,0x0),(147675,0x0),(147685,0x0),
(147695,0x0),(147705,0x0),(147715,0x0),(147725,0x0),
(147735,0x0),(147745,0x0),(147755,0x0),(147765,0x0),
(147775,0x0),(147785,0x0),(147795,0x0),(147805,0x0),
(147815,0x0),(147825,0x0),(147835,0x0),(147845,0x0),
(147855,0x0),(147865,0x0),(147875,0x0),(147885,0x0),
(147895,0x0),(147905,0x0),(147915,0x0),(147925,0x0),
(147935,0x0),(147945,0x0),(147955,0x0),(147965,0x0),
(147975,0x0),(147985,0x0),(147995,0x0),(148005,0x0),
(148015,0x0),(148025,0x0),(148035,0x0),(148045,0x0),
(148055,0x0),(148065,0x0),(148075,0x0),(148085,0x0),
(148095,0x0),(148105,0x0),(148115,0x0),(148125,0x0),
(148135,0x0),(148145,0x0),(148155,0x0),(148165,0x0),
(148175,0x0),(148185,0x0),(148195,0x0),(148205,0x0),
(148215,0x0),(148225,0x0),(148235,0x0),(148245,0x0)] = true := by
  decide +kernel

private def c6_295 : run g6 6 4096 256 cl6 148255 [
(148255,0x0),(148265,0x0),(148275,0x0),(148285,0x0),
(148295,0x0),(148305,0x0),(148315,0x0),(148325,0x0),
(148335,0x0),(148345,0x0),(148355,0x0),(148365,0x0),
(148375,0x0),(148385,0x0),(148395,0x0),(148405,0x0),
(148415,0x0),(148425,0x0),(148435,0x0),(148445,0x0),
(148455,0x0),(148465,0x0),(148475,0x0),(148485,0x0),
(148495,0x0),(148505,0x0),(148515,0x0),(148525,0x0),
(148535,0x0),(148545,0x0),(148555,0x0),(148565,0x0),
(148575,0x0),(148585,0x0),(148595,0x0),(148605,0x0),
(148615,0x0),(148625,0x0),(148635,0x0),(148645,0x0),
(148655,0x0),(148665,0x0),(148675,0x0),(148685,0x0),
(148695,0x0),(148705,0x0),(148715,0x0),(148725,0x0),
(148735,0x0),(148745,0x0),(148755,0x0),(148765,0x0),
(148775,0x0),(148785,0x0),(148795,0x0),(148805,0x0),
(148815,0x0),(148825,0x0),(148835,0x0),(148845,0x0),
(148855,0x0),(148865,0x0),(148875,0x0),(148885,0x0)] = true := by
  decide +kernel

private def c6_296 : run g6 6 4096 256 cl6 148895 [
(148895,0x0),(148905,0x0),(148915,0x0),(148925,0x0),
(148935,0x0),(148945,0x0),(148955,0x0),(148965,0x0),
(148975,0x0),(148985,0x0),(148995,0x0),(149005,0x0),
(149015,0x0),(149025,0x0),(149035,0x0),(149045,0x0),
(149055,0x0),(149065,0x0),(149075,0x0),(149085,0x0),
(149095,0x0),(149105,0x0),(149115,0x0),(149125,0x0),
(149135,0x0),(149145,0x0),(149155,0x0),(149165,0x0),
(149175,0x0),(149185,0x0),(149195,0x0),(149205,0x0),
(149215,0x0),(149225,0x0),(149235,0x0),(149245,0x0),
(149255,0x0),(149265,0x0),(149275,0x0),(149285,0x0),
(149295,0x0),(149305,0x0),(149315,0x0),(149325,0x0),
(149335,0x0),(149345,0x0),(149355,0x0),(149365,0x0),
(149375,0x0),(149385,0x0),(149395,0x0),(149405,0x0),
(149415,0x0),(149425,0x0),(149435,0x0),(149445,0x0),
(149455,0x0),(149465,0x0),(149475,0x0),(149485,0x0),
(149495,0x0),(149505,0x0),(149515,0x0),(149525,0x0)] = true := by
  decide +kernel

private def c6_297 : run g6 6 4096 256 cl6 149535 [
(149535,0x0),(149545,0x0),(149555,0x0),(149565,0x0),
(149575,0x0),(149585,0x0),(149595,0x0),(149605,0x0),
(149615,0x0),(149625,0x0),(149635,0x0),(149645,0x0),
(149655,0x0),(149665,0x0),(149675,0x0),(149685,0x0),
(149695,0x0),(149705,0x0),(149715,0x0),(149725,0x0),
(149735,0x0),(149745,0x0),(149755,0x0),(149765,0x0),
(149775,0x0),(149785,0x0),(149795,0x0),(149805,0x0),
(149815,0x0),(149825,0x0),(149835,0x0),(149845,0x0),
(149855,0x0),(149865,0x0),(149875,0x0),(149885,0x0),
(149895,0x0),(149905,0x0),(149915,0x0),(149925,0x0),
(149935,0x0),(149945,0x0),(149955,0x0),(149965,0x0),
(149975,0x0),(149985,0x0),(149995,0x0),(150005,0x0),
(150015,0x0),(150025,0x0),(150035,0x0),(150045,0x0),
(150055,0x0),(150065,0x0),(150075,0x0),(150085,0x0),
(150095,0x0),(150105,0x0),(150115,0x0),(150125,0x0),
(150135,0x0),(150145,0x0),(150155,0x0),(150165,0x0)] = true := by
  decide +kernel

private def c6_298 : run g6 6 4096 256 cl6 150175 [
(150175,0x0),(150185,0x0),(150195,0x0),(150205,0x0),
(150215,0x0),(150225,0x0),(150235,0x0),(150245,0x0),
(150255,0x0),(150265,0x0),(150275,0x0),(150285,0x0),
(150295,0x0),(150305,0x0),(150315,0x0),(150325,0x0),
(150335,0x0),(150345,0x0),(150355,0x0),(150365,0x0),
(150375,0x0),(150385,0x0),(150395,0x0),(150405,0x0),
(150415,0x0),(150425,0x0),(150435,0x0),(150445,0x0),
(150455,0x0),(150465,0x0),(150475,0x0),(150485,0x0),
(150495,0x0),(150505,0x0),(150515,0x0),(150525,0x0),
(150535,0x0),(150545,0x0),(150555,0x0),(150565,0x0),
(150575,0x0),(150585,0x0),(150595,0x0),(150605,0x0),
(150615,0x0),(150625,0x0),(150635,0x0),(150645,0x0),
(150655,0x0),(150665,0x0),(150675,0x0),(150685,0x0),
(150695,0x0),(150705,0x0),(150715,0x0),(150725,0x0),
(150735,0x0),(150745,0x0),(150755,0x0),(150765,0x0),
(150775,0x0),(150785,0x0),(150795,0x0),(150805,0x0)] = true := by
  decide +kernel

private def c6_299 : run g6 6 4096 256 cl6 150815 [
(150815,0x0),(150825,0x0),(150835,0x0),(150845,0x0),
(150855,0x0),(150865,0x0),(150875,0x0),(150885,0x0),
(150895,0x0),(150905,0x0),(150915,0x0),(150925,0x0),
(150935,0x0),(150945,0x0),(150955,0x0),(150965,0x0),
(150975,0x0),(150985,0x0),(150995,0x0),(151005,0x0),
(151015,0x0),(151025,0x0),(151035,0x0),(151045,0x0),
(151055,0x0),(151065,0x0),(151075,0x0),(151085,0x0),
(151095,0x0),(151105,0x0),(151115,0x0),(151125,0x0),
(151135,0x0),(151145,0x0),(151155,0x0),(151165,0x0),
(151175,0x0),(151185,0x0),(151195,0x0),(151205,0x0),
(151215,0x0),(151225,0x0),(151235,0x0),(151245,0x0),
(151255,0x0),(151265,0x0),(151275,0x0),(151285,0x0),
(151295,0x0),(151305,0x0),(151315,0x0),(151325,0x0),
(151335,0x0),(151345,0x0),(151355,0x0),(151365,0x0),
(151375,0x0),(151385,0x0),(151395,0x0),(151405,0x0),
(151415,0x0),(151425,0x0),(151435,0x0),(151445,0x0)] = true := by
  decide +kernel

private def c6_300 : run g6 6 4096 256 cl6 151455 [
(151455,0x0),(151465,0x0),(151475,0x0),(151485,0x0),
(151495,0x0),(151505,0x0),(151515,0x0),(151525,0x0),
(151535,0x0),(151545,0x0),(151555,0x0),(151565,0x0),
(151575,0x0),(151585,0x0),(151595,0x0),(151605,0x0),
(151615,0x0),(151625,0x0),(151635,0x0),(151645,0x0),
(151655,0x0),(151665,0x0),(151675,0x0),(151685,0x0),
(151695,0x0),(151705,0x0),(151715,0x0),(151725,0x0),
(151735,0x0),(151745,0x0),(151755,0x0),(151765,0x0),
(151775,0x0),(151785,0x0),(151795,0x0),(151805,0x0),
(151815,0x0),(151825,0x0),(151835,0x0),(151845,0x0),
(151855,0x0),(151865,0x0),(151875,0x0),(151885,0x0),
(151895,0x0),(151905,0x0),(151915,0x0),(151925,0x0),
(151935,0x0),(151945,0x0),(151955,0x0),(151965,0x0),
(151975,0x0),(151985,0x0),(151995,0x0),(152005,0x0),
(152015,0x0),(152025,0x0),(152035,0x0),(152045,0x0),
(152055,0x0),(152065,0x0),(152075,0x0),(152085,0x0)] = true := by
  decide +kernel

private def c6_301 : run g6 6 4096 256 cl6 152095 [
(152095,0x0),(152105,0x0),(152115,0x0),(152125,0x0),
(152135,0x0),(152145,0x0),(152155,0x0),(152165,0x0),
(152175,0x0),(152185,0x0),(152195,0x0),(152205,0x0),
(152215,0x0),(152225,0x0),(152235,0x0),(152245,0x0),
(152255,0x0),(152265,0x0),(152275,0x0),(152285,0x0),
(152295,0x0),(152305,0x0),(152315,0x0),(152325,0x0),
(152335,0x0),(152345,0x0),(152355,0x0),(152365,0x0),
(152375,0x0),(152385,0x0),(152395,0x0),(152405,0x0),
(152415,0x0),(152425,0x0),(152435,0x0),(152445,0x0),
(152455,0x0),(152465,0x0),(152475,0x0),(152485,0x0),
(152495,0x0),(152505,0x0),(152515,0x0),(152525,0x0),
(152535,0x0),(152545,0x0),(152555,0x0),(152565,0x0),
(152575,0x0),(152585,0x0),(152595,0x0),(152605,0x0),
(152615,0x0),(152625,0x0),(152635,0x0),(152645,0x0),
(152655,0x0),(152665,0x0),(152675,0x0),(152685,0x0),
(152695,0x0),(152705,0x0),(152715,0x0),(152725,0x0)] = true := by
  decide +kernel

private def c6_302 : run g6 6 4096 256 cl6 152735 [
(152735,0x0),(152745,0x0),(152755,0x0),(152765,0x0),
(152775,0x0),(152785,0x0),(152795,0x0),(152805,0x0)] = true := by
  decide +kernel

private theorem q6_0 {d : ℕ} (hd10 : d % 10 = 5) (hl : 10005 ≤ d) (hd : d < 11445) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 10725 with hx0_12 | hx0_12
  · rcases Nat.lt_or_ge d 10365 with hx0_6 | hx0_6
    · rcases Nat.lt_or_ge d 10125 with hx0_3 | hx0_3
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10005 + 10 * k := ⟨(d - 10005) / 10, by omega, by omega⟩
        exact run_sound _ 10005 k c6_0 hk
      · rcases Nat.lt_or_ge d 10245 with hx1_3 | hx1_3
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10125 + 10 * k := ⟨(d - 10125) / 10, by omega, by omega⟩
          exact run_sound _ 10125 k c6_1 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10245 + 10 * k := ⟨(d - 10245) / 10, by omega, by omega⟩
          exact run_sound _ 10245 k c6_2 hk
    · rcases Nat.lt_or_ge d 10485 with hx3_6 | hx3_6
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10365 + 10 * k := ⟨(d - 10365) / 10, by omega, by omega⟩
        exact run_sound _ 10365 k c6_3 hk
      · rcases Nat.lt_or_ge d 10605 with hx4_6 | hx4_6
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10485 + 10 * k := ⟨(d - 10485) / 10, by omega, by omega⟩
          exact run_sound _ 10485 k c6_4 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10605 + 10 * k := ⟨(d - 10605) / 10, by omega, by omega⟩
          exact run_sound _ 10605 k c6_5 hk
  · rcases Nat.lt_or_ge d 11085 with hx6_12 | hx6_12
    · rcases Nat.lt_or_ge d 10845 with hx6_9 | hx6_9
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10725 + 10 * k := ⟨(d - 10725) / 10, by omega, by omega⟩
        exact run_sound _ 10725 k c6_6 hk
      · rcases Nat.lt_or_ge d 10965 with hx7_9 | hx7_9
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10845 + 10 * k := ⟨(d - 10845) / 10, by omega, by omega⟩
          exact run_sound _ 10845 k c6_7 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 10965 + 10 * k := ⟨(d - 10965) / 10, by omega, by omega⟩
          exact run_sound _ 10965 k c6_8 hk
    · rcases Nat.lt_or_ge d 11205 with hx9_12 | hx9_12
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11085 + 10 * k := ⟨(d - 11085) / 10, by omega, by omega⟩
        exact run_sound _ 11085 k c6_9 hk
      · rcases Nat.lt_or_ge d 11325 with hx10_12 | hx10_12
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11205 + 10 * k := ⟨(d - 11205) / 10, by omega, by omega⟩
          exact run_sound _ 11205 k c6_10 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11325 + 10 * k := ⟨(d - 11325) / 10, by omega, by omega⟩
          exact run_sound _ 11325 k c6_11 hk

private theorem q6_1 {d : ℕ} (hd10 : d % 10 = 5) (hl : 11445 ≤ d) (hd : d < 12905) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 12165 with hx12_24 | hx12_24
  · rcases Nat.lt_or_ge d 11805 with hx12_18 | hx12_18
    · rcases Nat.lt_or_ge d 11565 with hx12_15 | hx12_15
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11445 + 10 * k := ⟨(d - 11445) / 10, by omega, by omega⟩
        exact run_sound _ 11445 k c6_12 hk
      · rcases Nat.lt_or_ge d 11685 with hx13_15 | hx13_15
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11565 + 10 * k := ⟨(d - 11565) / 10, by omega, by omega⟩
          exact run_sound _ 11565 k c6_13 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11685 + 10 * k := ⟨(d - 11685) / 10, by omega, by omega⟩
          exact run_sound _ 11685 k c6_14 hk
    · rcases Nat.lt_or_ge d 11925 with hx15_18 | hx15_18
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11805 + 10 * k := ⟨(d - 11805) / 10, by omega, by omega⟩
        exact run_sound _ 11805 k c6_15 hk
      · rcases Nat.lt_or_ge d 12045 with hx16_18 | hx16_18
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 11925 + 10 * k := ⟨(d - 11925) / 10, by omega, by omega⟩
          exact run_sound _ 11925 k c6_16 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 12045 + 10 * k := ⟨(d - 12045) / 10, by omega, by omega⟩
          exact run_sound _ 12045 k c6_17 hk
  · rcases Nat.lt_or_ge d 12525 with hx18_24 | hx18_24
    · rcases Nat.lt_or_ge d 12285 with hx18_21 | hx18_21
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 12165 + 10 * k := ⟨(d - 12165) / 10, by omega, by omega⟩
        exact run_sound _ 12165 k c6_18 hk
      · rcases Nat.lt_or_ge d 12405 with hx19_21 | hx19_21
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 12285 + 10 * k := ⟨(d - 12285) / 10, by omega, by omega⟩
          exact run_sound _ 12285 k c6_19 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 12405 + 10 * k := ⟨(d - 12405) / 10, by omega, by omega⟩
          exact run_sound _ 12405 k c6_20 hk
    · rcases Nat.lt_or_ge d 12645 with hx21_24 | hx21_24
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 12 ∧ d = 12525 + 10 * k := ⟨(d - 12525) / 10, by omega, by omega⟩
        exact run_sound _ 12525 k c6_21 hk
      · rcases Nat.lt_or_ge d 12775 with hx22_24 | hx22_24
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 12645 + 10 * k := ⟨(d - 12645) / 10, by omega, by omega⟩
          exact run_sound _ 12645 k c6_22 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 12775 + 10 * k := ⟨(d - 12775) / 10, by omega, by omega⟩
          exact run_sound _ 12775 k c6_23 hk

private theorem q6_2 {d : ℕ} (hd10 : d % 10 = 5) (hl : 12905 ≤ d) (hd : d < 14465) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 13685 with hx24_36 | hx24_36
  · rcases Nat.lt_or_ge d 13295 with hx24_30 | hx24_30
    · rcases Nat.lt_or_ge d 13035 with hx24_27 | hx24_27
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 12905 + 10 * k := ⟨(d - 12905) / 10, by omega, by omega⟩
        exact run_sound _ 12905 k c6_24 hk
      · rcases Nat.lt_or_ge d 13165 with hx25_27 | hx25_27
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13035 + 10 * k := ⟨(d - 13035) / 10, by omega, by omega⟩
          exact run_sound _ 13035 k c6_25 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13165 + 10 * k := ⟨(d - 13165) / 10, by omega, by omega⟩
          exact run_sound _ 13165 k c6_26 hk
    · rcases Nat.lt_or_ge d 13425 with hx27_30 | hx27_30
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13295 + 10 * k := ⟨(d - 13295) / 10, by omega, by omega⟩
        exact run_sound _ 13295 k c6_27 hk
      · rcases Nat.lt_or_ge d 13555 with hx28_30 | hx28_30
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13425 + 10 * k := ⟨(d - 13425) / 10, by omega, by omega⟩
          exact run_sound _ 13425 k c6_28 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13555 + 10 * k := ⟨(d - 13555) / 10, by omega, by omega⟩
          exact run_sound _ 13555 k c6_29 hk
  · rcases Nat.lt_or_ge d 14075 with hx30_36 | hx30_36
    · rcases Nat.lt_or_ge d 13815 with hx30_33 | hx30_33
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13685 + 10 * k := ⟨(d - 13685) / 10, by omega, by omega⟩
        exact run_sound _ 13685 k c6_30 hk
      · rcases Nat.lt_or_ge d 13945 with hx31_33 | hx31_33
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13815 + 10 * k := ⟨(d - 13815) / 10, by omega, by omega⟩
          exact run_sound _ 13815 k c6_31 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 13945 + 10 * k := ⟨(d - 13945) / 10, by omega, by omega⟩
          exact run_sound _ 13945 k c6_32 hk
    · rcases Nat.lt_or_ge d 14205 with hx33_36 | hx33_36
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14075 + 10 * k := ⟨(d - 14075) / 10, by omega, by omega⟩
        exact run_sound _ 14075 k c6_33 hk
      · rcases Nat.lt_or_ge d 14335 with hx34_36 | hx34_36
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14205 + 10 * k := ⟨(d - 14205) / 10, by omega, by omega⟩
          exact run_sound _ 14205 k c6_34 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14335 + 10 * k := ⟨(d - 14335) / 10, by omega, by omega⟩
          exact run_sound _ 14335 k c6_35 hk

private theorem q6_3 {d : ℕ} (hd10 : d % 10 = 5) (hl : 14465 ≤ d) (hd : d < 16115) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 15275 with hx36_48 | hx36_48
  · rcases Nat.lt_or_ge d 14855 with hx36_42 | hx36_42
    · rcases Nat.lt_or_ge d 14595 with hx36_39 | hx36_39
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14465 + 10 * k := ⟨(d - 14465) / 10, by omega, by omega⟩
        exact run_sound _ 14465 k c6_36 hk
      · rcases Nat.lt_or_ge d 14725 with hx37_39 | hx37_39
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14595 + 10 * k := ⟨(d - 14595) / 10, by omega, by omega⟩
          exact run_sound _ 14595 k c6_37 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 13 ∧ d = 14725 + 10 * k := ⟨(d - 14725) / 10, by omega, by omega⟩
          exact run_sound _ 14725 k c6_38 hk
    · rcases Nat.lt_or_ge d 14995 with hx39_42 | hx39_42
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 14855 + 10 * k := ⟨(d - 14855) / 10, by omega, by omega⟩
        exact run_sound _ 14855 k c6_39 hk
      · rcases Nat.lt_or_ge d 15135 with hx40_42 | hx40_42
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 14995 + 10 * k := ⟨(d - 14995) / 10, by omega, by omega⟩
          exact run_sound _ 14995 k c6_40 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15135 + 10 * k := ⟨(d - 15135) / 10, by omega, by omega⟩
          exact run_sound _ 15135 k c6_41 hk
  · rcases Nat.lt_or_ge d 15695 with hx42_48 | hx42_48
    · rcases Nat.lt_or_ge d 15415 with hx42_45 | hx42_45
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15275 + 10 * k := ⟨(d - 15275) / 10, by omega, by omega⟩
        exact run_sound _ 15275 k c6_42 hk
      · rcases Nat.lt_or_ge d 15555 with hx43_45 | hx43_45
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15415 + 10 * k := ⟨(d - 15415) / 10, by omega, by omega⟩
          exact run_sound _ 15415 k c6_43 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15555 + 10 * k := ⟨(d - 15555) / 10, by omega, by omega⟩
          exact run_sound _ 15555 k c6_44 hk
    · rcases Nat.lt_or_ge d 15835 with hx45_48 | hx45_48
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15695 + 10 * k := ⟨(d - 15695) / 10, by omega, by omega⟩
        exact run_sound _ 15695 k c6_45 hk
      · rcases Nat.lt_or_ge d 15975 with hx46_48 | hx46_48
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15835 + 10 * k := ⟨(d - 15835) / 10, by omega, by omega⟩
          exact run_sound _ 15835 k c6_46 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 15975 + 10 * k := ⟨(d - 15975) / 10, by omega, by omega⟩
          exact run_sound _ 15975 k c6_47 hk

private theorem q6_4 {d : ℕ} (hd10 : d % 10 = 5) (hl : 16115 ≤ d) (hd : d < 17905) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 16995 with hx48_60 | hx48_60
  · rcases Nat.lt_or_ge d 16545 with hx48_54 | hx48_54
    · rcases Nat.lt_or_ge d 16255 with hx48_51 | hx48_51
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 16115 + 10 * k := ⟨(d - 16115) / 10, by omega, by omega⟩
        exact run_sound _ 16115 k c6_48 hk
      · rcases Nat.lt_or_ge d 16395 with hx49_51 | hx49_51
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 14 ∧ d = 16255 + 10 * k := ⟨(d - 16255) / 10, by omega, by omega⟩
          exact run_sound _ 16255 k c6_49 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 16395 + 10 * k := ⟨(d - 16395) / 10, by omega, by omega⟩
          exact run_sound _ 16395 k c6_50 hk
    · rcases Nat.lt_or_ge d 16695 with hx51_54 | hx51_54
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 16545 + 10 * k := ⟨(d - 16545) / 10, by omega, by omega⟩
        exact run_sound _ 16545 k c6_51 hk
      · rcases Nat.lt_or_ge d 16845 with hx52_54 | hx52_54
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 16695 + 10 * k := ⟨(d - 16695) / 10, by omega, by omega⟩
          exact run_sound _ 16695 k c6_52 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 16845 + 10 * k := ⟨(d - 16845) / 10, by omega, by omega⟩
          exact run_sound _ 16845 k c6_53 hk
  · rcases Nat.lt_or_ge d 17445 with hx54_60 | hx54_60
    · rcases Nat.lt_or_ge d 17145 with hx54_57 | hx54_57
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 16995 + 10 * k := ⟨(d - 16995) / 10, by omega, by omega⟩
        exact run_sound _ 16995 k c6_54 hk
      · rcases Nat.lt_or_ge d 17295 with hx55_57 | hx55_57
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 17145 + 10 * k := ⟨(d - 17145) / 10, by omega, by omega⟩
          exact run_sound _ 17145 k c6_55 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 17295 + 10 * k := ⟨(d - 17295) / 10, by omega, by omega⟩
          exact run_sound _ 17295 k c6_56 hk
    · rcases Nat.lt_or_ge d 17595 with hx57_60 | hx57_60
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 17445 + 10 * k := ⟨(d - 17445) / 10, by omega, by omega⟩
        exact run_sound _ 17445 k c6_57 hk
      · rcases Nat.lt_or_ge d 17745 with hx58_60 | hx58_60
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ d = 17595 + 10 * k := ⟨(d - 17595) / 10, by omega, by omega⟩
          exact run_sound _ 17595 k c6_58 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 17745 + 10 * k := ⟨(d - 17745) / 10, by omega, by omega⟩
          exact run_sound _ 17745 k c6_59 hk

private theorem q6_5 {d : ℕ} (hd10 : d % 10 = 5) (hl : 17905 ≤ d) (hd : d < 19905) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 18875 with hx60_72 | hx60_72
  · rcases Nat.lt_or_ge d 18385 with hx60_66 | hx60_66
    · rcases Nat.lt_or_ge d 18065 with hx60_63 | hx60_63
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 17905 + 10 * k := ⟨(d - 17905) / 10, by omega, by omega⟩
        exact run_sound _ 17905 k c6_60 hk
      · rcases Nat.lt_or_ge d 18225 with hx61_63 | hx61_63
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 18065 + 10 * k := ⟨(d - 18065) / 10, by omega, by omega⟩
          exact run_sound _ 18065 k c6_61 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 18225 + 10 * k := ⟨(d - 18225) / 10, by omega, by omega⟩
          exact run_sound _ 18225 k c6_62 hk
    · rcases Nat.lt_or_ge d 18545 with hx63_66 | hx63_66
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 18385 + 10 * k := ⟨(d - 18385) / 10, by omega, by omega⟩
        exact run_sound _ 18385 k c6_63 hk
      · rcases Nat.lt_or_ge d 18705 with hx64_66 | hx64_66
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 16 ∧ d = 18545 + 10 * k := ⟨(d - 18545) / 10, by omega, by omega⟩
          exact run_sound _ 18545 k c6_64 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 18705 + 10 * k := ⟨(d - 18705) / 10, by omega, by omega⟩
          exact run_sound _ 18705 k c6_65 hk
  · rcases Nat.lt_or_ge d 19385 with hx66_72 | hx66_72
    · rcases Nat.lt_or_ge d 19045 with hx66_69 | hx66_69
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 18875 + 10 * k := ⟨(d - 18875) / 10, by omega, by omega⟩
        exact run_sound _ 18875 k c6_66 hk
      · rcases Nat.lt_or_ge d 19215 with hx67_69 | hx67_69
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 19045 + 10 * k := ⟨(d - 19045) / 10, by omega, by omega⟩
          exact run_sound _ 19045 k c6_67 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 19215 + 10 * k := ⟨(d - 19215) / 10, by omega, by omega⟩
          exact run_sound _ 19215 k c6_68 hk
    · rcases Nat.lt_or_ge d 19555 with hx69_72 | hx69_72
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 19385 + 10 * k := ⟨(d - 19385) / 10, by omega, by omega⟩
        exact run_sound _ 19385 k c6_69 hk
      · rcases Nat.lt_or_ge d 19725 with hx70_72 | hx70_72
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 17 ∧ d = 19555 + 10 * k := ⟨(d - 19555) / 10, by omega, by omega⟩
          exact run_sound _ 19555 k c6_70 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 19725 + 10 * k := ⟨(d - 19725) / 10, by omega, by omega⟩
          exact run_sound _ 19725 k c6_71 hk

private theorem q6_6 {d : ℕ} (hd10 : d % 10 = 5) (hl : 19905 ≤ d) (hd : d < 22225) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 21015 with hx72_84 | hx72_84
  · rcases Nat.lt_or_ge d 20445 with hx72_78 | hx72_78
    · rcases Nat.lt_or_ge d 20085 with hx72_75 | hx72_75
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 19905 + 10 * k := ⟨(d - 19905) / 10, by omega, by omega⟩
        exact run_sound _ 19905 k c6_72 hk
      · rcases Nat.lt_or_ge d 20265 with hx73_75 | hx73_75
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 20085 + 10 * k := ⟨(d - 20085) / 10, by omega, by omega⟩
          exact run_sound _ 20085 k c6_73 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 18 ∧ d = 20265 + 10 * k := ⟨(d - 20265) / 10, by omega, by omega⟩
          exact run_sound _ 20265 k c6_74 hk
    · rcases Nat.lt_or_ge d 20635 with hx75_78 | hx75_78
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 20445 + 10 * k := ⟨(d - 20445) / 10, by omega, by omega⟩
        exact run_sound _ 20445 k c6_75 hk
      · rcases Nat.lt_or_ge d 20825 with hx76_78 | hx76_78
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 20635 + 10 * k := ⟨(d - 20635) / 10, by omega, by omega⟩
          exact run_sound _ 20635 k c6_76 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 20825 + 10 * k := ⟨(d - 20825) / 10, by omega, by omega⟩
          exact run_sound _ 20825 k c6_77 hk
  · rcases Nat.lt_or_ge d 21605 with hx78_84 | hx78_84
    · rcases Nat.lt_or_ge d 21205 with hx78_81 | hx78_81
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 19 ∧ d = 21015 + 10 * k := ⟨(d - 21015) / 10, by omega, by omega⟩
        exact run_sound _ 21015 k c6_78 hk
      · rcases Nat.lt_or_ge d 21405 with hx79_81 | hx79_81
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 21205 + 10 * k := ⟨(d - 21205) / 10, by omega, by omega⟩
          exact run_sound _ 21205 k c6_79 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 21405 + 10 * k := ⟨(d - 21405) / 10, by omega, by omega⟩
          exact run_sound _ 21405 k c6_80 hk
    · rcases Nat.lt_or_ge d 21805 with hx81_84 | hx81_84
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 20 ∧ d = 21605 + 10 * k := ⟨(d - 21605) / 10, by omega, by omega⟩
        exact run_sound _ 21605 k c6_81 hk
      · rcases Nat.lt_or_ge d 22015 with hx82_84 | hx82_84
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 21805 + 10 * k := ⟨(d - 21805) / 10, by omega, by omega⟩
          exact run_sound _ 21805 k c6_82 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 21 ∧ d = 22015 + 10 * k := ⟨(d - 22015) / 10, by omega, by omega⟩
          exact run_sound _ 22015 k c6_83 hk

private theorem q6_7 {d : ℕ} (hd10 : d % 10 = 5) (hl : 22225 ≤ d) (hd : d < 25155) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 23585 with hx84_96 | hx84_96
  · rcases Nat.lt_or_ge d 22885 with hx84_90 | hx84_90
    · rcases Nat.lt_or_ge d 22445 with hx84_87 | hx84_87
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 22225 + 10 * k := ⟨(d - 22225) / 10, by omega, by omega⟩
        exact run_sound _ 22225 k c6_84 hk
      · rcases Nat.lt_or_ge d 22665 with hx85_87 | hx85_87
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 22445 + 10 * k := ⟨(d - 22445) / 10, by omega, by omega⟩
          exact run_sound _ 22445 k c6_85 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 22 ∧ d = 22665 + 10 * k := ⟨(d - 22665) / 10, by omega, by omega⟩
          exact run_sound _ 22665 k c6_86 hk
    · rcases Nat.lt_or_ge d 23115 with hx87_90 | hx87_90
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 22885 + 10 * k := ⟨(d - 22885) / 10, by omega, by omega⟩
        exact run_sound _ 22885 k c6_87 hk
      · rcases Nat.lt_or_ge d 23345 with hx88_90 | hx88_90
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 23 ∧ d = 23115 + 10 * k := ⟨(d - 23115) / 10, by omega, by omega⟩
          exact run_sound _ 23115 k c6_88 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 24 ∧ d = 23345 + 10 * k := ⟨(d - 23345) / 10, by omega, by omega⟩
          exact run_sound _ 23345 k c6_89 hk
  · rcases Nat.lt_or_ge d 24345 with hx90_96 | hx90_96
    · rcases Nat.lt_or_ge d 23835 with hx90_93 | hx90_93
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 23585 + 10 * k := ⟨(d - 23585) / 10, by omega, by omega⟩
        exact run_sound _ 23585 k c6_90 hk
      · rcases Nat.lt_or_ge d 24085 with hx91_93 | hx91_93
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 25 ∧ d = 23835 + 10 * k := ⟨(d - 23835) / 10, by omega, by omega⟩
          exact run_sound _ 23835 k c6_91 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 24085 + 10 * k := ⟨(d - 24085) / 10, by omega, by omega⟩
          exact run_sound _ 24085 k c6_92 hk
    · rcases Nat.lt_or_ge d 24605 with hx93_96 | hx93_96
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 26 ∧ d = 24345 + 10 * k := ⟨(d - 24345) / 10, by omega, by omega⟩
        exact run_sound _ 24345 k c6_93 hk
      · rcases Nat.lt_or_ge d 24875 with hx94_96 | hx94_96
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 27 ∧ d = 24605 + 10 * k := ⟨(d - 24605) / 10, by omega, by omega⟩
          exact run_sound _ 24605 k c6_94 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 28 ∧ d = 24875 + 10 * k := ⟨(d - 24875) / 10, by omega, by omega⟩
          exact run_sound _ 24875 k c6_95 hk

private theorem q6_8 {d : ℕ} (hd10 : d % 10 = 5) (hl : 25155 ≤ d) (hd : d < 29405) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 27045 with hx96_108 | hx96_108
  · rcases Nat.lt_or_ge d 26055 with hx96_102 | hx96_102
    · rcases Nat.lt_or_ge d 25445 with hx96_99 | hx96_99
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 29 ∧ d = 25155 + 10 * k := ⟨(d - 25155) / 10, by omega, by omega⟩
        exact run_sound _ 25155 k c6_96 hk
      · rcases Nat.lt_or_ge d 25745 with hx97_99 | hx97_99
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 30 ∧ d = 25445 + 10 * k := ⟨(d - 25445) / 10, by omega, by omega⟩
          exact run_sound _ 25445 k c6_97 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 31 ∧ d = 25745 + 10 * k := ⟨(d - 25745) / 10, by omega, by omega⟩
          exact run_sound _ 25745 k c6_98 hk
    · rcases Nat.lt_or_ge d 26375 with hx99_102 | hx99_102
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 32 ∧ d = 26055 + 10 * k := ⟨(d - 26055) / 10, by omega, by omega⟩
        exact run_sound _ 26055 k c6_99 hk
      · rcases Nat.lt_or_ge d 26705 with hx100_102 | hx100_102
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 33 ∧ d = 26375 + 10 * k := ⟨(d - 26375) / 10, by omega, by omega⟩
          exact run_sound _ 26375 k c6_100 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 34 ∧ d = 26705 + 10 * k := ⟨(d - 26705) / 10, by omega, by omega⟩
          exact run_sound _ 26705 k c6_101 hk
  · rcases Nat.lt_or_ge d 28145 with hx102_108 | hx102_108
    · rcases Nat.lt_or_ge d 27395 with hx102_105 | hx102_105
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 35 ∧ d = 27045 + 10 * k := ⟨(d - 27045) / 10, by omega, by omega⟩
        exact run_sound _ 27045 k c6_102 hk
      · rcases Nat.lt_or_ge d 27765 with hx103_105 | hx103_105
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 37 ∧ d = 27395 + 10 * k := ⟨(d - 27395) / 10, by omega, by omega⟩
          exact run_sound _ 27395 k c6_103 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 38 ∧ d = 27765 + 10 * k := ⟨(d - 27765) / 10, by omega, by omega⟩
          exact run_sound _ 27765 k c6_104 hk
    · rcases Nat.lt_or_ge d 28545 with hx105_108 | hx105_108
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 40 ∧ d = 28145 + 10 * k := ⟨(d - 28145) / 10, by omega, by omega⟩
        exact run_sound _ 28145 k c6_105 hk
      · rcases Nat.lt_or_ge d 28965 with hx106_108 | hx106_108
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 42 ∧ d = 28545 + 10 * k := ⟨(d - 28545) / 10, by omega, by omega⟩
          exact run_sound _ 28545 k c6_106 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 44 ∧ d = 28965 + 10 * k := ⟨(d - 28965) / 10, by omega, by omega⟩
          exact run_sound _ 28965 k c6_107 hk

private theorem q6_9 {d : ℕ} (hd10 : d % 10 = 5) (hl : 29405 ≤ d) (hd : d < 36255) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 32415 with hx108_120 | hx108_120
  · rcases Nat.lt_or_ge d 30695 with hx108_114 | hx108_114
    · rcases Nat.lt_or_ge d 29865 with hx108_111 | hx108_111
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 46 ∧ d = 29405 + 10 * k := ⟨(d - 29405) / 10, by omega, by omega⟩
        exact run_sound _ 29405 k c6_108 hk
      · rcases Nat.lt_or_ge d 30355 with hx109_111 | hx109_111
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 49 ∧ d = 29865 + 10 * k := ⟨(d - 29865) / 10, by omega, by omega⟩
          exact run_sound _ 29865 k c6_109 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 34 ∧ d = 30355 + 10 * k := ⟨(d - 30355) / 10, by omega, by omega⟩
          exact run_sound _ 30355 k c6_110 hk
    · rcases Nat.lt_or_ge d 31235 with hx111_114 | hx111_114
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 54 ∧ d = 30695 + 10 * k := ⟨(d - 30695) / 10, by omega, by omega⟩
        exact run_sound _ 30695 k c6_111 hk
      · rcases Nat.lt_or_ge d 31805 with hx112_114 | hx112_114
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 57 ∧ d = 31235 + 10 * k := ⟨(d - 31235) / 10, by omega, by omega⟩
          exact run_sound _ 31235 k c6_112 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 61 ∧ d = 31805 + 10 * k := ⟨(d - 31805) / 10, by omega, by omega⟩
          exact run_sound _ 31805 k c6_113 hk
  · rcases Nat.lt_or_ge d 34335 with hx114_120 | hx114_120
    · rcases Nat.lt_or_ge d 33055 with hx114_117 | hx114_117
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 32415 + 10 * k := ⟨(d - 32415) / 10, by omega, by omega⟩
        exact run_sound _ 32415 k c6_114 hk
      · rcases Nat.lt_or_ge d 33695 with hx115_117 | hx115_117
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 33055 + 10 * k := ⟨(d - 33055) / 10, by omega, by omega⟩
          exact run_sound _ 33055 k c6_115 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 33695 + 10 * k := ⟨(d - 33695) / 10, by omega, by omega⟩
          exact run_sound _ 33695 k c6_116 hk
    · rcases Nat.lt_or_ge d 34975 with hx117_120 | hx117_120
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34335 + 10 * k := ⟨(d - 34335) / 10, by omega, by omega⟩
        exact run_sound _ 34335 k c6_117 hk
      · rcases Nat.lt_or_ge d 35615 with hx118_120 | hx118_120
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 34975 + 10 * k := ⟨(d - 34975) / 10, by omega, by omega⟩
          exact run_sound _ 34975 k c6_118 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 35615 + 10 * k := ⟨(d - 35615) / 10, by omega, by omega⟩
          exact run_sound _ 35615 k c6_119 hk

private theorem q6_10 {d : ℕ} (hd10 : d % 10 = 5) (hl : 36255 ≤ d) (hd : d < 43935) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 40095 with hx120_132 | hx120_132
  · rcases Nat.lt_or_ge d 38175 with hx120_126 | hx120_126
    · rcases Nat.lt_or_ge d 36895 with hx120_123 | hx120_123
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36255 + 10 * k := ⟨(d - 36255) / 10, by omega, by omega⟩
        exact run_sound _ 36255 k c6_120 hk
      · rcases Nat.lt_or_ge d 37535 with hx121_123 | hx121_123
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 36895 + 10 * k := ⟨(d - 36895) / 10, by omega, by omega⟩
          exact run_sound _ 36895 k c6_121 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 37535 + 10 * k := ⟨(d - 37535) / 10, by omega, by omega⟩
          exact run_sound _ 37535 k c6_122 hk
    · rcases Nat.lt_or_ge d 38815 with hx123_126 | hx123_126
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38175 + 10 * k := ⟨(d - 38175) / 10, by omega, by omega⟩
        exact run_sound _ 38175 k c6_123 hk
      · rcases Nat.lt_or_ge d 39455 with hx124_126 | hx124_126
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 38815 + 10 * k := ⟨(d - 38815) / 10, by omega, by omega⟩
          exact run_sound _ 38815 k c6_124 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 39455 + 10 * k := ⟨(d - 39455) / 10, by omega, by omega⟩
          exact run_sound _ 39455 k c6_125 hk
  · rcases Nat.lt_or_ge d 42015 with hx126_132 | hx126_132
    · rcases Nat.lt_or_ge d 40735 with hx126_129 | hx126_129
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40095 + 10 * k := ⟨(d - 40095) / 10, by omega, by omega⟩
        exact run_sound _ 40095 k c6_126 hk
      · rcases Nat.lt_or_ge d 41375 with hx127_129 | hx127_129
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 40735 + 10 * k := ⟨(d - 40735) / 10, by omega, by omega⟩
          exact run_sound _ 40735 k c6_127 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 41375 + 10 * k := ⟨(d - 41375) / 10, by omega, by omega⟩
          exact run_sound _ 41375 k c6_128 hk
    · rcases Nat.lt_or_ge d 42655 with hx129_132 | hx129_132
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 42015 + 10 * k := ⟨(d - 42015) / 10, by omega, by omega⟩
        exact run_sound _ 42015 k c6_129 hk
      · rcases Nat.lt_or_ge d 43295 with hx130_132 | hx130_132
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 42655 + 10 * k := ⟨(d - 42655) / 10, by omega, by omega⟩
          exact run_sound _ 42655 k c6_130 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43295 + 10 * k := ⟨(d - 43295) / 10, by omega, by omega⟩
          exact run_sound _ 43295 k c6_131 hk

private theorem q6_11 {d : ℕ} (hd10 : d % 10 = 5) (hl : 43935 ≤ d) (hd : d < 51615) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 47775 with hx132_144 | hx132_144
  · rcases Nat.lt_or_ge d 45855 with hx132_138 | hx132_138
    · rcases Nat.lt_or_ge d 44575 with hx132_135 | hx132_135
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 43935 + 10 * k := ⟨(d - 43935) / 10, by omega, by omega⟩
        exact run_sound _ 43935 k c6_132 hk
      · rcases Nat.lt_or_ge d 45215 with hx133_135 | hx133_135
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 44575 + 10 * k := ⟨(d - 44575) / 10, by omega, by omega⟩
          exact run_sound _ 44575 k c6_133 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45215 + 10 * k := ⟨(d - 45215) / 10, by omega, by omega⟩
          exact run_sound _ 45215 k c6_134 hk
    · rcases Nat.lt_or_ge d 46495 with hx135_138 | hx135_138
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 45855 + 10 * k := ⟨(d - 45855) / 10, by omega, by omega⟩
        exact run_sound _ 45855 k c6_135 hk
      · rcases Nat.lt_or_ge d 47135 with hx136_138 | hx136_138
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 46495 + 10 * k := ⟨(d - 46495) / 10, by omega, by omega⟩
          exact run_sound _ 46495 k c6_136 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47135 + 10 * k := ⟨(d - 47135) / 10, by omega, by omega⟩
          exact run_sound _ 47135 k c6_137 hk
  · rcases Nat.lt_or_ge d 49695 with hx138_144 | hx138_144
    · rcases Nat.lt_or_ge d 48415 with hx138_141 | hx138_141
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 47775 + 10 * k := ⟨(d - 47775) / 10, by omega, by omega⟩
        exact run_sound _ 47775 k c6_138 hk
      · rcases Nat.lt_or_ge d 49055 with hx139_141 | hx139_141
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 48415 + 10 * k := ⟨(d - 48415) / 10, by omega, by omega⟩
          exact run_sound _ 48415 k c6_139 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 49055 + 10 * k := ⟨(d - 49055) / 10, by omega, by omega⟩
          exact run_sound _ 49055 k c6_140 hk
    · rcases Nat.lt_or_ge d 50335 with hx141_144 | hx141_144
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 49695 + 10 * k := ⟨(d - 49695) / 10, by omega, by omega⟩
        exact run_sound _ 49695 k c6_141 hk
      · rcases Nat.lt_or_ge d 50975 with hx142_144 | hx142_144
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50335 + 10 * k := ⟨(d - 50335) / 10, by omega, by omega⟩
          exact run_sound _ 50335 k c6_142 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 50975 + 10 * k := ⟨(d - 50975) / 10, by omega, by omega⟩
          exact run_sound _ 50975 k c6_143 hk

private theorem q6_12 {d : ℕ} (hd10 : d % 10 = 5) (hl : 51615 ≤ d) (hd : d < 59295) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 55455 with hx144_156 | hx144_156
  · rcases Nat.lt_or_ge d 53535 with hx144_150 | hx144_150
    · rcases Nat.lt_or_ge d 52255 with hx144_147 | hx144_147
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 51615 + 10 * k := ⟨(d - 51615) / 10, by omega, by omega⟩
        exact run_sound _ 51615 k c6_144 hk
      · rcases Nat.lt_or_ge d 52895 with hx145_147 | hx145_147
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52255 + 10 * k := ⟨(d - 52255) / 10, by omega, by omega⟩
          exact run_sound _ 52255 k c6_145 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 52895 + 10 * k := ⟨(d - 52895) / 10, by omega, by omega⟩
          exact run_sound _ 52895 k c6_146 hk
    · rcases Nat.lt_or_ge d 54175 with hx147_150 | hx147_150
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 53535 + 10 * k := ⟨(d - 53535) / 10, by omega, by omega⟩
        exact run_sound _ 53535 k c6_147 hk
      · rcases Nat.lt_or_ge d 54815 with hx148_150 | hx148_150
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54175 + 10 * k := ⟨(d - 54175) / 10, by omega, by omega⟩
          exact run_sound _ 54175 k c6_148 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 54815 + 10 * k := ⟨(d - 54815) / 10, by omega, by omega⟩
          exact run_sound _ 54815 k c6_149 hk
  · rcases Nat.lt_or_ge d 57375 with hx150_156 | hx150_156
    · rcases Nat.lt_or_ge d 56095 with hx150_153 | hx150_153
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 55455 + 10 * k := ⟨(d - 55455) / 10, by omega, by omega⟩
        exact run_sound _ 55455 k c6_150 hk
      · rcases Nat.lt_or_ge d 56735 with hx151_153 | hx151_153
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 56095 + 10 * k := ⟨(d - 56095) / 10, by omega, by omega⟩
          exact run_sound _ 56095 k c6_151 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 56735 + 10 * k := ⟨(d - 56735) / 10, by omega, by omega⟩
          exact run_sound _ 56735 k c6_152 hk
    · rcases Nat.lt_or_ge d 58015 with hx153_156 | hx153_156
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 57375 + 10 * k := ⟨(d - 57375) / 10, by omega, by omega⟩
        exact run_sound _ 57375 k c6_153 hk
      · rcases Nat.lt_or_ge d 58655 with hx154_156 | hx154_156
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 58015 + 10 * k := ⟨(d - 58015) / 10, by omega, by omega⟩
          exact run_sound _ 58015 k c6_154 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 58655 + 10 * k := ⟨(d - 58655) / 10, by omega, by omega⟩
          exact run_sound _ 58655 k c6_155 hk

private theorem q6_13 {d : ℕ} (hd10 : d % 10 = 5) (hl : 59295 ≤ d) (hd : d < 66975) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 63135 with hx156_168 | hx156_168
  · rcases Nat.lt_or_ge d 61215 with hx156_162 | hx156_162
    · rcases Nat.lt_or_ge d 59935 with hx156_159 | hx156_159
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 59295 + 10 * k := ⟨(d - 59295) / 10, by omega, by omega⟩
        exact run_sound _ 59295 k c6_156 hk
      · rcases Nat.lt_or_ge d 60575 with hx157_159 | hx157_159
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 59935 + 10 * k := ⟨(d - 59935) / 10, by omega, by omega⟩
          exact run_sound _ 59935 k c6_157 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 60575 + 10 * k := ⟨(d - 60575) / 10, by omega, by omega⟩
          exact run_sound _ 60575 k c6_158 hk
    · rcases Nat.lt_or_ge d 61855 with hx159_162 | hx159_162
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 61215 + 10 * k := ⟨(d - 61215) / 10, by omega, by omega⟩
        exact run_sound _ 61215 k c6_159 hk
      · rcases Nat.lt_or_ge d 62495 with hx160_162 | hx160_162
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 61855 + 10 * k := ⟨(d - 61855) / 10, by omega, by omega⟩
          exact run_sound _ 61855 k c6_160 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 62495 + 10 * k := ⟨(d - 62495) / 10, by omega, by omega⟩
          exact run_sound _ 62495 k c6_161 hk
  · rcases Nat.lt_or_ge d 65055 with hx162_168 | hx162_168
    · rcases Nat.lt_or_ge d 63775 with hx162_165 | hx162_165
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 63135 + 10 * k := ⟨(d - 63135) / 10, by omega, by omega⟩
        exact run_sound _ 63135 k c6_162 hk
      · rcases Nat.lt_or_ge d 64415 with hx163_165 | hx163_165
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 63775 + 10 * k := ⟨(d - 63775) / 10, by omega, by omega⟩
          exact run_sound _ 63775 k c6_163 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 64415 + 10 * k := ⟨(d - 64415) / 10, by omega, by omega⟩
          exact run_sound _ 64415 k c6_164 hk
    · rcases Nat.lt_or_ge d 65695 with hx165_168 | hx165_168
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 65055 + 10 * k := ⟨(d - 65055) / 10, by omega, by omega⟩
        exact run_sound _ 65055 k c6_165 hk
      · rcases Nat.lt_or_ge d 66335 with hx166_168 | hx166_168
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 65695 + 10 * k := ⟨(d - 65695) / 10, by omega, by omega⟩
          exact run_sound _ 65695 k c6_166 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 66335 + 10 * k := ⟨(d - 66335) / 10, by omega, by omega⟩
          exact run_sound _ 66335 k c6_167 hk

private theorem q6_14 {d : ℕ} (hd10 : d % 10 = 5) (hl : 66975 ≤ d) (hd : d < 74655) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 70815 with hx168_180 | hx168_180
  · rcases Nat.lt_or_ge d 68895 with hx168_174 | hx168_174
    · rcases Nat.lt_or_ge d 67615 with hx168_171 | hx168_171
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 66975 + 10 * k := ⟨(d - 66975) / 10, by omega, by omega⟩
        exact run_sound _ 66975 k c6_168 hk
      · rcases Nat.lt_or_ge d 68255 with hx169_171 | hx169_171
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 67615 + 10 * k := ⟨(d - 67615) / 10, by omega, by omega⟩
          exact run_sound _ 67615 k c6_169 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 68255 + 10 * k := ⟨(d - 68255) / 10, by omega, by omega⟩
          exact run_sound _ 68255 k c6_170 hk
    · rcases Nat.lt_or_ge d 69535 with hx171_174 | hx171_174
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 68895 + 10 * k := ⟨(d - 68895) / 10, by omega, by omega⟩
        exact run_sound _ 68895 k c6_171 hk
      · rcases Nat.lt_or_ge d 70175 with hx172_174 | hx172_174
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 69535 + 10 * k := ⟨(d - 69535) / 10, by omega, by omega⟩
          exact run_sound _ 69535 k c6_172 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 70175 + 10 * k := ⟨(d - 70175) / 10, by omega, by omega⟩
          exact run_sound _ 70175 k c6_173 hk
  · rcases Nat.lt_or_ge d 72735 with hx174_180 | hx174_180
    · rcases Nat.lt_or_ge d 71455 with hx174_177 | hx174_177
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 70815 + 10 * k := ⟨(d - 70815) / 10, by omega, by omega⟩
        exact run_sound _ 70815 k c6_174 hk
      · rcases Nat.lt_or_ge d 72095 with hx175_177 | hx175_177
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 71455 + 10 * k := ⟨(d - 71455) / 10, by omega, by omega⟩
          exact run_sound _ 71455 k c6_175 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 72095 + 10 * k := ⟨(d - 72095) / 10, by omega, by omega⟩
          exact run_sound _ 72095 k c6_176 hk
    · rcases Nat.lt_or_ge d 73375 with hx177_180 | hx177_180
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 72735 + 10 * k := ⟨(d - 72735) / 10, by omega, by omega⟩
        exact run_sound _ 72735 k c6_177 hk
      · rcases Nat.lt_or_ge d 74015 with hx178_180 | hx178_180
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 73375 + 10 * k := ⟨(d - 73375) / 10, by omega, by omega⟩
          exact run_sound _ 73375 k c6_178 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 74015 + 10 * k := ⟨(d - 74015) / 10, by omega, by omega⟩
          exact run_sound _ 74015 k c6_179 hk

private theorem q6_15 {d : ℕ} (hd10 : d % 10 = 5) (hl : 74655 ≤ d) (hd : d < 82335) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 78495 with hx180_192 | hx180_192
  · rcases Nat.lt_or_ge d 76575 with hx180_186 | hx180_186
    · rcases Nat.lt_or_ge d 75295 with hx180_183 | hx180_183
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 74655 + 10 * k := ⟨(d - 74655) / 10, by omega, by omega⟩
        exact run_sound _ 74655 k c6_180 hk
      · rcases Nat.lt_or_ge d 75935 with hx181_183 | hx181_183
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 75295 + 10 * k := ⟨(d - 75295) / 10, by omega, by omega⟩
          exact run_sound _ 75295 k c6_181 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 75935 + 10 * k := ⟨(d - 75935) / 10, by omega, by omega⟩
          exact run_sound _ 75935 k c6_182 hk
    · rcases Nat.lt_or_ge d 77215 with hx183_186 | hx183_186
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 76575 + 10 * k := ⟨(d - 76575) / 10, by omega, by omega⟩
        exact run_sound _ 76575 k c6_183 hk
      · rcases Nat.lt_or_ge d 77855 with hx184_186 | hx184_186
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 77215 + 10 * k := ⟨(d - 77215) / 10, by omega, by omega⟩
          exact run_sound _ 77215 k c6_184 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 77855 + 10 * k := ⟨(d - 77855) / 10, by omega, by omega⟩
          exact run_sound _ 77855 k c6_185 hk
  · rcases Nat.lt_or_ge d 80415 with hx186_192 | hx186_192
    · rcases Nat.lt_or_ge d 79135 with hx186_189 | hx186_189
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 78495 + 10 * k := ⟨(d - 78495) / 10, by omega, by omega⟩
        exact run_sound _ 78495 k c6_186 hk
      · rcases Nat.lt_or_ge d 79775 with hx187_189 | hx187_189
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 79135 + 10 * k := ⟨(d - 79135) / 10, by omega, by omega⟩
          exact run_sound _ 79135 k c6_187 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 79775 + 10 * k := ⟨(d - 79775) / 10, by omega, by omega⟩
          exact run_sound _ 79775 k c6_188 hk
    · rcases Nat.lt_or_ge d 81055 with hx189_192 | hx189_192
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 80415 + 10 * k := ⟨(d - 80415) / 10, by omega, by omega⟩
        exact run_sound _ 80415 k c6_189 hk
      · rcases Nat.lt_or_ge d 81695 with hx190_192 | hx190_192
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 81055 + 10 * k := ⟨(d - 81055) / 10, by omega, by omega⟩
          exact run_sound _ 81055 k c6_190 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 81695 + 10 * k := ⟨(d - 81695) / 10, by omega, by omega⟩
          exact run_sound _ 81695 k c6_191 hk

private theorem q6_16 {d : ℕ} (hd10 : d % 10 = 5) (hl : 82335 ≤ d) (hd : d < 90015) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 86175 with hx192_204 | hx192_204
  · rcases Nat.lt_or_ge d 84255 with hx192_198 | hx192_198
    · rcases Nat.lt_or_ge d 82975 with hx192_195 | hx192_195
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 82335 + 10 * k := ⟨(d - 82335) / 10, by omega, by omega⟩
        exact run_sound _ 82335 k c6_192 hk
      · rcases Nat.lt_or_ge d 83615 with hx193_195 | hx193_195
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 82975 + 10 * k := ⟨(d - 82975) / 10, by omega, by omega⟩
          exact run_sound _ 82975 k c6_193 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 83615 + 10 * k := ⟨(d - 83615) / 10, by omega, by omega⟩
          exact run_sound _ 83615 k c6_194 hk
    · rcases Nat.lt_or_ge d 84895 with hx195_198 | hx195_198
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 84255 + 10 * k := ⟨(d - 84255) / 10, by omega, by omega⟩
        exact run_sound _ 84255 k c6_195 hk
      · rcases Nat.lt_or_ge d 85535 with hx196_198 | hx196_198
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 84895 + 10 * k := ⟨(d - 84895) / 10, by omega, by omega⟩
          exact run_sound _ 84895 k c6_196 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 85535 + 10 * k := ⟨(d - 85535) / 10, by omega, by omega⟩
          exact run_sound _ 85535 k c6_197 hk
  · rcases Nat.lt_or_ge d 88095 with hx198_204 | hx198_204
    · rcases Nat.lt_or_ge d 86815 with hx198_201 | hx198_201
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 86175 + 10 * k := ⟨(d - 86175) / 10, by omega, by omega⟩
        exact run_sound _ 86175 k c6_198 hk
      · rcases Nat.lt_or_ge d 87455 with hx199_201 | hx199_201
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 86815 + 10 * k := ⟨(d - 86815) / 10, by omega, by omega⟩
          exact run_sound _ 86815 k c6_199 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 87455 + 10 * k := ⟨(d - 87455) / 10, by omega, by omega⟩
          exact run_sound _ 87455 k c6_200 hk
    · rcases Nat.lt_or_ge d 88735 with hx201_204 | hx201_204
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 88095 + 10 * k := ⟨(d - 88095) / 10, by omega, by omega⟩
        exact run_sound _ 88095 k c6_201 hk
      · rcases Nat.lt_or_ge d 89375 with hx202_204 | hx202_204
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 88735 + 10 * k := ⟨(d - 88735) / 10, by omega, by omega⟩
          exact run_sound _ 88735 k c6_202 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 89375 + 10 * k := ⟨(d - 89375) / 10, by omega, by omega⟩
          exact run_sound _ 89375 k c6_203 hk

private theorem q6_17 {d : ℕ} (hd10 : d % 10 = 5) (hl : 90015 ≤ d) (hd : d < 97695) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 93855 with hx204_216 | hx204_216
  · rcases Nat.lt_or_ge d 91935 with hx204_210 | hx204_210
    · rcases Nat.lt_or_ge d 90655 with hx204_207 | hx204_207
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 90015 + 10 * k := ⟨(d - 90015) / 10, by omega, by omega⟩
        exact run_sound _ 90015 k c6_204 hk
      · rcases Nat.lt_or_ge d 91295 with hx205_207 | hx205_207
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 90655 + 10 * k := ⟨(d - 90655) / 10, by omega, by omega⟩
          exact run_sound _ 90655 k c6_205 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 91295 + 10 * k := ⟨(d - 91295) / 10, by omega, by omega⟩
          exact run_sound _ 91295 k c6_206 hk
    · rcases Nat.lt_or_ge d 92575 with hx207_210 | hx207_210
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 91935 + 10 * k := ⟨(d - 91935) / 10, by omega, by omega⟩
        exact run_sound _ 91935 k c6_207 hk
      · rcases Nat.lt_or_ge d 93215 with hx208_210 | hx208_210
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 92575 + 10 * k := ⟨(d - 92575) / 10, by omega, by omega⟩
          exact run_sound _ 92575 k c6_208 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 93215 + 10 * k := ⟨(d - 93215) / 10, by omega, by omega⟩
          exact run_sound _ 93215 k c6_209 hk
  · rcases Nat.lt_or_ge d 95775 with hx210_216 | hx210_216
    · rcases Nat.lt_or_ge d 94495 with hx210_213 | hx210_213
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 93855 + 10 * k := ⟨(d - 93855) / 10, by omega, by omega⟩
        exact run_sound _ 93855 k c6_210 hk
      · rcases Nat.lt_or_ge d 95135 with hx211_213 | hx211_213
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 94495 + 10 * k := ⟨(d - 94495) / 10, by omega, by omega⟩
          exact run_sound _ 94495 k c6_211 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 95135 + 10 * k := ⟨(d - 95135) / 10, by omega, by omega⟩
          exact run_sound _ 95135 k c6_212 hk
    · rcases Nat.lt_or_ge d 96415 with hx213_216 | hx213_216
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 95775 + 10 * k := ⟨(d - 95775) / 10, by omega, by omega⟩
        exact run_sound _ 95775 k c6_213 hk
      · rcases Nat.lt_or_ge d 97055 with hx214_216 | hx214_216
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 96415 + 10 * k := ⟨(d - 96415) / 10, by omega, by omega⟩
          exact run_sound _ 96415 k c6_214 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 97055 + 10 * k := ⟨(d - 97055) / 10, by omega, by omega⟩
          exact run_sound _ 97055 k c6_215 hk

private theorem q6_18 {d : ℕ} (hd10 : d % 10 = 5) (hl : 97695 ≤ d) (hd : d < 105375) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 101535 with hx216_228 | hx216_228
  · rcases Nat.lt_or_ge d 99615 with hx216_222 | hx216_222
    · rcases Nat.lt_or_ge d 98335 with hx216_219 | hx216_219
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 97695 + 10 * k := ⟨(d - 97695) / 10, by omega, by omega⟩
        exact run_sound _ 97695 k c6_216 hk
      · rcases Nat.lt_or_ge d 98975 with hx217_219 | hx217_219
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 98335 + 10 * k := ⟨(d - 98335) / 10, by omega, by omega⟩
          exact run_sound _ 98335 k c6_217 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 98975 + 10 * k := ⟨(d - 98975) / 10, by omega, by omega⟩
          exact run_sound _ 98975 k c6_218 hk
    · rcases Nat.lt_or_ge d 100255 with hx219_222 | hx219_222
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 99615 + 10 * k := ⟨(d - 99615) / 10, by omega, by omega⟩
        exact run_sound _ 99615 k c6_219 hk
      · rcases Nat.lt_or_ge d 100895 with hx220_222 | hx220_222
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 100255 + 10 * k := ⟨(d - 100255) / 10, by omega, by omega⟩
          exact run_sound _ 100255 k c6_220 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 100895 + 10 * k := ⟨(d - 100895) / 10, by omega, by omega⟩
          exact run_sound _ 100895 k c6_221 hk
  · rcases Nat.lt_or_ge d 103455 with hx222_228 | hx222_228
    · rcases Nat.lt_or_ge d 102175 with hx222_225 | hx222_225
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 101535 + 10 * k := ⟨(d - 101535) / 10, by omega, by omega⟩
        exact run_sound _ 101535 k c6_222 hk
      · rcases Nat.lt_or_ge d 102815 with hx223_225 | hx223_225
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 102175 + 10 * k := ⟨(d - 102175) / 10, by omega, by omega⟩
          exact run_sound _ 102175 k c6_223 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 102815 + 10 * k := ⟨(d - 102815) / 10, by omega, by omega⟩
          exact run_sound _ 102815 k c6_224 hk
    · rcases Nat.lt_or_ge d 104095 with hx225_228 | hx225_228
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 103455 + 10 * k := ⟨(d - 103455) / 10, by omega, by omega⟩
        exact run_sound _ 103455 k c6_225 hk
      · rcases Nat.lt_or_ge d 104735 with hx226_228 | hx226_228
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 104095 + 10 * k := ⟨(d - 104095) / 10, by omega, by omega⟩
          exact run_sound _ 104095 k c6_226 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 104735 + 10 * k := ⟨(d - 104735) / 10, by omega, by omega⟩
          exact run_sound _ 104735 k c6_227 hk

private theorem q6_19 {d : ℕ} (hd10 : d % 10 = 5) (hl : 105375 ≤ d) (hd : d < 113055) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 109215 with hx228_240 | hx228_240
  · rcases Nat.lt_or_ge d 107295 with hx228_234 | hx228_234
    · rcases Nat.lt_or_ge d 106015 with hx228_231 | hx228_231
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 105375 + 10 * k := ⟨(d - 105375) / 10, by omega, by omega⟩
        exact run_sound _ 105375 k c6_228 hk
      · rcases Nat.lt_or_ge d 106655 with hx229_231 | hx229_231
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 106015 + 10 * k := ⟨(d - 106015) / 10, by omega, by omega⟩
          exact run_sound _ 106015 k c6_229 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 106655 + 10 * k := ⟨(d - 106655) / 10, by omega, by omega⟩
          exact run_sound _ 106655 k c6_230 hk
    · rcases Nat.lt_or_ge d 107935 with hx231_234 | hx231_234
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 107295 + 10 * k := ⟨(d - 107295) / 10, by omega, by omega⟩
        exact run_sound _ 107295 k c6_231 hk
      · rcases Nat.lt_or_ge d 108575 with hx232_234 | hx232_234
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 107935 + 10 * k := ⟨(d - 107935) / 10, by omega, by omega⟩
          exact run_sound _ 107935 k c6_232 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 108575 + 10 * k := ⟨(d - 108575) / 10, by omega, by omega⟩
          exact run_sound _ 108575 k c6_233 hk
  · rcases Nat.lt_or_ge d 111135 with hx234_240 | hx234_240
    · rcases Nat.lt_or_ge d 109855 with hx234_237 | hx234_237
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 109215 + 10 * k := ⟨(d - 109215) / 10, by omega, by omega⟩
        exact run_sound _ 109215 k c6_234 hk
      · rcases Nat.lt_or_ge d 110495 with hx235_237 | hx235_237
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 109855 + 10 * k := ⟨(d - 109855) / 10, by omega, by omega⟩
          exact run_sound _ 109855 k c6_235 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 110495 + 10 * k := ⟨(d - 110495) / 10, by omega, by omega⟩
          exact run_sound _ 110495 k c6_236 hk
    · rcases Nat.lt_or_ge d 111775 with hx237_240 | hx237_240
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 111135 + 10 * k := ⟨(d - 111135) / 10, by omega, by omega⟩
        exact run_sound _ 111135 k c6_237 hk
      · rcases Nat.lt_or_ge d 112415 with hx238_240 | hx238_240
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 111775 + 10 * k := ⟨(d - 111775) / 10, by omega, by omega⟩
          exact run_sound _ 111775 k c6_238 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 112415 + 10 * k := ⟨(d - 112415) / 10, by omega, by omega⟩
          exact run_sound _ 112415 k c6_239 hk

private theorem q6_20 {d : ℕ} (hd10 : d % 10 = 5) (hl : 113055 ≤ d) (hd : d < 120735) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 116895 with hx240_252 | hx240_252
  · rcases Nat.lt_or_ge d 114975 with hx240_246 | hx240_246
    · rcases Nat.lt_or_ge d 113695 with hx240_243 | hx240_243
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 113055 + 10 * k := ⟨(d - 113055) / 10, by omega, by omega⟩
        exact run_sound _ 113055 k c6_240 hk
      · rcases Nat.lt_or_ge d 114335 with hx241_243 | hx241_243
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 113695 + 10 * k := ⟨(d - 113695) / 10, by omega, by omega⟩
          exact run_sound _ 113695 k c6_241 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 114335 + 10 * k := ⟨(d - 114335) / 10, by omega, by omega⟩
          exact run_sound _ 114335 k c6_242 hk
    · rcases Nat.lt_or_ge d 115615 with hx243_246 | hx243_246
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 114975 + 10 * k := ⟨(d - 114975) / 10, by omega, by omega⟩
        exact run_sound _ 114975 k c6_243 hk
      · rcases Nat.lt_or_ge d 116255 with hx244_246 | hx244_246
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 115615 + 10 * k := ⟨(d - 115615) / 10, by omega, by omega⟩
          exact run_sound _ 115615 k c6_244 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 116255 + 10 * k := ⟨(d - 116255) / 10, by omega, by omega⟩
          exact run_sound _ 116255 k c6_245 hk
  · rcases Nat.lt_or_ge d 118815 with hx246_252 | hx246_252
    · rcases Nat.lt_or_ge d 117535 with hx246_249 | hx246_249
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 116895 + 10 * k := ⟨(d - 116895) / 10, by omega, by omega⟩
        exact run_sound _ 116895 k c6_246 hk
      · rcases Nat.lt_or_ge d 118175 with hx247_249 | hx247_249
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 117535 + 10 * k := ⟨(d - 117535) / 10, by omega, by omega⟩
          exact run_sound _ 117535 k c6_247 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 118175 + 10 * k := ⟨(d - 118175) / 10, by omega, by omega⟩
          exact run_sound _ 118175 k c6_248 hk
    · rcases Nat.lt_or_ge d 119455 with hx249_252 | hx249_252
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 118815 + 10 * k := ⟨(d - 118815) / 10, by omega, by omega⟩
        exact run_sound _ 118815 k c6_249 hk
      · rcases Nat.lt_or_ge d 120095 with hx250_252 | hx250_252
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 119455 + 10 * k := ⟨(d - 119455) / 10, by omega, by omega⟩
          exact run_sound _ 119455 k c6_250 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 120095 + 10 * k := ⟨(d - 120095) / 10, by omega, by omega⟩
          exact run_sound _ 120095 k c6_251 hk

private theorem q6_21 {d : ℕ} (hd10 : d % 10 = 5) (hl : 120735 ≤ d) (hd : d < 128415) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 124575 with hx252_264 | hx252_264
  · rcases Nat.lt_or_ge d 122655 with hx252_258 | hx252_258
    · rcases Nat.lt_or_ge d 121375 with hx252_255 | hx252_255
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 120735 + 10 * k := ⟨(d - 120735) / 10, by omega, by omega⟩
        exact run_sound _ 120735 k c6_252 hk
      · rcases Nat.lt_or_ge d 122015 with hx253_255 | hx253_255
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 121375 + 10 * k := ⟨(d - 121375) / 10, by omega, by omega⟩
          exact run_sound _ 121375 k c6_253 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 122015 + 10 * k := ⟨(d - 122015) / 10, by omega, by omega⟩
          exact run_sound _ 122015 k c6_254 hk
    · rcases Nat.lt_or_ge d 123295 with hx255_258 | hx255_258
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 122655 + 10 * k := ⟨(d - 122655) / 10, by omega, by omega⟩
        exact run_sound _ 122655 k c6_255 hk
      · rcases Nat.lt_or_ge d 123935 with hx256_258 | hx256_258
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 123295 + 10 * k := ⟨(d - 123295) / 10, by omega, by omega⟩
          exact run_sound _ 123295 k c6_256 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 123935 + 10 * k := ⟨(d - 123935) / 10, by omega, by omega⟩
          exact run_sound _ 123935 k c6_257 hk
  · rcases Nat.lt_or_ge d 126495 with hx258_264 | hx258_264
    · rcases Nat.lt_or_ge d 125215 with hx258_261 | hx258_261
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 124575 + 10 * k := ⟨(d - 124575) / 10, by omega, by omega⟩
        exact run_sound _ 124575 k c6_258 hk
      · rcases Nat.lt_or_ge d 125855 with hx259_261 | hx259_261
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 125215 + 10 * k := ⟨(d - 125215) / 10, by omega, by omega⟩
          exact run_sound _ 125215 k c6_259 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 125855 + 10 * k := ⟨(d - 125855) / 10, by omega, by omega⟩
          exact run_sound _ 125855 k c6_260 hk
    · rcases Nat.lt_or_ge d 127135 with hx261_264 | hx261_264
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 126495 + 10 * k := ⟨(d - 126495) / 10, by omega, by omega⟩
        exact run_sound _ 126495 k c6_261 hk
      · rcases Nat.lt_or_ge d 127775 with hx262_264 | hx262_264
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 127135 + 10 * k := ⟨(d - 127135) / 10, by omega, by omega⟩
          exact run_sound _ 127135 k c6_262 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 127775 + 10 * k := ⟨(d - 127775) / 10, by omega, by omega⟩
          exact run_sound _ 127775 k c6_263 hk

private theorem q6_22 {d : ℕ} (hd10 : d % 10 = 5) (hl : 128415 ≤ d) (hd : d < 136095) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 132255 with hx264_276 | hx264_276
  · rcases Nat.lt_or_ge d 130335 with hx264_270 | hx264_270
    · rcases Nat.lt_or_ge d 129055 with hx264_267 | hx264_267
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 128415 + 10 * k := ⟨(d - 128415) / 10, by omega, by omega⟩
        exact run_sound _ 128415 k c6_264 hk
      · rcases Nat.lt_or_ge d 129695 with hx265_267 | hx265_267
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 129055 + 10 * k := ⟨(d - 129055) / 10, by omega, by omega⟩
          exact run_sound _ 129055 k c6_265 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 129695 + 10 * k := ⟨(d - 129695) / 10, by omega, by omega⟩
          exact run_sound _ 129695 k c6_266 hk
    · rcases Nat.lt_or_ge d 130975 with hx267_270 | hx267_270
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 130335 + 10 * k := ⟨(d - 130335) / 10, by omega, by omega⟩
        exact run_sound _ 130335 k c6_267 hk
      · rcases Nat.lt_or_ge d 131615 with hx268_270 | hx268_270
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 130975 + 10 * k := ⟨(d - 130975) / 10, by omega, by omega⟩
          exact run_sound _ 130975 k c6_268 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 131615 + 10 * k := ⟨(d - 131615) / 10, by omega, by omega⟩
          exact run_sound _ 131615 k c6_269 hk
  · rcases Nat.lt_or_ge d 134175 with hx270_276 | hx270_276
    · rcases Nat.lt_or_ge d 132895 with hx270_273 | hx270_273
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 132255 + 10 * k := ⟨(d - 132255) / 10, by omega, by omega⟩
        exact run_sound _ 132255 k c6_270 hk
      · rcases Nat.lt_or_ge d 133535 with hx271_273 | hx271_273
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 132895 + 10 * k := ⟨(d - 132895) / 10, by omega, by omega⟩
          exact run_sound _ 132895 k c6_271 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 133535 + 10 * k := ⟨(d - 133535) / 10, by omega, by omega⟩
          exact run_sound _ 133535 k c6_272 hk
    · rcases Nat.lt_or_ge d 134815 with hx273_276 | hx273_276
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 134175 + 10 * k := ⟨(d - 134175) / 10, by omega, by omega⟩
        exact run_sound _ 134175 k c6_273 hk
      · rcases Nat.lt_or_ge d 135455 with hx274_276 | hx274_276
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 134815 + 10 * k := ⟨(d - 134815) / 10, by omega, by omega⟩
          exact run_sound _ 134815 k c6_274 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 135455 + 10 * k := ⟨(d - 135455) / 10, by omega, by omega⟩
          exact run_sound _ 135455 k c6_275 hk

private theorem q6_23 {d : ℕ} (hd10 : d % 10 = 5) (hl : 136095 ≤ d) (hd : d < 143775) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 139935 with hx276_288 | hx276_288
  · rcases Nat.lt_or_ge d 138015 with hx276_282 | hx276_282
    · rcases Nat.lt_or_ge d 136735 with hx276_279 | hx276_279
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 136095 + 10 * k := ⟨(d - 136095) / 10, by omega, by omega⟩
        exact run_sound _ 136095 k c6_276 hk
      · rcases Nat.lt_or_ge d 137375 with hx277_279 | hx277_279
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 136735 + 10 * k := ⟨(d - 136735) / 10, by omega, by omega⟩
          exact run_sound _ 136735 k c6_277 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 137375 + 10 * k := ⟨(d - 137375) / 10, by omega, by omega⟩
          exact run_sound _ 137375 k c6_278 hk
    · rcases Nat.lt_or_ge d 138655 with hx279_282 | hx279_282
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 138015 + 10 * k := ⟨(d - 138015) / 10, by omega, by omega⟩
        exact run_sound _ 138015 k c6_279 hk
      · rcases Nat.lt_or_ge d 139295 with hx280_282 | hx280_282
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 138655 + 10 * k := ⟨(d - 138655) / 10, by omega, by omega⟩
          exact run_sound _ 138655 k c6_280 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 139295 + 10 * k := ⟨(d - 139295) / 10, by omega, by omega⟩
          exact run_sound _ 139295 k c6_281 hk
  · rcases Nat.lt_or_ge d 141855 with hx282_288 | hx282_288
    · rcases Nat.lt_or_ge d 140575 with hx282_285 | hx282_285
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 139935 + 10 * k := ⟨(d - 139935) / 10, by omega, by omega⟩
        exact run_sound _ 139935 k c6_282 hk
      · rcases Nat.lt_or_ge d 141215 with hx283_285 | hx283_285
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 140575 + 10 * k := ⟨(d - 140575) / 10, by omega, by omega⟩
          exact run_sound _ 140575 k c6_283 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 141215 + 10 * k := ⟨(d - 141215) / 10, by omega, by omega⟩
          exact run_sound _ 141215 k c6_284 hk
    · rcases Nat.lt_or_ge d 142495 with hx285_288 | hx285_288
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 141855 + 10 * k := ⟨(d - 141855) / 10, by omega, by omega⟩
        exact run_sound _ 141855 k c6_285 hk
      · rcases Nat.lt_or_ge d 143135 with hx286_288 | hx286_288
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 142495 + 10 * k := ⟨(d - 142495) / 10, by omega, by omega⟩
          exact run_sound _ 142495 k c6_286 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 143135 + 10 * k := ⟨(d - 143135) / 10, by omega, by omega⟩
          exact run_sound _ 143135 k c6_287 hk

private theorem q6_24 {d : ℕ} (hd10 : d % 10 = 5) (hl : 143775 ≤ d) (hd : d < 151455) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 147615 with hx288_300 | hx288_300
  · rcases Nat.lt_or_ge d 145695 with hx288_294 | hx288_294
    · rcases Nat.lt_or_ge d 144415 with hx288_291 | hx288_291
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 143775 + 10 * k := ⟨(d - 143775) / 10, by omega, by omega⟩
        exact run_sound _ 143775 k c6_288 hk
      · rcases Nat.lt_or_ge d 145055 with hx289_291 | hx289_291
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 144415 + 10 * k := ⟨(d - 144415) / 10, by omega, by omega⟩
          exact run_sound _ 144415 k c6_289 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 145055 + 10 * k := ⟨(d - 145055) / 10, by omega, by omega⟩
          exact run_sound _ 145055 k c6_290 hk
    · rcases Nat.lt_or_ge d 146335 with hx291_294 | hx291_294
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 145695 + 10 * k := ⟨(d - 145695) / 10, by omega, by omega⟩
        exact run_sound _ 145695 k c6_291 hk
      · rcases Nat.lt_or_ge d 146975 with hx292_294 | hx292_294
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 146335 + 10 * k := ⟨(d - 146335) / 10, by omega, by omega⟩
          exact run_sound _ 146335 k c6_292 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 146975 + 10 * k := ⟨(d - 146975) / 10, by omega, by omega⟩
          exact run_sound _ 146975 k c6_293 hk
  · rcases Nat.lt_or_ge d 149535 with hx294_300 | hx294_300
    · rcases Nat.lt_or_ge d 148255 with hx294_297 | hx294_297
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 147615 + 10 * k := ⟨(d - 147615) / 10, by omega, by omega⟩
        exact run_sound _ 147615 k c6_294 hk
      · rcases Nat.lt_or_ge d 148895 with hx295_297 | hx295_297
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 148255 + 10 * k := ⟨(d - 148255) / 10, by omega, by omega⟩
          exact run_sound _ 148255 k c6_295 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 148895 + 10 * k := ⟨(d - 148895) / 10, by omega, by omega⟩
          exact run_sound _ 148895 k c6_296 hk
    · rcases Nat.lt_or_ge d 150175 with hx297_300 | hx297_300
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 149535 + 10 * k := ⟨(d - 149535) / 10, by omega, by omega⟩
        exact run_sound _ 149535 k c6_297 hk
      · rcases Nat.lt_or_ge d 150815 with hx298_300 | hx298_300
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 150175 + 10 * k := ⟨(d - 150175) / 10, by omega, by omega⟩
          exact run_sound _ 150175 k c6_298 hk
        · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 150815 + 10 * k := ⟨(d - 150815) / 10, by omega, by omega⟩
          exact run_sound _ 150815 k c6_299 hk

private theorem q6_25 {d : ℕ} (hd10 : d % 10 = 5) (hl : 151455 ≤ d) (hd : d < 152815) :
    ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
  rcases Nat.lt_or_ge d 152095 with hx300_303 | hx300_303
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 151455 + 10 * k := ⟨(d - 151455) / 10, by omega, by omega⟩
    exact run_sound _ 151455 k c6_300 hk
  · rcases Nat.lt_or_ge d 152735 with hx301_303 | hx301_303
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 64 ∧ d = 152095 + 10 * k := ⟨(d - 152095) / 10, by omega, by omega⟩
      exact run_sound _ 152095 k c6_301 hk
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 152735 + 10 * k := ⟨(d - 152735) / 10, by omega, by omega⟩
      exact run_sound _ 152735 k c6_302 hk

theorem r6 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((6 - 1) * d - 1) ^ 2) (h1 : 10 ^ 27 ≤ pr 6 a d) (h2 : pr 6 a d < 10 ^ 28) (hdl : 10005 ≤ d) :
    ¬ IsPalindrome (pr 6 a d) := by
  have hd : d < 152815 := step_lt ha (by decide +kernel) h2
  have key : ∃ S T w, rowb (g6 d) 6 S T d cl6 w = true := by
    rcases Nat.lt_or_ge d 59295 with hx0_26 | hx0_26
    · rcases Nat.lt_or_ge d 19905 with hx0_13 | hx0_13
      · rcases Nat.lt_or_ge d 14465 with hx0_6 | hx0_6
        · rcases Nat.lt_or_ge d 11445 with hx0_3 | hx0_3
          · exact q6_0 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 12905 with hx1_3 | hx1_3
            · exact q6_1 hd10 (by omega) (by omega)
            · exact q6_2 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 16115 with hx3_6 | hx3_6
          · exact q6_3 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 17905 with hx4_6 | hx4_6
            · exact q6_4 hd10 (by omega) (by omega)
            · exact q6_5 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 29405 with hx6_13 | hx6_13
        · rcases Nat.lt_or_ge d 22225 with hx6_9 | hx6_9
          · exact q6_6 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 25155 with hx7_9 | hx7_9
            · exact q6_7 hd10 (by omega) (by omega)
            · exact q6_8 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 43935 with hx9_13 | hx9_13
          · rcases Nat.lt_or_ge d 36255 with hx9_11 | hx9_11
            · exact q6_9 hd10 (by omega) (by omega)
            · exact q6_10 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 51615 with hx11_13 | hx11_13
            · exact q6_11 hd10 (by omega) (by omega)
            · exact q6_12 hd10 (by omega) (by omega)
    · rcases Nat.lt_or_ge d 105375 with hx13_26 | hx13_26
      · rcases Nat.lt_or_ge d 82335 with hx13_19 | hx13_19
        · rcases Nat.lt_or_ge d 66975 with hx13_16 | hx13_16
          · exact q6_13 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 74655 with hx14_16 | hx14_16
            · exact q6_14 hd10 (by omega) (by omega)
            · exact q6_15 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 90015 with hx16_19 | hx16_19
          · exact q6_16 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 97695 with hx17_19 | hx17_19
            · exact q6_17 hd10 (by omega) (by omega)
            · exact q6_18 hd10 (by omega) (by omega)
      · rcases Nat.lt_or_ge d 128415 with hx19_26 | hx19_26
        · rcases Nat.lt_or_ge d 113055 with hx19_22 | hx19_22
          · exact q6_19 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 120735 with hx20_22 | hx20_22
            · exact q6_20 hd10 (by omega) (by omega)
            · exact q6_21 hd10 (by omega) (by omega)
        · rcases Nat.lt_or_ge d 143775 with hx22_26 | hx22_26
          · rcases Nat.lt_or_ge d 136095 with hx22_24 | hx22_24
            · exact q6_22 hd10 (by omega) (by omega)
            · exact q6_23 hd10 (by omega) (by omega)
          · rcases Nat.lt_or_ge d 151455 with hx24_26 | hx24_26
            · exact q6_24 hd10 (by omega) (by omega)
            · exact q6_25 hd10 (by omega) (by omega)
  obtain ⟨S, T, w, hrow⟩ := key
  exact fin_sound e6 cov6 hrow (by decide) (by decide) ha hd10 ha5 hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro a d ha hd10 ha5 hw hs P h1 h2 hpal
  change 10 ^ 27 ≤ ∏ i ∈ range 6, (a + i * d) at h1
  change ∏ i ∈ range 6, (a + i * d) < 10 ^ 28 at h2
  change IsPalindrome (∏ i ∈ range 6, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r6 ha hd10 ha5 hw h1 h2 hs hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2.result
