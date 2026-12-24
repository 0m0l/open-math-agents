import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H1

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

/-- One-term test: first compare the outer digits, then the outer eight pairs. -/
def tst (P L1 L : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod P 10) (Nat.div P L1)) (!(out P L 8)) true

theorem tst_false {P L : ℕ} (hL8 : 8 ≤ L) (hpal : IsPalindrome P)
    (hL : (Nat.digits 10 P).length = L) (hhi : P < 10 ^ L) : tst P (10 ^ (L - 1)) L = false := by
  have h := digit_symm hpal hL (show 0 < L by omega)
  have hq : P / 10 ^ (L - 1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', show L - 1 + 1 = L by omega]
    exact hhi
  rw [pow_zero, Nat.div_one, Nat.sub_zero, Nat.mod_eq_of_lt hq] at h
  have hb : Nat.beq (Nat.mod P 10) (Nat.div P (10 ^ (L - 1))) = true := Nat.beq_eq.mpr h
  rw [tst, hb, cond_true, out_true hpal hL 8 hL8]
  rfl

def chk (g : ℕ → ℕ) (L1 L : ℕ) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun s _ => cond (Nat.beq (Nat.mod s 5) 0) true (tst (g s) L1 L))
    (fun f ih s len => cond (Nat.ble len (Nat.pow 2 f)) (ih s len)
      (cond (ih s (Nat.pow 2 f)) (ih (Nat.add s (Nat.pow 2 f)) (Nat.sub len (Nat.pow 2 f))) false)) f

theorem chk_sound {g : ℕ → ℕ} {L a : ℕ} (hL8 : 8 ≤ L) (ha5 : a % 5 ≠ 0)
    (hL : (Nat.digits 10 (g a)).length = L) (hhi : g a < 10 ^ L) (hpal : IsPalindrome (g a)) :
    ∀ f s len, s ≤ a → a < s + len → a < s + 2 ^ f → chk g (10 ^ (L - 1)) L f s len = false
  | 0, s, len, h1, _, h3 => by
    have hs : s = a := by rw [pow_zero] at h3; omega
    subst hs
    change cond (Nat.beq (s % 5) 0) true (tst (g s) (10 ^ (L - 1)) L) = false
    cases hb : Nat.beq (s % 5) 0 with
    | true => exact absurd (Nat.beq_eq.mp hb) ha5
    | false => exact tst_false hL8 hpal hL hhi
  | f + 1, s, len, h1, h2, h3 => by
    rw [pow_succ] at h3
    change cond (Nat.ble len (2 ^ f)) (chk g (10 ^ (L - 1)) L f s len)
      (cond (chk g (10 ^ (L - 1)) L f s (2 ^ f))
        (chk g (10 ^ (L - 1)) L f (s + 2 ^ f) (len - 2 ^ f)) false) = false
    cases hb : Nat.ble len (2 ^ f) with
    | true =>
      have hb' := Nat.le_of_ble_eq_true hb
      exact chk_sound hL8 ha5 hL hhi hpal f s len h1 h2 (by omega)
    | false =>
      by_cases hc : a < s + 2 ^ f
      · rw [chk_sound hL8 ha5 hL hhi hpal f s (2 ^ f) h1 hc hc]
        rfl
      · rw [chk_sound hL8 ha5 hL hhi hpal f (s + 2 ^ f) (len - 2 ^ f) (by omega) (by omega)
          (by omega)]
        cases chk g (10 ^ (L - 1)) L f s (2 ^ f) <;> rfl

/-- Certificate for the `L`-digit products: only first terms in `[s, s + len)` are possible. -/
def seg (g : ℕ → ℕ) (n d L s len : ℕ) : Bool :=
  (Nat.ble (pr n (s - 1) d + 1) (10 ^ (L - 1)) || Nat.ble (4 * (s - 1)) (((n - 1) * d - 1) ^ 2)) &&
  (Nat.ble (10 ^ L) (pr n (s + len) d) && (Nat.ble len (2 ^ 17) && chk g (10 ^ (L - 1)) L 17 s len))

theorem seg_sound {g : ℕ → ℕ} {n d L s len a : ℕ} (hg : ∀ a, g a = pr n a d)
    (h : seg g n d L s len = true) (hL8 : 8 ≤ L)
    (ha5 : a % 5 ≠ 0) (hnar : ((n - 1) * d - 1) ^ 2 < 4 * a)
    (hlo : 10 ^ (L - 1) ≤ pr n a d) (hhi : pr n a d < 10 ^ L) :
    ¬ IsPalindrome (pr n a d) := by
  rw [seg, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have hsa : s ≤ a := by
    by_contra hc
    rcases h1 with h1 | h1
    · have h1 := Nat.le_of_ble_eq_true h1
      have := pr_mono n d (show a ≤ s - 1 by omega)
      omega
    · have h1 := Nat.le_of_ble_eq_true h1
      omega
  have has : a < s + len := by
    by_contra hc
    have := pr_mono n d (show s + len ≤ a by omega)
    omega
  have hlen : (Nat.digits 10 (pr n a d)).length = L := by
    have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (pr n a d) (k := L)).2 hhi
    have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (pr n a d) (k := L - 1)).2 hlo
    omega
  intro hpal
  rw [← hg] at hhi hlen hpal
  rw [chk_sound hL8 ha5 hlen hhi hpal 17 s len hsa has (by omega)] at h4
  exact Bool.false_ne_true h4

def segs (g : ℕ → ℕ) (n d : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | L, (s, len) :: t => seg g n d L s len && segs g n d (L + 1) t

theorem segs_sound {g : ℕ → ℕ} {n d a : ℕ} (hg : ∀ a, g a = pr n a d) (ha5 : a % 5 ≠ 0) (hnar : ((n - 1) * d - 1) ^ 2 < 4 * a) :
    ∀ (l : List (ℕ × ℕ)) (L : ℕ), segs g n d (L + 1) l = true → 8 ≤ L →
      10 ^ L ≤ pr n a d → pr n a d < 10 ^ (L + l.length) → ¬ IsPalindrome (pr n a d)
  | [], L, _, _, h1, h2 => by
    rw [List.length_nil, Nat.add_zero] at h2
    omega
  | (s, len) :: t, L, h, hL, h1, h2 => by
    rw [segs, Bool.and_eq_true] at h
    by_cases hc : pr n a d < 10 ^ (L + 1)
    · exact seg_sound hg h.1 (by omega) ha5 hnar (by simpa using h1) hc
    · refine segs_sound hg ha5 hnar t (L + 1) h.2 (by omega) (by omega) ?_
      rw [List.length_cons] at h2
      rw [show L + 1 + t.length = L + (t.length + 1) by omega]
      exact h2

def g_6_5 (a : ℕ) : ℕ := (((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)

theorem e_6_5 (a : ℕ) : g_6_5 a = pr 6 a 5 := by
  change _ = (((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_5 : segs g_6_5 6 5 17 [(452, 217), (669, 319), (988, 468), (1456, 686), (2142, 1008), (3150, 1480), (4630, 2171), (6801, 3187), (9988, 4678), (14666, 6866), (21532, 10079), (31611, 14793)] = true := by
  decide +kernel

def g_6_15 (a : ℕ) : ℕ := (((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)

theorem e_6_15 (a : ℕ) : g_6_15 a = pr 6 a 15 := by
  change _ = (((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_15 : segs g_6_15 6 15 17 [(645, 0), (963, 0), (1370, 61), (1431, 687), (2118, 1007), (3125, 1480), (4605, 2171), (6776, 3187), (9963, 4678), (14641, 6866), (21507, 10079), (31586, 14793)] = true := by
  decide +kernel

def g_6_25 (a : ℕ) : ℕ := (((((a).mul (a.add 25)).mul (a.add 50)).mul (a.add 75)).mul (a.add 100)).mul (a.add 125)

theorem e_6_25 (a : ℕ) : g_6_25 a = pr 6 a 25 := by
  change _ = (((((1 * (a + 0 * 25)) * (a + 1 * 25)) * (a + 2 * 25)) * (a + 3 * 25)) * (a + 4 * 25)) * (a + 5 * 25)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_25 : segs g_6_25 6 25 17 [(621, 0), (939, 0), (1406, 0), (2093, 0), (3101, 0), (3845, 735), (4580, 2171), (6751, 3187), (9938, 4678), (14616, 6866), (21482, 10079), (31561, 14793)] = true := by
  decide +kernel

def g_6_35 (a : ℕ) : ℕ := (((((a).mul (a.add 35)).mul (a.add 70)).mul (a.add 105)).mul (a.add 140)).mul (a.add 175)

theorem e_6_35 (a : ℕ) : g_6_35 a = pr 6 a 35 := by
  change _ = (((((1 * (a + 0 * 35)) * (a + 1 * 35)) * (a + 2 * 35)) * (a + 3 * 35)) * (a + 4 * 35)) * (a + 5 * 35)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_35 : segs g_6_35 6 35 17 [(597, 0), (915, 0), (1382, 0), (2068, 0), (3076, 0), (4555, 0), (6726, 0), (7570, 2343), (9913, 4678), (14591, 6866), (21457, 10079), (31536, 14793)] = true := by
  decide +kernel

def g_6_45 (a : ℕ) : ℕ := (((((a).mul (a.add 45)).mul (a.add 90)).mul (a.add 135)).mul (a.add 180)).mul (a.add 225)

theorem e_6_45 (a : ℕ) : g_6_45 a = pr 6 a 45 := by
  change _ = (((((1 * (a + 0 * 45)) * (a + 1 * 45)) * (a + 2 * 45)) * (a + 3 * 45)) * (a + 4 * 45)) * (a + 5 * 45)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_45 : segs g_6_45 6 45 17 [(574, 0), (891, 0), (1358, 0), (2044, 0), (3051, 0), (4530, 0), (6701, 0), (9888, 0), (12545, 2021), (14566, 6866), (21432, 10079), (31511, 14793)] = true := by
  decide +kernel

def g_6_55 (a : ℕ) : ℕ := (((((a).mul (a.add 55)).mul (a.add 110)).mul (a.add 165)).mul (a.add 220)).mul (a.add 275)

theorem e_6_55 (a : ℕ) : g_6_55 a = pr 6 a 55 := by
  change _ = (((((1 * (a + 0 * 55)) * (a + 1 * 55)) * (a + 2 * 55)) * (a + 3 * 55)) * (a + 4 * 55)) * (a + 5 * 55)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_55 : segs g_6_55 6 55 17 [(551, 0), (867, 0), (1334, 0), (2019, 0), (3027, 0), (4506, 0), (6677, 0), (9863, 0), (14541, 0), (18770, 2638), (21408, 10078), (31486, 14793)] = true := by
  decide +kernel

def g_6_65 (a : ℕ) : ℕ := (((((a).mul (a.add 65)).mul (a.add 130)).mul (a.add 195)).mul (a.add 260)).mul (a.add 325)

theorem e_6_65 (a : ℕ) : g_6_65 a = pr 6 a 65 := by
  change _ = (((((1 * (a + 0 * 65)) * (a + 1 * 65)) * (a + 2 * 65)) * (a + 3 * 65)) * (a + 4 * 65)) * (a + 5 * 65)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_65 : segs g_6_65 6 65 17 [(528, 0), (844, 0), (1310, 0), (1995, 0), (3002, 0), (4481, 0), (6652, 0), (9839, 0), (14516, 0), (21383, 0), (26245, 5216), (31461, 14793)] = true := by
  decide +kernel

def g_6_75 (a : ℕ) : ℕ := (((((a).mul (a.add 75)).mul (a.add 150)).mul (a.add 225)).mul (a.add 300)).mul (a.add 375)

theorem e_6_75 (a : ℕ) : g_6_75 a = pr 6 a 75 := by
  change _ = (((((1 * (a + 0 * 75)) * (a + 1 * 75)) * (a + 2 * 75)) * (a + 3 * 75)) * (a + 4 * 75)) * (a + 5 * 75)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_75 : segs g_6_75 6 75 17 [(506, 0), (821, 0), (1286, 0), (1971, 0), (2978, 0), (4456, 0), (6627, 0), (9814, 0), (14492, 0), (21358, 0), (31436, 0), (34970, 11259)] = true := by
  decide +kernel

def g_6_85 (a : ℕ) : ℕ := (((((a).mul (a.add 85)).mul (a.add 170)).mul (a.add 255)).mul (a.add 340)).mul (a.add 425)

theorem e_6_85 (a : ℕ) : g_6_85 a = pr 6 a 85 := by
  change _ = (((((1 * (a + 0 * 85)) * (a + 1 * 85)) * (a + 2 * 85)) * (a + 3 * 85)) * (a + 4 * 85)) * (a + 5 * 85)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_85 : segs g_6_85 6 85 17 [(485, 0), (799, 0), (1263, 0), (1947, 0), (2954, 0), (4432, 0), (6602, 0), (9789, 0), (14467, 0), (21333, 0), (31411, 0), (44945, 1259)] = true := by
  decide +kernel

def g_7_5 (a : ℕ) : ℕ := ((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)

theorem e_7_5 (a : ℕ) : g_7_5 a = pr 7 a 5 := by
  change _ = ((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_5 : segs g_7_5 7 5 17 [(211, 43), (254, 104), (358, 146), (504, 201), (705, 281), (986, 389), (1375, 541), (1916, 752), (2668, 1045), (3713, 1452), (5165, 2017), (7182, 2804)] = true := by
  decide +kernel

def g_7_15 (a : ℕ) : ℕ := ((((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)).mul (a.add 90)

theorem e_7_15 (a : ℕ) : g_7_15 a = pr 7 a 15 := by
  change _ = ((((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)) * (a + 6 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_15 : segs g_7_15 7 15 17 [(225, 0), (329, 0), (474, 0), (676, 0), (956, 0), (1345, 0), (1886, 0), (1981, 657), (2638, 1045), (3683, 1452), (5135, 2017), (7152, 2804)] = true := by
  decide +kernel

def g_7_25 (a : ℕ) : ℕ := ((((((a).mul (a.add 25)).mul (a.add 50)).mul (a.add 75)).mul (a.add 100)).mul (a.add 125)).mul (a.add 150)

theorem e_7_25 (a : ℕ) : g_7_25 a = pr 7 a 25 := by
  change _ = ((((((1 * (a + 0 * 25)) * (a + 1 * 25)) * (a + 2 * 25)) * (a + 3 * 25)) * (a + 4 * 25)) * (a + 5 * 25)) * (a + 6 * 25)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_25 : segs g_7_25 7 25 17 [(198, 0), (302, 0), (446, 0), (647, 0), (927, 0), (1316, 0), (1857, 0), (2609, 0), (3653, 0), (5105, 0), (5551, 1572), (7123, 2803)] = true := by
  decide +kernel

def g_8_5 (a : ℕ) : ℕ := (((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)

theorem e_8_5 (a : ℕ) : g_8_5 a = pr 8 a 5 := by
  change _ = (((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_8_5 : segs g_8_5 8 5 17 [(117, 0), (161, 0), (220, 0), (290, 9), (299, 106), (405, 140), (545, 188), (733, 250), (983, 334), (1317, 444), (1761, 593), (2354, 791)] = true := by
  decide +kernel

def g_8_15 (a : ℕ) : ℕ := (((((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)).mul (a.add 90)).mul (a.add 105)

theorem e_8_15 (a : ℕ) : g_8_15 a = pr 8 a 15 := by
  change _ = (((((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)) * (a + 6 * 15)) * (a + 7 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_8_15 : segs g_8_15 8 15 17 [(86, 0), (129, 0), (188, 0), (266, 0), (371, 0), (511, 0), (699, 0), (949, 0), (1282, 0), (1727, 0), (2320, 0), (2705, 405)] = true := by
  decide +kernel

def g_9_5 (a : ℕ) : ℕ := ((((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)).mul (a.add 40)

theorem e_9_5 (a : ℕ) : g_9_5 a = pr 9 a 5 := by
  change _ = ((((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)) * (a + 8 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_9_5 : segs g_9_5 9 5 17 [(59, 0), (81, 0), (110, 0), (148, 0), (196, 0), (259, 0), (340, 0), (381, 64), (445, 135), (580, 175), (755, 226), (981, 291)] = true := by
  decide +kernel

def g_10_5 (a : ℕ) : ℕ := (((((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)).mul (a.add 40)).mul (a.add 45)

theorem e_10_5 (a : ℕ) : g_10_5 a = pr 10 a 5 := by
  change _ = (((((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)) * (a + 8 * 5)) * (a + 9 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_10_5 : segs g_10_5 10 5 17 [(30, 0), (43, 0), (59, 0), (79, 0), (105, 0), (137, 0), (178, 0), (230, 0), (295, 0), (376, 0), (479, 0), (485, 124)] = true := by
  decide +kernel

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n a d hn ha hd hd10 ha5 hnar P hge hlt hpal
  change 10 ^ 16 ≤ ∏ i ∈ range n, (a + i * d) at hge
  change ∏ i ∈ range n, (a + i * d) < 10 ^ 28 at hlt
  change IsPalindrome (∏ i ∈ range n, (a + i * d)) at hpal
  rw [← pr_eq] at hge hlt hpal
  have hpow := pow_le_pr n a d
  have hn10 : n ≤ 10 := by
    by_contra hc
    have h1 : 10 * 5 ≤ (n - 1) * d := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 49 ^ 2 ≤ ((n - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 601 ≤ a := by omega
    have h4 : 601 ^ 11 ≤ a ^ n :=
      (Nat.pow_le_pow_left h3 11).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : 10 ^ 28 ≤ 601 ^ 11 := by norm_num
    omega
  have h6 : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h6 with rfl | rfl | rfl | rfl | rfl
  · have hA : a < 46416 := by
      by_contra hc
      have h1 : 46416 ^ 6 ≤ a ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h2 : 10 ^ 28 ≤ 46416 ^ 6 := by norm_num
      omega
    have hB : (6 - 1) * d - 1 < 431 := by
      by_contra hc
      have h1 : 431 ^ 2 ≤ ((6 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 ∨ d = 25 ∨ d = 35 ∨ d = 45 ∨ d = 55 ∨ d = 65 ∨ d = 75 ∨ d = 85 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact segs_sound e_6_5 ha5 hnar _ 16 c_6_5 (by omega) hge hlt hpal
    · exact segs_sound e_6_15 ha5 hnar _ 16 c_6_15 (by omega) hge hlt hpal
    · exact segs_sound e_6_25 ha5 hnar _ 16 c_6_25 (by omega) hge hlt hpal
    · exact segs_sound e_6_35 ha5 hnar _ 16 c_6_35 (by omega) hge hlt hpal
    · exact segs_sound e_6_45 ha5 hnar _ 16 c_6_45 (by omega) hge hlt hpal
    · exact segs_sound e_6_55 ha5 hnar _ 16 c_6_55 (by omega) hge hlt hpal
    · exact segs_sound e_6_65 ha5 hnar _ 16 c_6_65 (by omega) hge hlt hpal
    · exact segs_sound e_6_75 ha5 hnar _ 16 c_6_75 (by omega) hge hlt hpal
    · exact segs_sound e_6_85 ha5 hnar _ 16 c_6_85 (by omega) hge hlt hpal
  · have hA : a < 10000 := by
      by_contra hc
      have h1 : 10000 ^ 7 ≤ a ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have h2 : 10 ^ 28 ≤ 10000 ^ 7 := by norm_num
      omega
    have hB : (7 - 1) * d - 1 < 200 := by
      by_contra hc
      have h1 : 200 ^ 2 ≤ ((7 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 ∨ d = 25 := by omega
    rcases hd' with rfl | rfl | rfl
    · exact segs_sound e_7_5 ha5 hnar _ 16 c_7_5 (by omega) hge hlt hpal
    · exact segs_sound e_7_15 ha5 hnar _ 16 c_7_15 (by omega) hge hlt hpal
    · exact segs_sound e_7_25 ha5 hnar _ 16 c_7_25 (by omega) hge hlt hpal
  · have hA : a < 3163 := by
      by_contra hc
      have h1 : 3163 ^ 8 ≤ a ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have h2 : 10 ^ 28 ≤ 3163 ^ 8 := by norm_num
      omega
    have hB : (8 - 1) * d - 1 < 113 := by
      by_contra hc
      have h1 : 113 ^ 2 ≤ ((8 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 := by omega
    rcases hd' with rfl | rfl
    · exact segs_sound e_8_5 ha5 hnar _ 16 c_8_5 (by omega) hge hlt hpal
    · exact segs_sound e_8_15 ha5 hnar _ 16 c_8_15 (by omega) hge hlt hpal
  · have hA : a < 1292 := by
      by_contra hc
      have h1 : 1292 ^ 9 ≤ a ^ 9 := Nat.pow_le_pow_left (by omega) 9
      have h2 : 10 ^ 28 ≤ 1292 ^ 9 := by norm_num
      omega
    have hB : (9 - 1) * d - 1 < 72 := by
      by_contra hc
      have h1 : 72 ^ 2 ≤ ((9 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 := by omega
    subst hd'
    exact segs_sound e_9_5 ha5 hnar _ 16 c_9_5 (by omega) hge hlt hpal
  · have hA : a < 631 := by
      by_contra hc
      have h1 : 631 ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left (by omega) 10
      have h2 : 10 ^ 28 ≤ 631 ^ 10 := by norm_num
      omega
    have hB : (10 - 1) * d - 1 < 51 := by
      by_contra hc
      have h1 : 51 ^ 2 ≤ ((10 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 := by omega
    subst hd'
    exact segs_sound e_10_5 ha5 hnar _ 16 c_10_5 (by omega) hge hlt hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H1.result
