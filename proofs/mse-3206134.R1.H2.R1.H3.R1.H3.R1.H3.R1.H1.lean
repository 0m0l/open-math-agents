import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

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

private theorem c_6_5 : segs g_6_5 6 5 29 [(46404, 21713), (68117, 31871)] = true := by
  decide +kernel

def g_6_15 (a : ℕ) : ℕ := (((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)

theorem e_6_15 (a : ℕ) : g_6_15 a = pr 6 a 15 := by
  change _ = (((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_15 : segs g_6_15 6 15 29 [(46379, 21713), (68092, 31871)] = true := by
  decide +kernel

def g_6_25 (a : ℕ) : ℕ := (((((a).mul (a.add 25)).mul (a.add 50)).mul (a.add 75)).mul (a.add 100)).mul (a.add 125)

theorem e_6_25 (a : ℕ) : g_6_25 a = pr 6 a 25 := by
  change _ = (((((1 * (a + 0 * 25)) * (a + 1 * 25)) * (a + 2 * 25)) * (a + 3 * 25)) * (a + 4 * 25)) * (a + 5 * 25)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_25 : segs g_6_25 6 25 29 [(46354, 21713), (68067, 31871)] = true := by
  decide +kernel

def g_6_35 (a : ℕ) : ℕ := (((((a).mul (a.add 35)).mul (a.add 70)).mul (a.add 105)).mul (a.add 140)).mul (a.add 175)

theorem e_6_35 (a : ℕ) : g_6_35 a = pr 6 a 35 := by
  change _ = (((((1 * (a + 0 * 35)) * (a + 1 * 35)) * (a + 2 * 35)) * (a + 3 * 35)) * (a + 4 * 35)) * (a + 5 * 35)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_35 : segs g_6_35 6 35 29 [(46329, 21713), (68042, 31871)] = true := by
  decide +kernel

def g_6_45 (a : ℕ) : ℕ := (((((a).mul (a.add 45)).mul (a.add 90)).mul (a.add 135)).mul (a.add 180)).mul (a.add 225)

theorem e_6_45 (a : ℕ) : g_6_45 a = pr 6 a 45 := by
  change _ = (((((1 * (a + 0 * 45)) * (a + 1 * 45)) * (a + 2 * 45)) * (a + 3 * 45)) * (a + 4 * 45)) * (a + 5 * 45)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_45 : segs g_6_45 6 45 29 [(46304, 21713), (68017, 31871)] = true := by
  decide +kernel

def g_6_55 (a : ℕ) : ℕ := (((((a).mul (a.add 55)).mul (a.add 110)).mul (a.add 165)).mul (a.add 220)).mul (a.add 275)

theorem e_6_55 (a : ℕ) : g_6_55 a = pr 6 a 55 := by
  change _ = (((((1 * (a + 0 * 55)) * (a + 1 * 55)) * (a + 2 * 55)) * (a + 3 * 55)) * (a + 4 * 55)) * (a + 5 * 55)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_55 : segs g_6_55 6 55 29 [(46279, 21713), (67992, 31871)] = true := by
  decide +kernel

def g_6_65 (a : ℕ) : ℕ := (((((a).mul (a.add 65)).mul (a.add 130)).mul (a.add 195)).mul (a.add 260)).mul (a.add 325)

theorem e_6_65 (a : ℕ) : g_6_65 a = pr 6 a 65 := by
  change _ = (((((1 * (a + 0 * 65)) * (a + 1 * 65)) * (a + 2 * 65)) * (a + 3 * 65)) * (a + 4 * 65)) * (a + 5 * 65)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_65 : segs g_6_65 6 65 29 [(46254, 21713), (67967, 31871)] = true := by
  decide +kernel

def g_6_75 (a : ℕ) : ℕ := (((((a).mul (a.add 75)).mul (a.add 150)).mul (a.add 225)).mul (a.add 300)).mul (a.add 375)

theorem e_6_75 (a : ℕ) : g_6_75 a = pr 6 a 75 := by
  change _ = (((((1 * (a + 0 * 75)) * (a + 1 * 75)) * (a + 2 * 75)) * (a + 3 * 75)) * (a + 4 * 75)) * (a + 5 * 75)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_75 : segs g_6_75 6 75 29 [(46229, 21713), (67942, 31871)] = true := by
  decide +kernel

def g_6_85 (a : ℕ) : ℕ := (((((a).mul (a.add 85)).mul (a.add 170)).mul (a.add 255)).mul (a.add 340)).mul (a.add 425)

theorem e_6_85 (a : ℕ) : g_6_85 a = pr 6 a 85 := by
  change _ = (((((1 * (a + 0 * 85)) * (a + 1 * 85)) * (a + 2 * 85)) * (a + 3 * 85)) * (a + 4 * 85)) * (a + 5 * 85)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_85 : segs g_6_85 6 85 29 [(46204, 21713), (67917, 31871)] = true := by
  decide +kernel

def g_6_95 (a : ℕ) : ℕ := (((((a).mul (a.add 95)).mul (a.add 190)).mul (a.add 285)).mul (a.add 380)).mul (a.add 475)

theorem e_6_95 (a : ℕ) : g_6_95 a = pr 6 a 95 := by
  change _ = (((((1 * (a + 0 * 95)) * (a + 1 * 95)) * (a + 2 * 95)) * (a + 3 * 95)) * (a + 4 * 95)) * (a + 5 * 95)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_95 : segs g_6_95 6 95 29 [(56170, 11722), (67892, 31871)] = true := by
  decide +kernel

def g_6_105 (a : ℕ) : ℕ := (((((a).mul (a.add 105)).mul (a.add 210)).mul (a.add 315)).mul (a.add 420)).mul (a.add 525)

theorem e_6_105 (a : ℕ) : g_6_105 a = pr 6 a 105 := by
  change _ = (((((1 * (a + 0 * 105)) * (a + 1 * 105)) * (a + 2 * 105)) * (a + 3 * 105)) * (a + 4 * 105)) * (a + 5 * 105)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_105 : segs g_6_105 6 105 29 [(67867, 0), (68645, 31093)] = true := by
  decide +kernel

def g_6_115 (a : ℕ) : ℕ := (((((a).mul (a.add 115)).mul (a.add 230)).mul (a.add 345)).mul (a.add 460)).mul (a.add 575)

theorem e_6_115 (a : ℕ) : g_6_115 a = pr 6 a 115 := by
  change _ = (((((1 * (a + 0 * 115)) * (a + 1 * 115)) * (a + 2 * 115)) * (a + 3 * 115)) * (a + 4 * 115)) * (a + 5 * 115)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_115 : segs g_6_115 6 115 29 [(67842, 0), (82370, 17343)] = true := by
  decide +kernel

def g_6_125 (a : ℕ) : ℕ := (((((a).mul (a.add 125)).mul (a.add 250)).mul (a.add 375)).mul (a.add 500)).mul (a.add 625)

theorem e_6_125 (a : ℕ) : g_6_125 a = pr 6 a 125 := by
  change _ = (((((1 * (a + 0 * 125)) * (a + 1 * 125)) * (a + 2 * 125)) * (a + 3 * 125)) * (a + 4 * 125)) * (a + 5 * 125)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_6_125 : segs g_6_125 6 125 29 [(67818, 0), (97345, 2343)] = true := by
  decide +kernel

def g_7_5 (a : ℕ) : ℕ := ((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)

theorem e_7_5 (a : ℕ) : g_7_5 a = pr 7 a 5 := by
  change _ = ((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_5 : segs g_7_5 7 5 29 [(9986, 3894), (13880, 5412)] = true := by
  decide +kernel

def g_7_15 (a : ℕ) : ℕ := ((((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)).mul (a.add 90)

theorem e_7_15 (a : ℕ) : g_7_15 a = pr 7 a 15 := by
  change _ = ((((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)) * (a + 6 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_15 : segs g_7_15 7 15 29 [(9956, 3894), (13850, 5413)] = true := by
  decide +kernel

def g_7_25 (a : ℕ) : ℕ := ((((((a).mul (a.add 25)).mul (a.add 50)).mul (a.add 75)).mul (a.add 100)).mul (a.add 125)).mul (a.add 150)

theorem e_7_25 (a : ℕ) : g_7_25 a = pr 7 a 25 := by
  change _ = ((((((1 * (a + 0 * 25)) * (a + 1 * 25)) * (a + 2 * 25)) * (a + 3 * 25)) * (a + 4 * 25)) * (a + 5 * 25)) * (a + 6 * 25)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_25 : segs g_7_25 7 25 29 [(9926, 3895), (13821, 5412)] = true := by
  decide +kernel

def g_7_35 (a : ℕ) : ℕ := ((((((a).mul (a.add 35)).mul (a.add 70)).mul (a.add 105)).mul (a.add 140)).mul (a.add 175)).mul (a.add 210)

theorem e_7_35 (a : ℕ) : g_7_35 a = pr 7 a 35 := by
  change _ = ((((((1 * (a + 0 * 35)) * (a + 1 * 35)) * (a + 2 * 35)) * (a + 3 * 35)) * (a + 4 * 35)) * (a + 5 * 35)) * (a + 6 * 35)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_35 : segs g_7_35 7 35 29 [(10921, 2870), (13791, 5412)] = true := by
  decide +kernel

def g_7_45 (a : ℕ) : ℕ := ((((((a).mul (a.add 45)).mul (a.add 90)).mul (a.add 135)).mul (a.add 180)).mul (a.add 225)).mul (a.add 270)

theorem e_7_45 (a : ℕ) : g_7_45 a = pr 7 a 45 := by
  change _ = ((((((1 * (a + 0 * 45)) * (a + 1 * 45)) * (a + 2 * 45)) * (a + 3 * 45)) * (a + 4 * 45)) * (a + 5 * 45)) * (a + 6 * 45)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_7_45 : segs g_7_45 7 45 29 [(13761, 0), (18091, 1082)] = true := by
  decide +kernel

def g_8_5 (a : ℕ) : ℕ := (((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)

theorem e_8_5 (a : ℕ) : g_8_5 a = pr 8 a 5 := by
  change _ = (((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_8_5 : segs g_8_5 8 5 29 [(3145, 1055), (4200, 1406)] = true := by
  decide +kernel

def g_8_15 (a : ℕ) : ℕ := (((((((a).mul (a.add 15)).mul (a.add 30)).mul (a.add 45)).mul (a.add 60)).mul (a.add 75)).mul (a.add 90)).mul (a.add 105)

theorem e_8_15 (a : ℕ) : g_8_15 a = pr 8 a 15 := by
  change _ = (((((((1 * (a + 0 * 15)) * (a + 1 * 15)) * (a + 2 * 15)) * (a + 3 * 15)) * (a + 4 * 15)) * (a + 5 * 15)) * (a + 6 * 15)) * (a + 7 * 15)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_8_15 : segs g_8_15 8 15 29 [(3110, 1055), (4165, 1407)] = true := by
  decide +kernel

def g_9_5 (a : ℕ) : ℕ := ((((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)).mul (a.add 40)

theorem e_9_5 (a : ℕ) : g_9_5 a = pr 9 a 5 := by
  change _ = ((((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)) * (a + 8 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_9_5 : segs g_9_5 9 5 29 [(1272, 377), (1649, 486)] = true := by
  decide +kernel

def g_10_5 (a : ℕ) : ℕ := (((((((((a).mul (a.add 5)).mul (a.add 10)).mul (a.add 15)).mul (a.add 20)).mul (a.add 25)).mul (a.add 30)).mul (a.add 35)).mul (a.add 40)).mul (a.add 45)

theorem e_10_5 (a : ℕ) : g_10_5 a = pr 10 a 5 := by
  change _ = (((((((((1 * (a + 0 * 5)) * (a + 1 * 5)) * (a + 2 * 5)) * (a + 3 * 5)) * (a + 4 * 5)) * (a + 5 * 5)) * (a + 6 * 5)) * (a + 7 * 5)) * (a + 8 * 5)) * (a + 9 * 5)
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private theorem c_10_5 : segs g_10_5 10 5 29 [(609, 163), (772, 206)] = true := by
  decide +kernel

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n a d hn ha hd hd10 ha5 hnar P hge hlt hpal
  change 10 ^ 28 ≤ ∏ i ∈ range n, (a + i * d) at hge
  change ∏ i ∈ range n, (a + i * d) < 10 ^ 30 at hlt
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
    have h5 : 10 ^ 30 ≤ 601 ^ 11 := by norm_num
    omega
  have h6 : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h6 with rfl | rfl | rfl | rfl | rfl
  · have hA : a < 100000 := by
      by_contra hc
      have h1 : 100000 ^ 6 ≤ a ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h2 : 10 ^ 30 ≤ 100000 ^ 6 := by norm_num
      omega
    have hB : (6 - 1) * d - 1 < 633 := by
      by_contra hc
      have h1 : 633 ^ 2 ≤ ((6 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 ∨ d = 25 ∨ d = 35 ∨ d = 45 ∨ d = 55 ∨ d = 65 ∨ d = 75 ∨ d = 85 ∨ d = 95 ∨ d = 105 ∨ d = 115 ∨ d = 125 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact segs_sound e_6_5 ha5 hnar _ 28 c_6_5 (by omega) hge hlt hpal
    · exact segs_sound e_6_15 ha5 hnar _ 28 c_6_15 (by omega) hge hlt hpal
    · exact segs_sound e_6_25 ha5 hnar _ 28 c_6_25 (by omega) hge hlt hpal
    · exact segs_sound e_6_35 ha5 hnar _ 28 c_6_35 (by omega) hge hlt hpal
    · exact segs_sound e_6_45 ha5 hnar _ 28 c_6_45 (by omega) hge hlt hpal
    · exact segs_sound e_6_55 ha5 hnar _ 28 c_6_55 (by omega) hge hlt hpal
    · exact segs_sound e_6_65 ha5 hnar _ 28 c_6_65 (by omega) hge hlt hpal
    · exact segs_sound e_6_75 ha5 hnar _ 28 c_6_75 (by omega) hge hlt hpal
    · exact segs_sound e_6_85 ha5 hnar _ 28 c_6_85 (by omega) hge hlt hpal
    · exact segs_sound e_6_95 ha5 hnar _ 28 c_6_95 (by omega) hge hlt hpal
    · exact segs_sound e_6_105 ha5 hnar _ 28 c_6_105 (by omega) hge hlt hpal
    · exact segs_sound e_6_115 ha5 hnar _ 28 c_6_115 (by omega) hge hlt hpal
    · exact segs_sound e_6_125 ha5 hnar _ 28 c_6_125 (by omega) hge hlt hpal
  · have hA : a < 19307 := by
      by_contra hc
      have h1 : 19307 ^ 7 ≤ a ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have h2 : 10 ^ 30 ≤ 19307 ^ 7 := by norm_num
      omega
    have hB : (7 - 1) * d - 1 < 278 := by
      by_contra hc
      have h1 : 278 ^ 2 ≤ ((7 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 ∨ d = 25 ∨ d = 35 ∨ d = 45 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl
    · exact segs_sound e_7_5 ha5 hnar _ 28 c_7_5 (by omega) hge hlt hpal
    · exact segs_sound e_7_15 ha5 hnar _ 28 c_7_15 (by omega) hge hlt hpal
    · exact segs_sound e_7_25 ha5 hnar _ 28 c_7_25 (by omega) hge hlt hpal
    · exact segs_sound e_7_35 ha5 hnar _ 28 c_7_35 (by omega) hge hlt hpal
    · exact segs_sound e_7_45 ha5 hnar _ 28 c_7_45 (by omega) hge hlt hpal
  · have hA : a < 5624 := by
      by_contra hc
      have h1 : 5624 ^ 8 ≤ a ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have h2 : 10 ^ 30 ≤ 5624 ^ 8 := by norm_num
      omega
    have hB : (8 - 1) * d - 1 < 150 := by
      by_contra hc
      have h1 : 150 ^ 2 ≤ ((8 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 ∨ d = 15 := by omega
    rcases hd' with rfl | rfl
    · exact segs_sound e_8_5 ha5 hnar _ 28 c_8_5 (by omega) hge hlt hpal
    · exact segs_sound e_8_15 ha5 hnar _ 28 c_8_15 (by omega) hge hlt hpal
  · have hA : a < 2155 := by
      by_contra hc
      have h1 : 2155 ^ 9 ≤ a ^ 9 := Nat.pow_le_pow_left (by omega) 9
      have h2 : 10 ^ 30 ≤ 2155 ^ 9 := by norm_num
      omega
    have hB : (9 - 1) * d - 1 < 93 := by
      by_contra hc
      have h1 : 93 ^ 2 ≤ ((9 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 := by omega
    subst hd'
    exact segs_sound e_9_5 ha5 hnar _ 28 c_9_5 (by omega) hge hlt hpal
  · have hA : a < 1000 := by
      by_contra hc
      have h1 : 1000 ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left (by omega) 10
      have h2 : 10 ^ 30 ≤ 1000 ^ 10 := by norm_num
      omega
    have hB : (10 - 1) * d - 1 < 64 := by
      by_contra hc
      have h1 : 64 ^ 2 ≤ ((10 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd' : d = 5 := by omega
    subst hd'
    exact segs_sound e_10_5 ha5 hnar _ 28 c_10_5 (by omega) hge hlt hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.result
