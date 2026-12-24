import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1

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
  (Nat.ble s 1 || Nat.ble (pr n (s - 1) d + 1) (10 ^ (L - 1))) &&
  ((Nat.ble (10 ^ L) (pr n (s + len) d) || Nat.ble (((n - 1) * d - 1) ^ 2 + 1) (4 * (s + len))) &&
    (Nat.ble len (2 ^ 13) && chk g (10 ^ (L - 1)) L 13 s len))

theorem seg_sound {g : ℕ → ℕ} {n d L s len a : ℕ} (hg : ∀ a, g a = pr n a d)
    (h : seg g n d L s len = true) (hL8 : 8 ≤ L) (ha : 1 ≤ a)
    (ha5 : a % 5 ≠ 0) (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2)
    (hlo : 10 ^ (L - 1) ≤ pr n a d) (hhi : pr n a d < 10 ^ L) :
    ¬ IsPalindrome (pr n a d) := by
  rw [seg, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h3 := Nat.le_of_ble_eq_true h3
  have hsa : s ≤ a := by
    by_contra hc
    rcases h1 with h1 | h1
    · have h1 := Nat.le_of_ble_eq_true h1
      omega
    · have h1 := Nat.le_of_ble_eq_true h1
      have := pr_mono n d (show a ≤ s - 1 by omega)
      omega
  have has : a < s + len := by
    by_contra hc
    rcases h2 with h2 | h2
    · have h2 := Nat.le_of_ble_eq_true h2
      have := pr_mono n d (show s + len ≤ a by omega)
      omega
    · have h2 := Nat.le_of_ble_eq_true h2
      omega
  have hlen : (Nat.digits 10 (pr n a d)).length = L := by
    have u1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (pr n a d) (k := L)).2 hhi
    have u2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (pr n a d) (k := L - 1)).2 hlo
    omega
  intro hpal
  rw [← hg] at hhi hlen hpal
  rw [chk_sound hL8 ha5 hlen hhi hpal 13 s len hsa has (by omega)] at h4
  exact Bool.false_ne_true h4

def segs (g : ℕ → ℕ) (n d : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | L, (s, len) :: t => seg g n d L s len && segs g n d (L + 1) t

theorem segs_sound {g : ℕ → ℕ} {n d a : ℕ} (hg : ∀ a, g a = pr n a d) (ha : 1 ≤ a)
    (ha5 : a % 5 ≠ 0) (hw : 4 * a ≤ ((n - 1) * d - 1) ^ 2) :
    ∀ (l : List (ℕ × ℕ)) (L : ℕ), segs g n d (L + 1) l = true → 8 ≤ L →
      10 ^ L ≤ pr n a d → pr n a d < 10 ^ (L + l.length) → ¬ IsPalindrome (pr n a d)
  | [], L, _, _, h1, h2 => by
    rw [List.length_nil, Nat.add_zero] at h2
    omega
  | (s, len) :: t, L, h, hL, h1, h2 => by
    rw [segs, Bool.and_eq_true] at h
    by_cases hc : pr n a d < 10 ^ (L + 1)
    · exact seg_sound hg h.1 (by omega) ha ha5 hw (by simpa using h1) hc
    · refine segs_sound hg ha ha5 hw t (L + 1) h.2 (by omega) (by omega) ?_
      rw [List.length_cons] at h2
      rw [show L + 1 + t.length = L + (t.length + 1) by omega]
      exact h2

/-- Certificates for the steps `d0, d0 + 10, ...`; `D` digit lengths starting from 23. -/
def run (g : ℕ → ℕ → ℕ) (n D : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | d0, (d, l) :: t => (Nat.beq d d0 && Nat.beq l.length D) && (segs (g d) n d 23 l && run g n D (d + 10) t)

theorem run_sound {g : ℕ → ℕ → ℕ} {n D a : ℕ} (hg : ∀ d a, g d a = pr n a d) (ha : 1 ≤ a)
    (ha5 : a % 5 ≠ 0) :
    ∀ (C : List (ℕ × List (ℕ × ℕ))) (d0 k : ℕ), run g n D d0 C = true → k < C.length →
      4 * a ≤ ((n - 1) * (d0 + 10 * k) - 1) ^ 2 →
      10 ^ 22 ≤ pr n a (d0 + 10 * k) → pr n a (d0 + 10 * k) < 10 ^ (22 + D) →
      ¬ IsPalindrome (pr n a (d0 + 10 * k))
  | [], _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | (d, l) :: t, d0, k, h, hk, hw, h1, h2 => by
    rw [run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨e1, e2⟩, h3, h4⟩ := h
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.eq_of_beq_eq_true e2
    subst e1
    subst e2
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero] at hw h1 h2 ⊢
      exact segs_sound (hg d) ha ha5 hw l 22 h3 (by omega) h1 h2
    | succ k =>
      rw [show d + 10 * (k + 1) = d + 10 + 10 * k by omega] at hw h1 h2 ⊢
      rw [List.length_cons] at hk
      exact run_sound hg ha ha5 t (d + 10) k h4 (by omega) hw h1 h2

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

private theorem c6_0 : run g6 6 1 5 [(5, [(145, 0)]),
  (15, [(1370, 0)]),
  (25, [(3845, 0)]),
  (35, [(4555, 2171)]),
  (45, [(4530, 2171)]),
  (55, [(4506, 2171)]),
  (65, [(4481, 2171)]),
  (75, [(4456, 2171)])] = true := by
  decide +kernel

private theorem c6_1 : run g6 6 1 85 [(85, [(4432, 2170)]),
  (95, [(4407, 2171)]),
  (105, [(4383, 2170)]),
  (115, [(4359, 2170)]),
  (125, [(4334, 2170)])] = true := by
  decide +kernel

private theorem c6_2 : run g6 6 1 135 [(135, [(4310, 2170)]),
  (145, [(4286, 2169)]),
  (155, [(4262, 2169)]),
  (165, [(4238, 2169)]),
  (175, [(4214, 2168)])] = true := by
  decide +kernel

private theorem c6_3 : run g6 6 1 185 [(185, [(4190, 2168)]),
  (195, [(4167, 2167)]),
  (205, [(4143, 2167)]),
  (215, [(4119, 2167)]),
  (225, [(4096, 2166)])] = true := by
  decide +kernel

private theorem c6_4 : run g6 6 1 235 [(235, [(4072, 2166)]),
  (245, [(4048, 2166)]),
  (255, [(4025, 2165)]),
  (265, [(4002, 2164)]),
  (275, [(3978, 2164)])] = true := by
  decide +kernel

private theorem c6_5 : run g6 6 1 285 [(285, [(3955, 2163)]),
  (295, [(3932, 2163)]),
  (305, [(3909, 2162)]),
  (315, [(3886, 2161)]),
  (325, [(3863, 2161)])] = true := by
  decide +kernel

private theorem c6_6 : run g6 6 1 335 [(335, [(3840, 2160)]),
  (345, [(3817, 2159)]),
  (355, [(3794, 2159)]),
  (365, [(3772, 2157)]),
  (375, [(3749, 2157)])] = true := by
  decide +kernel

private theorem c6_7 : run g6 6 1 385 [(385, [(3726, 2157)]),
  (395, [(3704, 2155)]),
  (405, [(3681, 2155)]),
  (415, [(3659, 2154)]),
  (425, [(3637, 2153)])] = true := by
  decide +kernel

private theorem c6_8 : run g6 6 1 435 [(435, [(3614, 2152)]),
  (445, [(3592, 2151)]),
  (455, [(3570, 2150)]),
  (465, [(3548, 2149)]),
  (475, [(3526, 2148)])] = true := by
  decide +kernel

private theorem c6_9 : run g6 6 1 485 [(485, [(3504, 2147)]),
  (495, [(3482, 2146)]),
  (505, [(3460, 2146)]),
  (515, [(3438, 2145)]),
  (525, [(3417, 2143)])] = true := by
  decide +kernel

private theorem c6_10 : run g6 6 1 535 [(535, [(3395, 2142)]),
  (545, [(3373, 2142)]),
  (555, [(3352, 2140)]),
  (565, [(3330, 2139)]),
  (575, [(3309, 2138)])] = true := by
  decide +kernel

private theorem c6_11 : run g6 6 1 585 [(585, [(3288, 2136)]),
  (595, [(3266, 2136)]),
  (605, [(3245, 2134)]),
  (615, [(3224, 2133)]),
  (625, [(3203, 2132)])] = true := by
  decide +kernel

private theorem c6_12 : run g6 6 1 635 [(635, [(3182, 2130)]),
  (645, [(3161, 2129)]),
  (655, [(3140, 2128)]),
  (665, [(3120, 2126)]),
  (675, [(3099, 2125)])] = true := by
  decide +kernel

private theorem c6_13 : run g6 6 1 685 [(685, [(3078, 2124)]),
  (695, [(3058, 2122)]),
  (705, [(3037, 2121)]),
  (715, [(3017, 2119)]),
  (725, [(2996, 2118)])] = true := by
  decide +kernel

private theorem c6_14 : run g6 6 1 735 [(735, [(2976, 2116)]),
  (745, [(2956, 2114)]),
  (755, [(2935, 2113)]),
  (765, [(2915, 2112)]),
  (775, [(2895, 2110)])] = true := by
  decide +kernel

private theorem c6_15 : run g6 6 1 785 [(785, [(2875, 2108)]),
  (795, [(2855, 2107)]),
  (805, [(2835, 2105)]),
  (815, [(2815, 2104)]),
  (825, [(2796, 2101)])] = true := by
  decide +kernel

private theorem c6_16 : run g6 6 1 835 [(835, [(2776, 2100)]),
  (845, [(2756, 2099)]),
  (855, [(2737, 2096)]),
  (865, [(2717, 2095)]),
  (875, [(2698, 2093)])] = true := by
  decide +kernel

private theorem c6_17 : run g6 6 1 885 [(885, [(2679, 2091)]),
  (895, [(2659, 2089)]),
  (905, [(2640, 2087)]),
  (915, [(2621, 2085)]),
  (925, [(2602, 2083)])] = true := by
  decide +kernel

private theorem c6_18 : run g6 6 1 935 [(935, [(2583, 2081)]),
  (945, [(2564, 2079)]),
  (955, [(2545, 2077)]),
  (965, [(2527, 2075)]),
  (975, [(2508, 2073)])] = true := by
  decide +kernel

private theorem c6_19 : run g6 6 1 985 [(985, [(2489, 2071)]),
  (995, [(2471, 2068)]),
  (1005, [(2452, 2067)]),
  (1015, [(2434, 2064)]),
  (1025, [(2415, 2063)])] = true := by
  decide +kernel

private theorem c6_20 : run g6 6 1 1035 [(1035, [(2397, 2060)]),
  (1045, [(2379, 2058)]),
  (1055, [(2361, 2055)]),
  (1065, [(2342, 2054)]),
  (1075, [(2324, 2051)])] = true := by
  decide +kernel

private theorem c6_21 : run g6 6 1 1085 [(1085, [(2306, 2049)]),
  (1095, [(2289, 2046)]),
  (1105, [(2271, 2044)]),
  (1115, [(2253, 2041)]),
  (1125, [(2235, 2039)])] = true := by
  decide +kernel

private theorem c6_22 : run g6 6 1 1135 [(1135, [(2218, 2036)]),
  (1145, [(2200, 2034)]),
  (1155, [(2183, 2031)]),
  (1165, [(2165, 2029)]),
  (1175, [(2148, 2026)])] = true := by
  decide +kernel

private theorem c6_23 : run g6 6 1 1185 [(1185, [(2131, 2024)]),
  (1195, [(2114, 2021)]),
  (1205, [(2096, 2019)]),
  (1215, [(2079, 2016)]),
  (1225, [(2062, 2014)])] = true := by
  decide +kernel

private theorem c6_24 : run g6 6 1 1235 [(1235, [(2046, 2010)]),
  (1245, [(2029, 2008)]),
  (1255, [(2012, 2005)]),
  (1265, [(1995, 2003)]),
  (1275, [(1979, 1999)])] = true := by
  decide +kernel

private theorem c6_25 : run g6 6 1 1285 [(1285, [(1962, 1997)]),
  (1295, [(1946, 1993)]),
  (1305, [(1929, 1991)]),
  (1315, [(1913, 1988)]),
  (1325, [(1897, 1985)]),
  (1335, [(1881, 1981)])] = true := by
  decide +kernel

private theorem c6_26 : run g6 6 1 1345 [(1345, [(1865, 1978)]),
  (1355, [(1849, 1975)]),
  (1365, [(1833, 1972)]),
  (1375, [(1817, 1969)]),
  (1385, [(1801, 1966)]),
  (1395, [(1785, 1963)])] = true := by
  decide +kernel

private theorem c6_27 : run g6 6 1 1405 [(1405, [(1770, 1960)]),
  (1415, [(1754, 1957)]),
  (1425, [(1739, 1953)]),
  (1435, [(1723, 1950)]),
  (1445, [(1708, 1947)]),
  (1455, [(1693, 1943)])] = true := by
  decide +kernel

private theorem c6_28 : run g6 6 1 1465 [(1465, [(1677, 1941)]),
  (1475, [(1662, 1937)]),
  (1485, [(1647, 1934)]),
  (1495, [(1632, 1930)]),
  (1505, [(1617, 1927)]),
  (1515, [(1603, 1923)])] = true := by
  decide +kernel

private theorem c6_29 : run g6 6 1 1525 [(1525, [(1588, 1919)]),
  (1535, [(1573, 1916)]),
  (1545, [(1559, 1912)]),
  (1555, [(1544, 1909)]),
  (1565, [(1530, 1905)]),
  (1575, [(1515, 1902)])] = true := by
  decide +kernel

private theorem c6_30 : run g6 6 1 1585 [(1585, [(1501, 1898)]),
  (1595, [(1487, 1894)]),
  (1605, [(1473, 1890)]),
  (1615, [(1459, 1886)]),
  (1625, [(1445, 1882)]),
  (1635, [(1431, 1879)])] = true := by
  decide +kernel

private theorem c6_31 : run g6 6 1 1645 [(1645, [(1417, 1875)]),
  (1655, [(1404, 1870)]),
  (1665, [(1390, 1867)]),
  (1675, [(1376, 1863)])] = true := by
  decide +kernel

theorem r6 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (hw : 4 * a ≤ ((6 - 1) * d - 1) ^ 2) (h1 : 10 ^ 22 ≤ pr 6 a d) (h2 : pr 6 a d < 10 ^ 23) (hd : d < 1685) :
    ¬ IsPalindrome (pr 6 a d) := by
  by_cases hd0 : d < 85
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ d = 5 + 10 * k := ⟨(d - 5) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 5 k c6_0 hk hw h1 h2
  by_cases hd1 : d < 135
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 85 + 10 * k := ⟨(d - 85) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 85 k c6_1 hk hw h1 h2
  by_cases hd2 : d < 185
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 135 + 10 * k := ⟨(d - 135) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 135 k c6_2 hk hw h1 h2
  by_cases hd3 : d < 235
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 185 + 10 * k := ⟨(d - 185) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 185 k c6_3 hk hw h1 h2
  by_cases hd4 : d < 285
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 235 + 10 * k := ⟨(d - 235) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 235 k c6_4 hk hw h1 h2
  by_cases hd5 : d < 335
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 285 + 10 * k := ⟨(d - 285) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 285 k c6_5 hk hw h1 h2
  by_cases hd6 : d < 385
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 335 + 10 * k := ⟨(d - 335) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 335 k c6_6 hk hw h1 h2
  by_cases hd7 : d < 435
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 385 + 10 * k := ⟨(d - 385) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 385 k c6_7 hk hw h1 h2
  by_cases hd8 : d < 485
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 435 + 10 * k := ⟨(d - 435) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 435 k c6_8 hk hw h1 h2
  by_cases hd9 : d < 535
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 485 + 10 * k := ⟨(d - 485) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 485 k c6_9 hk hw h1 h2
  by_cases hd10 : d < 585
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 535 + 10 * k := ⟨(d - 535) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 535 k c6_10 hk hw h1 h2
  by_cases hd11 : d < 635
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 585 + 10 * k := ⟨(d - 585) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 585 k c6_11 hk hw h1 h2
  by_cases hd12 : d < 685
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 635 + 10 * k := ⟨(d - 635) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 635 k c6_12 hk hw h1 h2
  by_cases hd13 : d < 735
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 685 + 10 * k := ⟨(d - 685) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 685 k c6_13 hk hw h1 h2
  by_cases hd14 : d < 785
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 735 + 10 * k := ⟨(d - 735) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 735 k c6_14 hk hw h1 h2
  by_cases hd15 : d < 835
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 785 + 10 * k := ⟨(d - 785) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 785 k c6_15 hk hw h1 h2
  by_cases hd16 : d < 885
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 835 + 10 * k := ⟨(d - 835) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 835 k c6_16 hk hw h1 h2
  by_cases hd17 : d < 935
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 885 + 10 * k := ⟨(d - 885) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 885 k c6_17 hk hw h1 h2
  by_cases hd18 : d < 985
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 935 + 10 * k := ⟨(d - 935) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 935 k c6_18 hk hw h1 h2
  by_cases hd19 : d < 1035
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 985 + 10 * k := ⟨(d - 985) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 985 k c6_19 hk hw h1 h2
  by_cases hd20 : d < 1085
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1035 + 10 * k := ⟨(d - 1035) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1035 k c6_20 hk hw h1 h2
  by_cases hd21 : d < 1135
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1085 + 10 * k := ⟨(d - 1085) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1085 k c6_21 hk hw h1 h2
  by_cases hd22 : d < 1185
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1135 + 10 * k := ⟨(d - 1135) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1135 k c6_22 hk hw h1 h2
  by_cases hd23 : d < 1235
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1185 + 10 * k := ⟨(d - 1185) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1185 k c6_23 hk hw h1 h2
  by_cases hd24 : d < 1285
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 5 ∧ d = 1235 + 10 * k := ⟨(d - 1235) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1235 k c6_24 hk hw h1 h2
  by_cases hd25 : d < 1345
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1285 + 10 * k := ⟨(d - 1285) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1285 k c6_25 hk hw h1 h2
  by_cases hd26 : d < 1405
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1345 + 10 * k := ⟨(d - 1345) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1345 k c6_26 hk hw h1 h2
  by_cases hd27 : d < 1465
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1405 + 10 * k := ⟨(d - 1405) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1405 k c6_27 hk hw h1 h2
  by_cases hd28 : d < 1525
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1465 + 10 * k := ⟨(d - 1465) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1465 k c6_28 hk hw h1 h2
  by_cases hd29 : d < 1585
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1525 + 10 * k := ⟨(d - 1525) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1525 k c6_29 hk hw h1 h2
  by_cases hd30 : d < 1645
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 6 ∧ d = 1585 + 10 * k := ⟨(d - 1585) / 10, by omega, by omega⟩
    exact run_sound e6 ha ha5 _ 1585 k c6_30 hk hw h1 h2
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ d = 1645 + 10 * k := ⟨(d - 1645) / 10, by omega, by omega⟩
  exact run_sound e6 ha ha5 _ 1645 k c6_31 hk hw h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro a d ha hd10 ha5 hw hd P h1 h2 hpal
  change 10 ^ 22 ≤ ∏ i ∈ range 6, (a + i * d) at h1
  change ∏ i ∈ range 6, (a + i * d) < 10 ^ 23 at h2
  change IsPalindrome (∏ i ∈ range 6, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  exact r6 ha hd10 ha5 hw h1 h2 hd hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1.result
