import OMAReductions.R_oeis_a268112_R1_H2_R1

-- Step oeis-a268112.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a268112.R1.H2.R1
-- Credit: Claude (claude-opus-5-5)
-- Method: H(c) = S(c) + H(c/7)/7 with S(c) the 7-free part; S tracked as a fraction modulo 7^11
-- (kernel-checked divide-and-conquer segment sums); the tree J(7) is closed by strong induction.

open OMA.S_oeis_a268112

namespace A268

def M : ℕ := 7 ^ 11

def g (i : ℕ) : ℚ := if 7 ∣ i then 0 else 1 / i

def S (m : ℕ) : ℚ := ∑ i ∈ Finset.Ioc 0 m, g i

def cmb (p q : ℕ × ℕ) : ℕ × ℕ := ((p.1 * q.2 + q.1 * p.2) % M, (p.2 * q.2) % M)

def sng (i : ℕ) : ℕ × ℕ := if i % 7 = 0 then (0, 1) else (1, i % M)

def lin (lo : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => cmb (lin lo n) (sng (lo + n + 1))

def seg : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, n => lin lo n
  | d + 1, lo, n => if n ≤ 1 then lin lo n else cmb (seg d lo (n / 2)) (seg d (lo + n / 2) (n - n / 2))

def Rep (x : ℚ) (p : ℕ × ℕ) : Prop :=
  ∃ a b : ℕ, ¬ 7 ∣ b ∧ x = a / b ∧ a % M = p.1 ∧ b % M = p.2

lemma rep_zero : Rep 0 (0, 1) := ⟨0, 1, by norm_num, by simp, by simp, by simp [M]⟩

lemma rep_cmb {x y : ℚ} {p q : ℕ × ℕ} (hx : Rep x p) (hy : Rep y q) : Rep (x + y) (cmb p q) := by
  obtain ⟨a1, b1, h1, rfl, ha1, hb1⟩ := hx
  obtain ⟨a2, b2, h2, rfl, ha2, hb2⟩ := hy
  have hp : Nat.Prime 7 := by norm_num
  have hb1' : (b1 : ℚ) ≠ 0 := by
    have : b1 ≠ 0 := by rintro rfl; exact h1 (dvd_zero 7)
    exact_mod_cast this
  have hb2' : (b2 : ℚ) ≠ 0 := by
    have : b2 ≠ 0 := by rintro rfl; exact h2 (dvd_zero 7)
    exact_mod_cast this
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h1 h
    · exact h2 h
  · push_cast
    field_simp
  · simp only [cmb]
    rw [← ha1, ← ha2, ← hb1, ← hb2]
    simp [Nat.add_mod, Nat.mul_mod]
  · simp only [cmb]
    rw [← hb1, ← hb2]
    simp [Nat.mul_mod]

lemma rep_sng (i : ℕ) : Rep (g i) (sng i) := by
  unfold g sng
  by_cases h : 7 ∣ i
  · rw [if_pos h, if_pos (Nat.mod_eq_zero_of_dvd h)]
    exact rep_zero
  · have : ¬ i % 7 = 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
    rw [if_neg h, if_neg this]
    exact ⟨1, i, h, by simp, by simp [M], rfl⟩

lemma lin_spec (lo n : ℕ) : Rep (∑ i ∈ Finset.Ioc lo (lo + n), g i) (lin lo n) := by
  induction n with
  | zero => simpa [lin] using rep_zero
  | succ n ih =>
    rw [show lo + (n + 1) = (lo + n) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    exact rep_cmb ih (rep_sng _)

lemma seg_spec (d : ℕ) : ∀ lo n : ℕ, Rep (∑ i ∈ Finset.Ioc lo (lo + n), g i) (seg d lo n) := by
  induction d with
  | zero => intro lo n; exact lin_spec lo n
  | succ d ih =>
    intro lo n
    simp only [seg]
    split_ifs with h
    · exact lin_spec lo n
    · have := rep_cmb (ih lo (n / 2)) (ih (lo + n / 2) (n - n / 2))
      rw [Finset.sum_Ioc_consecutive _ (by omega) (by omega)] at this
      rwa [show lo + n / 2 + (n - n / 2) = lo + n by omega] at this

lemma S_seg (lo n : ℕ) {p : ℕ × ℕ} (hS : Rep (S lo) p) (d : ℕ) :
    Rep (S (lo + n)) (cmb p (seg d lo n)) := by
  have := rep_cmb hS (seg_spec d lo n)
  rwa [S, Finset.sum_Ioc_consecutive _ (by omega) (by omega)] at this

lemma S_zero : Rep (S 0) (0, 1) := by simpa [S] using rep_zero

lemma H_succ (c : ℕ) : H (c + 1) = H c + 1 / (c + 1 : ℕ) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma S_succ (c : ℕ) : S (c + 1) = S c + g (c + 1) := by
  unfold S
  rw [Finset.sum_Ioc_succ_top (by omega)]

lemma H_decomp (c : ℕ) : H c = S c + H (c / 7) / 7 := by
  induction c with
  | zero => simp [H, S]
  | succ c ih =>
    rw [H_succ, S_succ, ih, Nat.succ_div]
    unfold g
    by_cases h : 7 ∣ c + 1
    · rw [if_pos h, if_pos h, H_succ]
      obtain ⟨t, ht⟩ := h
      have : c / 7 + 1 = t := by omega
      rw [this, ht]
      push_cast
      have : (t : ℚ) ≠ 0 := by
        have : t ≠ 0 := by omega
        exact_mod_cast this
      field_simp
      ring
    · rw [if_neg h, if_neg h]
      simp
      ring

def GoodH (c N D e : ℕ) : Prop :=
  ∃ n d : ℕ, ¬ 7 ∣ d ∧ H c = n / (7 ^ e * d) ∧ n % M = N ∧ d % M = D

lemma goodH_zero : GoodH 0 0 1 0 := ⟨0, 1, by norm_num, by simp [H], by simp, by simp [M]⟩

lemma goodH_step {c N1 D1 e1 a b : ℕ} (h1 : GoodH (c / 7) N1 D1 e1) (hS : Rep (S c) (a, b)) :
    GoodH c ((a * 7 ^ (e1 + 1) * D1 + N1 * b) % M) ((b * D1) % M) (e1 + 1) := by
  obtain ⟨n1, d1, hd1, hH, hn1, hD1⟩ := h1
  obtain ⟨a', b', hb', hS', ha', hbb⟩ := hS
  simp only at ha' hbb
  have hp : Nat.Prime 7 := by norm_num
  have hb0 : (b' : ℚ) ≠ 0 := by
    have : b' ≠ 0 := by rintro rfl; exact hb' (dvd_zero 7)
    exact_mod_cast this
  have hd0 : (d1 : ℚ) ≠ 0 := by
    have : d1 ≠ 0 := by rintro rfl; exact hd1 (dvd_zero 7)
    exact_mod_cast this
  refine ⟨a' * 7 ^ (e1 + 1) * d1 + n1 * b', b' * d1, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hb' h
    · exact hd1 h
  · rw [H_decomp, hS', hH]
    push_cast
    field_simp
    ring
  · rw [← ha', ← hD1, ← hn1, ← hbb]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  · rw [← hbb, ← hD1]
    simp [Nat.mul_mod]

lemma not_dvd_of_goodH {c N D e t : ℕ} (h : GoodH c N D e) (ht : 1 ≤ t) (het : e + t ≤ 11)
    (hN : N % 7 ^ (e + t) ≠ 0) : ¬ (7 : ℤ) ^ t ∣ (H c).num := by
  obtain ⟨n, d, hd, hH, hn, -⟩ := h
  intro hdiv
  apply hN
  rw [← hn, M, Nat.mod_mod_of_dvd _ (pow_dvd_pow 7 het)]
  apply Nat.mod_eq_zero_of_dvd
  have hd0 : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; exact hd (dvd_zero 7)
    exact_mod_cast this
  have hqQ : ((H c).num : ℚ) * (7 ^ e * d) = n * (H c).den := by
    have h1 := Rat.mul_den_eq_num (H c)
    rw [← h1, hH]
    field_simp
  have hqZ : (H c).num * (7 ^ e * d) = (n : ℤ) * (H c).den := by exact_mod_cast hqQ
  have h7num : (7 : ℤ) ∣ (H c).num := (dvd_pow_self 7 (by omega)).trans hdiv
  have h7den : ¬ 7 ∣ (H c).den := by
    intro h7
    have hr := (H c).reduced
    have : 7 ∣ Nat.gcd (H c).num.natAbs (H c).den :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h7num) h7
    rw [hr] at this
    norm_num at this
  have hcopN : Nat.Coprime (7 ^ (e + t)) (H c).den :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7den)
  have hcop : IsCoprime ((7 : ℤ) ^ (e + t)) ((H c).den : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 hcopN
    simpa using this
  have hdvd : (7 : ℤ) ^ (e + t) ∣ (n : ℤ) * (H c).den := by
    rw [← hqZ, pow_add, mul_comm ((7 : ℤ) ^ e)]
    exact mul_dvd_mul hdiv (Dvd.intro _ rfl)
  have := hcop.dvd_of_dvd_mul_right hdvd
  exact_mod_cast this



lemma S_seg' {lo n hi : ℕ} {p : ℕ × ℕ} (hS : Rep (S lo) p) (h : lo + n = hi) {q : ℕ × ℕ}
    (hq : cmb p (seg 20 lo n) = q) : Rep (S hi) q := by
  subst h; rw [← hq]; exact S_seg lo n hS 20

lemma goodH_step' {c v N1 D1 e1 a b N D e : ℕ} (hv : c / 7 = v) (h1 : GoodH v N1 D1 e1)
    (hS : Rep (S c) (a, b)) (hN : (a * 7 ^ (e1 + 1) * D1 + N1 * b) % M = N)
    (hD : (b * D1) % M = D) (he : e1 + 1 = e) : GoodH c N D e := by
  subst hN hD he; rw [← hv] at h1; exact goodH_step h1 hS

lemma s_0 : Rep (S 0) (0, 1) := S_zero
lemma h_0 : GoodH 0 0 1 0 := goodH_zero

lemma s_1 : Rep (S 1) (1, 1) :=
  S_seg' s_0 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2 : Rep (S 2) (3, 2) :=
  S_seg' s_1 (n := 1) (by norm_num) (by decide +kernel)
lemma s_3 : Rep (S 3) (11, 6) :=
  S_seg' s_2 (n := 1) (by norm_num) (by decide +kernel)
lemma s_4 : Rep (S 4) (50, 24) :=
  S_seg' s_3 (n := 1) (by norm_num) (by decide +kernel)
lemma s_5 : Rep (S 5) (274, 120) :=
  S_seg' s_4 (n := 1) (by norm_num) (by decide +kernel)
lemma s_6 : Rep (S 6) (1764, 720) :=
  S_seg' s_5 (n := 1) (by norm_num) (by decide +kernel)
lemma s_42 : Rep (S 42) (1065525678, 1250432898) :=
  S_seg' s_6 (n := 36) (by norm_num) (by decide +kernel)
lemma s_43 : Rep (S 43) (1589521963, 380792553) :=
  S_seg' s_42 (n := 1) (by norm_num) (by decide +kernel)
lemma s_44 : Rep (S 44) (1113322920, 936258388) :=
  S_seg' s_43 (n := 1) (by norm_num) (by decide +kernel)
lemma s_45 : Rep (S 45) (1602621213, 607765857) :=
  S_seg' s_44 (n := 1) (by norm_num) (by decide +kernel)
lemma s_46 : Rep (S 46) (1167252164, 274655020) :=
  S_seg' s_45 (n := 1) (by norm_num) (by decide +kernel)
lemma s_47 : Rep (S 47) (1747684667, 1044825482) :=
  S_seg' s_46 (n := 1) (by norm_num) (by decide +kernel)
lemma s_48 : Rep (S 48) (1885966292, 718454561) :=
  S_seg' s_47 (n := 1) (by norm_num) (by decide +kernel)
lemma s_294 : Rep (S 294) (709286613, 1763315226) :=
  S_seg' s_48 (n := 246) (by norm_num) (by decide +kernel)
lemma s_295 : Rep (S 295) (1406231303, 141058261) :=
  S_seg' s_294 (n := 1) (by norm_num) (by decide +kernel)
lemma s_296 : Rep (S 296) (1146907919, 229383653) :=
  S_seg' s_295 (n := 1) (by norm_num) (by decide +kernel)
lemma s_297 : Rep (S 297) (760835800, 897835679) :=
  S_seg' s_296 (n := 1) (by norm_num) (by decide +kernel)
lemma s_298 : Rep (S 298) (234328634, 615922037) :=
  S_seg' s_297 (n := 1) (by norm_num) (by decide +kernel)
lemma s_299 : Rep (S 299) (1473747598, 269301964) :=
  S_seg' s_298 (n := 1) (by norm_num) (by decide +kernel)
lemma s_300 : Rep (S 300) (1449717675, 1697519480) :=
  S_seg' s_299 (n := 1) (by norm_num) (by decide +kernel)
lemma s_336 : Rep (S 336) (1573893524, 133394647) :=
  S_seg' s_300 (n := 36) (by norm_num) (by decide +kernel)
lemma s_337 : Rep (S 337) (611945111, 1452807693) :=
  S_seg' s_336 (n := 1) (by norm_num) (by decide +kernel)
lemma s_338 : Rep (S 338) (670947196, 671967970) :=
  S_seg' s_337 (n := 1) (by norm_num) (by decide +kernel)
lemma s_339 : Rep (S 339) (730491969, 404566385) :=
  S_seg' s_338 (n := 1) (by norm_num) (by decide +kernel)
lemma s_340 : Rep (S 340) (1605992970, 1117025633) :=
  S_seg' s_339 (n := 1) (by norm_num) (by decide +kernel)
lemma s_341 : Rep (S 341) (1041120592, 1259006197) :=
  S_seg' s_340 (n := 1) (by norm_num) (by decide +kernel)
lemma s_342 : Rep (S 342) (1403434921, 1500216143) :=
  S_seg' s_341 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2065 : Rep (S 2065) (1030669430, 1626025834) :=
  S_seg' s_342 (n := 1723) (by norm_num) (by decide +kernel)
lemma s_2066 : Rep (S 2066) (1408166003, 1868563430) :=
  S_seg' s_2065 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2067 : Rep (S 2067) (1922725935, 601480731) :=
  S_seg' s_2066 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2068 : Rep (S 2068) (394634138, 123630361) :=
  S_seg' s_2067 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2069 : Rep (S 2069) (1963043767, 716067062) :=
  S_seg' s_2068 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2070 : Rep (S 2070) (810207887, 1241087833) :=
  S_seg' s_2069 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2071 : Rep (S 2071) (431217003, 1745462986) :=
  S_seg' s_2070 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2093 : Rep (S 2093) (181556270, 1093568993) :=
  S_seg' s_2071 (n := 22) (by norm_num) (by decide +kernel)
lemma s_2094 : Rep (S 2094) (1625663717, 189102948) :=
  S_seg' s_2093 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2095 : Rep (S 2095) (997938617, 705327460) :=
  S_seg' s_2094 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2096 : Rep (S 2096) (372974598, 1303279139) :=
  S_seg' s_2095 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2097 : Rep (S 2097) (409620917, 310795657) :=
  S_seg' s_2096 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2098 : Rep (S 2098) (1535673061, 1508789939) :=
  S_seg' s_2097 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2099 : Rep (S 2099) (1843953888, 1249966418) :=
  S_seg' s_2098 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2359 : Rep (S 2359) (1257457600, 795200356) :=
  S_seg' s_2099 (n := 260) (by norm_num) (by decide +kernel)
lemma s_2360 : Rep (S 2360) (427695113, 189761053) :=
  S_seg' s_2359 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2361 : Rep (S 2361) (1541283916, 1150002215) :=
  S_seg' s_2360 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2362 : Rep (S 2362) (1404077944, 1435613691) :=
  S_seg' s_2361 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2363 : Rep (S 2363) (1317520609, 1239787588) :=
  S_seg' s_2362 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2364 : Rep (S 2364) (1568887039, 459624906) :=
  S_seg' s_2363 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2365 : Rep (S 2365) (1412502273, 1460520783) :=
  S_seg' s_2364 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2387 : Rep (S 2387) (1409822806, 1113824270) :=
  S_seg' s_2365 (n := 22) (by norm_num) (by decide +kernel)
lemma s_2388 : Rep (S 2388) (383241669, 307887425) :=
  S_seg' s_2387 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2389 : Rep (S 2389) (369952657, 1954836672) :=
  S_seg' s_2388 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2390 : Rep (S 2390) (299306038, 1613879114) :=
  S_seg' s_2389 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2391 : Rep (S 2391) (1462335006, 1020485981) :=
  S_seg' s_2390 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2392 : Rep (S 2392) (1034811966, 981265690) :=
  S_seg' s_2391 (n := 1) (by norm_num) (by decide +kernel)
lemma s_2393 : Rep (S 2393) (1673218092, 1081952229) :=
  S_seg' s_2392 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14672 : Rep (S 14672) (1067702993, 1838167815) :=
  S_seg' s_2393 (n := 12279) (by norm_num) (by decide +kernel)
lemma s_14673 : Rep (S 14673) (1884399315, 699574975) :=
  S_seg' s_14672 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14674 : Rep (S 14674) (1437949173, 1260060237) :=
  S_seg' s_14673 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14675 : Rep (S 14675) (1133172716, 1401604182) :=
  S_seg' s_14674 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14676 : Rep (S 14676) (549148825, 1790194346) :=
  S_seg' s_14675 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14677 : Rep (S 14677) (86367660, 1941982001) :=
  S_seg' s_14676 (n := 1) (by norm_num) (by decide +kernel)
lemma s_14678 : Rep (S 14678) (202726475, 1246810333) :=
  S_seg' s_14677 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16730 : Rep (S 16730) (1893008327, 1201467548) :=
  S_seg' s_14678 (n := 2052) (by norm_num) (by decide +kernel)
lemma s_16731 : Rep (S 16731) (304017211, 249876250) :=
  S_seg' s_16730 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16732 : Rep (S 16732) (1381467706, 860680298) :=
  S_seg' s_16731 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16733 : Rep (S 16733) (32852383, 892757165) :=
  S_seg' s_16732 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16734 : Rep (S 16734) (947699733, 694855745) :=
  S_seg' s_16733 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16735 : Rep (S 16735) (312081897, 1729643735) :=
  S_seg' s_16734 (n := 1) (by norm_num) (by decide +kernel)
lemma s_16736 : Rep (S 16736) (635016921, 1231358183) :=
  S_seg' s_16735 (n := 1) (by norm_num) (by decide +kernel)
lemma s_56736 : Rep (S 56736) (1709791068, 281041431) :=
  S_seg' s_16736 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_96736 : Rep (S 96736) (1106373201, 116451714) :=
  S_seg' s_56736 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_102725 : Rep (S 102725) (234556875, 543322198) :=
  S_seg' s_96736 (n := 5989) (by norm_num) (by decide +kernel)
lemma s_102726 : Rep (S 102726) (1906499993, 1291463830) :=
  S_seg' s_102725 (n := 1) (by norm_num) (by decide +kernel)
lemma s_102727 : Rep (S 102727) (57004077, 1444369568) :=
  S_seg' s_102726 (n := 1) (by norm_num) (by decide +kernel)
lemma s_102728 : Rep (S 102728) (517378858, 575513527) :=
  S_seg' s_102727 (n := 1) (by norm_num) (by decide +kernel)
lemma s_102729 : Rep (S 102729) (1822691912, 1836826226) :=
  S_seg' s_102728 (n := 1) (by norm_num) (by decide +kernel)
lemma s_102730 : Rep (S 102730) (66364115, 867112490) :=
  S_seg' s_102729 (n := 1) (by norm_num) (by decide +kernel)
lemma s_102731 : Rep (S 102731) (696400691, 763438040) :=
  S_seg' s_102730 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117117 : Rep (S 117117) (649507936, 1658100156) :=
  S_seg' s_102731 (n := 14386) (by norm_num) (by decide +kernel)
lemma s_117118 : Rep (S 117118) (991418651, 114640378) :=
  S_seg' s_117117 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117119 : Rep (S 117119) (1494624401, 517846012) :=
  S_seg' s_117118 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117120 : Rep (S 117120) (168460085, 1559064144) :=
  S_seg' s_117119 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117121 : Rep (S 117121) (29111032, 936200346) :=
  S_seg' s_117120 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117122 : Rep (S 117122) (1567185318, 957044633) :=
  S_seg' s_117121 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117123 : Rep (S 117123) (1138818800, 1240143675) :=
  S_seg' s_117122 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117145 : Rep (S 117145) (800652405, 1818243321) :=
  S_seg' s_117123 (n := 22) (by norm_num) (by decide +kernel)
lemma s_117146 : Rep (S 117146) (550825246, 317999163) :=
  S_seg' s_117145 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117147 : Rep (S 117147) (1739488006, 1789436584) :=
  S_seg' s_117146 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117148 : Rep (S 117148) (1968210121, 644956544) :=
  S_seg' s_117147 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117149 : Rep (S 117149) (398247086, 381996283) :=
  S_seg' s_117148 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117150 : Rep (S 117150) (3620098, 5705874) :=
  S_seg' s_117149 (n := 1) (by norm_num) (by decide +kernel)
lemma s_117151 : Rep (S 117151) (955883670, 112405840) :=
  S_seg' s_117150 (n := 1) (by norm_num) (by decide +kernel)
lemma s_157151 : Rep (S 157151) (869888489, 866059097) :=
  S_seg' s_117151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_197151 : Rep (S 197151) (1172537111, 1531483876) :=
  S_seg' s_157151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_237151 : Rep (S 237151) (1206182895, 244972442) :=
  S_seg' s_197151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_277151 : Rep (S 277151) (1876282422, 426874853) :=
  S_seg' s_237151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_317151 : Rep (S 317151) (1267165652, 289827795) :=
  S_seg' s_277151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_357151 : Rep (S 357151) (1495856886, 520023256) :=
  S_seg' s_317151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_397151 : Rep (S 397151) (772897629, 557517899) :=
  S_seg' s_357151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_437151 : Rep (S 437151) (1565450622, 784430823) :=
  S_seg' s_397151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_477151 : Rep (S 477151) (489330489, 1536759832) :=
  S_seg' s_437151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_517151 : Rep (S 517151) (1726131604, 1502596733) :=
  S_seg' s_477151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_557151 : Rep (S 557151) (1011571239, 1326210878) :=
  S_seg' s_517151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_597151 : Rep (S 597151) (1460595588, 1231765918) :=
  S_seg' s_557151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_637151 : Rep (S 637151) (1554184694, 378861312) :=
  S_seg' s_597151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_677151 : Rep (S 677151) (1414953449, 496526696) :=
  S_seg' s_637151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_717151 : Rep (S 717151) (986868303, 506281581) :=
  S_seg' s_677151 (n := 40000) (by norm_num) (by decide +kernel)
lemma s_719096 : Rep (S 719096) (1588090245, 849268435) :=
  S_seg' s_717151 (n := 1945) (by norm_num) (by decide +kernel)
lemma s_719097 : Rep (S 719097) (561044751, 1109920673) :=
  S_seg' s_719096 (n := 1) (by norm_num) (by decide +kernel)
lemma s_719098 : Rep (S 719098) (1428940523, 1705607976) :=
  S_seg' s_719097 (n := 1) (by norm_num) (by decide +kernel)
lemma s_719099 : Rep (S 719099) (1927528915, 803132098) :=
  S_seg' s_719098 (n := 1) (by norm_num) (by decide +kernel)
lemma s_719100 : Rep (S 719100) (572333028, 628556589) :=
  S_seg' s_719099 (n := 1) (by norm_num) (by decide +kernel)
lemma s_719101 : Rep (S 719101) (1138382911, 528850862) :=
  S_seg' s_719100 (n := 1) (by norm_num) (by decide +kernel)
lemma s_719102 : Rep (S 719102) (685314784, 437411477) :=
  S_seg' s_719101 (n := 1) (by norm_num) (by decide +kernel)

lemma h_1 : GoodH 1 7 1 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_1 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2 : GoodH 2 21 2 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_2 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_3 : GoodH 3 77 6 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_3 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_4 : GoodH 4 350 24 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_4 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_5 : GoodH 5 1918 120 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_5 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_6 : GoodH 6 12348 720 1 :=
  goodH_step' (v := 0) (by norm_num) h_0 s_6 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_42 : GoodH 42 188097084 628018495 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_42 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_43 : GoodH 43 1291872750 1299547626 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_43 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_44 : GoodH 44 1880630094 1814946740 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_44 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_45 : GoodH 45 1533317849 602206837 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_45 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_46 : GoodH 46 1174418917 18940100 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_46 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_47 : GoodH 47 760605195 890184700 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_47 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_48 : GoodH 48 1035029940 1205003997 2 :=
  goodH_step' (v := 6) (by norm_num) h_6 s_48 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_294 : GoodH 294 1236904305 679062138 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_294 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_295 : GoodH 295 652406923 613329667 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_295 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_296 : GoodH 296 109869417 1608847819 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_296 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_297 : GoodH 297 1154629581 1292057180 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_297 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_298 : GoodH 298 279184164 1431651498 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_298 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_299 : GoodH 299 1107773380 961221414 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_299 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_300 : GoodH 300 1603826840 1654046465 3 :=
  goodH_step' (v := 42) (by norm_num) h_42 s_300 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_336 : GoodH 336 844628239 1919565642 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_336 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_337 : GoodH 337 1843202081 307776393 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_337 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_338 : GoodH 338 913364753 1207430198 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_338 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_339 : GoodH 339 77621243 12201321 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_339 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_340 : GoodH 340 916374578 193795654 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_340 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_341 : GoodH 341 1286232507 832535495 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_341 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_342 : GoodH 342 1749604241 1969415041 3 :=
  goodH_step' (v := 48) (by norm_num) h_48 s_342 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2065 : GoodH 2065 198060891 736356776 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2065 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2066 : GoodH 2066 149675939 748833849 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2066 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2067 : GoodH 2067 1477256067 1570052857 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2067 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2068 : GoodH 2068 907866120 98796270 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2068 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2069 : GoodH 2069 1822558283 744828101 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2069 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2070 : GoodH 2070 785114995 1456636273 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2070 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2071 : GoodH 2071 103255005 1270438308 4 :=
  goodH_step' (v := 295) (by norm_num) h_295 s_2071 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2093 : GoodH 2093 564220594 1586662330 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2093 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2094 : GoodH 2094 281478834 561990780 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2094 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2095 : GoodH 2095 1257811870 861272015 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2095 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2096 : GoodH 2096 227465938 1904153824 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2096 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2097 : GoodH 2097 754228531 787874811 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2097 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2098 : GoodH 2098 1873118541 1893523073 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2098 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2099 : GoodH 2099 1224968591 78176797 4 :=
  goodH_step' (v := 299) (by norm_num) h_299 s_2099 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2359 : GoodH 2359 1667864254 864100145 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2359 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2360 : GoodH 2360 1768115608 652470167 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2360 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2361 : GoodH 2361 922286526 144531490 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2361 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2362 : GoodH 2362 414631091 1283179584 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2362 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2363 : GoodH 2363 1235645838 911459973 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2363 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2364 : GoodH 2364 69852293 1382553045 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2364 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2365 : GoodH 2365 660812824 1216845246 4 :=
  goodH_step' (v := 337) (by norm_num) h_337 s_2365 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2387 : GoodH 2387 111941823 1721808906 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2387 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2388 : GoodH 2388 1828253455 817368831 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2388 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2389 : GoodH 2389 777162883 1072641918 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2389 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2390 : GoodH 2390 1643304425 998725092 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2390 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2391 : GoodH 2391 1611575210 1318316171 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2391 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2392 : GoodH 2392 655091241 1553452690 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2392 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_2393 : GoodH 2393 214903906 38010330 4 :=
  goodH_step' (v := 341) (by norm_num) h_341 s_2393 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14672 : GoodH 14672 427233940 1710322816 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14672 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14673 : GoodH 14673 1674531831 1312983755 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14673 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14674 : GoodH 14674 192171238 1629163821 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14674 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14675 : GoodH 14675 1757911358 121423562 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14675 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14676 : GoodH 14676 1089681845 440800469 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14676 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14677 : GoodH 14677 131918143 1792707160 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14677 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_14678 : GoodH 14678 15949843 1068725379 5 :=
  goodH_step' (v := 2096) (by norm_num) h_2096 s_14678 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16730 : GoodH 16730 314223672 693275402 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16730 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16731 : GoodH 16731 1034958253 192076424 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16731 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16732 : GoodH 16732 725087594 666768993 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16732 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16733 : GoodH 16733 889628124 968075863 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16733 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16734 : GoodH 16734 750567006 1520812786 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16734 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16735 : GoodH 16735 157061415 629464557 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16735 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_16736 : GoodH 16736 1425334442 1499265991 5 :=
  goodH_step' (v := 2390) (by norm_num) h_2390 s_16736 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102725 : GoodH 102725 989428090 1852661348 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102725 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102726 : GoodH 102726 514126130 767947641 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102726 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102727 : GoodH 102727 496125833 1529578279 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102727 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102728 : GoodH 102728 1220490726 270485874 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102728 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102729 : GoodH 102729 753659494 1347957510 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102729 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102730 : GoodH 102730 1504848359 1505863267 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102730 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_102731 : GoodH 102731 26000429 704216829 6 :=
  goodH_step' (v := 14675) (by norm_num) h_14675 s_102731 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117117 : GoodH 117117 1164725100 496413154 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117117 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117118 : GoodH 117118 622716157 1554872486 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117118 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117119 : GoodH 117119 938133126 1226964506 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117119 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117120 : GoodH 117120 399536004 1839221938 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117120 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117121 : GoodH 117121 420595175 1537218078 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117121 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117122 : GoodH 117122 1718028347 523801137 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117122 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117123 : GoodH 117123 1247432347 621040533 6 :=
  goodH_step' (v := 16731) (by norm_num) h_16731 s_117123 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117145 : GoodH 117145 1127665665 866413547 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117145 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117146 : GoodH 117146 1770735099 699658672 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117146 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117147 : GoodH 117147 896132433 743624691 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117147 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117148 : GoodH 117148 1747675895 1038311660 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117148 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117149 : GoodH 117149 1177431192 1918061695 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117149 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117150 : GoodH 117150 1285668272 1471148216 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117150 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_117151 : GoodH 117151 143061184 708405993 6 :=
  goodH_step' (v := 16735) (by norm_num) h_16735 s_117151 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719096 : GoodH 719096 1756617219 1124160535 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719096 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719097 : GoodH 719097 823543000 1839856663 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719097 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719098 : GoodH 719098 62589268 13601702 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719098 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719099 : GoodH 719099 1976503200 1112235620 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719099 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719100 : GoodH 719100 1961679426 1717392673 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719100 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719101 : GoodH 719101 1451906309 1801998206 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719101 (by decide +kernel) (by decide +kernel) (by norm_num)
lemma h_719102 : GoodH 719102 405183156 1183500135 7 :=
  goodH_step' (v := 102728) (by norm_num) h_102728 s_719102 (by decide +kernel) (by decide +kernel) (by norm_num)

lemma f4_1 : ¬ (7 : ℤ) ^ 4 ∣ (H 1).num :=
  not_dvd_of_goodH h_1 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2 : ¬ (7 : ℤ) ^ 4 ∣ (H 2).num :=
  not_dvd_of_goodH h_2 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_3 : ¬ (7 : ℤ) ^ 4 ∣ (H 3).num :=
  not_dvd_of_goodH h_3 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_4 : ¬ (7 : ℤ) ^ 4 ∣ (H 4).num :=
  not_dvd_of_goodH h_4 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_5 : ¬ (7 : ℤ) ^ 4 ∣ (H 5).num :=
  not_dvd_of_goodH h_5 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_6 : ¬ (7 : ℤ) ^ 4 ∣ (H 6).num :=
  not_dvd_of_goodH h_6 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_42 : ¬ (7 : ℤ) ^ 4 ∣ (H 42).num :=
  not_dvd_of_goodH h_42 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_43 : ¬ (7 : ℤ) ^ 4 ∣ (H 43).num :=
  not_dvd_of_goodH h_43 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_44 : ¬ (7 : ℤ) ^ 4 ∣ (H 44).num :=
  not_dvd_of_goodH h_44 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_45 : ¬ (7 : ℤ) ^ 4 ∣ (H 45).num :=
  not_dvd_of_goodH h_45 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_46 : ¬ (7 : ℤ) ^ 4 ∣ (H 46).num :=
  not_dvd_of_goodH h_46 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_47 : ¬ (7 : ℤ) ^ 4 ∣ (H 47).num :=
  not_dvd_of_goodH h_47 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_48 : ¬ (7 : ℤ) ^ 4 ∣ (H 48).num :=
  not_dvd_of_goodH h_48 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_294 : ¬ (7 : ℤ) ^ 4 ∣ (H 294).num :=
  not_dvd_of_goodH h_294 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_295 : ¬ (7 : ℤ) ^ 4 ∣ (H 295).num :=
  not_dvd_of_goodH h_295 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_296 : ¬ (7 : ℤ) ^ 4 ∣ (H 296).num :=
  not_dvd_of_goodH h_296 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_297 : ¬ (7 : ℤ) ^ 4 ∣ (H 297).num :=
  not_dvd_of_goodH h_297 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_298 : ¬ (7 : ℤ) ^ 4 ∣ (H 298).num :=
  not_dvd_of_goodH h_298 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_299 : ¬ (7 : ℤ) ^ 4 ∣ (H 299).num :=
  not_dvd_of_goodH h_299 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_300 : ¬ (7 : ℤ) ^ 4 ∣ (H 300).num :=
  not_dvd_of_goodH h_300 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_336 : ¬ (7 : ℤ) ^ 4 ∣ (H 336).num :=
  not_dvd_of_goodH h_336 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_337 : ¬ (7 : ℤ) ^ 4 ∣ (H 337).num :=
  not_dvd_of_goodH h_337 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_338 : ¬ (7 : ℤ) ^ 4 ∣ (H 338).num :=
  not_dvd_of_goodH h_338 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_339 : ¬ (7 : ℤ) ^ 4 ∣ (H 339).num :=
  not_dvd_of_goodH h_339 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_340 : ¬ (7 : ℤ) ^ 4 ∣ (H 340).num :=
  not_dvd_of_goodH h_340 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_341 : ¬ (7 : ℤ) ^ 4 ∣ (H 341).num :=
  not_dvd_of_goodH h_341 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_342 : ¬ (7 : ℤ) ^ 4 ∣ (H 342).num :=
  not_dvd_of_goodH h_342 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2065 : ¬ (7 : ℤ) ^ 4 ∣ (H 2065).num :=
  not_dvd_of_goodH h_2065 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2066 : ¬ (7 : ℤ) ^ 4 ∣ (H 2066).num :=
  not_dvd_of_goodH h_2066 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2067 : ¬ (7 : ℤ) ^ 4 ∣ (H 2067).num :=
  not_dvd_of_goodH h_2067 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2068 : ¬ (7 : ℤ) ^ 4 ∣ (H 2068).num :=
  not_dvd_of_goodH h_2068 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2069 : ¬ (7 : ℤ) ^ 4 ∣ (H 2069).num :=
  not_dvd_of_goodH h_2069 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2070 : ¬ (7 : ℤ) ^ 4 ∣ (H 2070).num :=
  not_dvd_of_goodH h_2070 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2071 : ¬ (7 : ℤ) ^ 4 ∣ (H 2071).num :=
  not_dvd_of_goodH h_2071 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2093 : ¬ (7 : ℤ) ^ 4 ∣ (H 2093).num :=
  not_dvd_of_goodH h_2093 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2094 : ¬ (7 : ℤ) ^ 4 ∣ (H 2094).num :=
  not_dvd_of_goodH h_2094 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2095 : ¬ (7 : ℤ) ^ 4 ∣ (H 2095).num :=
  not_dvd_of_goodH h_2095 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2096 : ¬ (7 : ℤ) ^ 4 ∣ (H 2096).num :=
  not_dvd_of_goodH h_2096 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2097 : ¬ (7 : ℤ) ^ 4 ∣ (H 2097).num :=
  not_dvd_of_goodH h_2097 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2098 : ¬ (7 : ℤ) ^ 4 ∣ (H 2098).num :=
  not_dvd_of_goodH h_2098 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2099 : ¬ (7 : ℤ) ^ 4 ∣ (H 2099).num :=
  not_dvd_of_goodH h_2099 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2359 : ¬ (7 : ℤ) ^ 4 ∣ (H 2359).num :=
  not_dvd_of_goodH h_2359 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2360 : ¬ (7 : ℤ) ^ 4 ∣ (H 2360).num :=
  not_dvd_of_goodH h_2360 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2361 : ¬ (7 : ℤ) ^ 4 ∣ (H 2361).num :=
  not_dvd_of_goodH h_2361 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2362 : ¬ (7 : ℤ) ^ 4 ∣ (H 2362).num :=
  not_dvd_of_goodH h_2362 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2363 : ¬ (7 : ℤ) ^ 4 ∣ (H 2363).num :=
  not_dvd_of_goodH h_2363 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2364 : ¬ (7 : ℤ) ^ 4 ∣ (H 2364).num :=
  not_dvd_of_goodH h_2364 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2365 : ¬ (7 : ℤ) ^ 4 ∣ (H 2365).num :=
  not_dvd_of_goodH h_2365 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2387 : ¬ (7 : ℤ) ^ 4 ∣ (H 2387).num :=
  not_dvd_of_goodH h_2387 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2388 : ¬ (7 : ℤ) ^ 4 ∣ (H 2388).num :=
  not_dvd_of_goodH h_2388 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2389 : ¬ (7 : ℤ) ^ 4 ∣ (H 2389).num :=
  not_dvd_of_goodH h_2389 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2390 : ¬ (7 : ℤ) ^ 4 ∣ (H 2390).num :=
  not_dvd_of_goodH h_2390 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2391 : ¬ (7 : ℤ) ^ 4 ∣ (H 2391).num :=
  not_dvd_of_goodH h_2391 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2392 : ¬ (7 : ℤ) ^ 4 ∣ (H 2392).num :=
  not_dvd_of_goodH h_2392 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_2393 : ¬ (7 : ℤ) ^ 4 ∣ (H 2393).num :=
  not_dvd_of_goodH h_2393 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14672 : ¬ (7 : ℤ) ^ 4 ∣ (H 14672).num :=
  not_dvd_of_goodH h_14672 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14673 : ¬ (7 : ℤ) ^ 4 ∣ (H 14673).num :=
  not_dvd_of_goodH h_14673 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14674 : ¬ (7 : ℤ) ^ 4 ∣ (H 14674).num :=
  not_dvd_of_goodH h_14674 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14675 : ¬ (7 : ℤ) ^ 4 ∣ (H 14675).num :=
  not_dvd_of_goodH h_14675 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14676 : ¬ (7 : ℤ) ^ 4 ∣ (H 14676).num :=
  not_dvd_of_goodH h_14676 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14677 : ¬ (7 : ℤ) ^ 4 ∣ (H 14677).num :=
  not_dvd_of_goodH h_14677 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_14678 : ¬ (7 : ℤ) ^ 4 ∣ (H 14678).num :=
  not_dvd_of_goodH h_14678 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16730 : ¬ (7 : ℤ) ^ 4 ∣ (H 16730).num :=
  not_dvd_of_goodH h_16730 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16731 : ¬ (7 : ℤ) ^ 4 ∣ (H 16731).num :=
  not_dvd_of_goodH h_16731 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16732 : ¬ (7 : ℤ) ^ 4 ∣ (H 16732).num :=
  not_dvd_of_goodH h_16732 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16733 : ¬ (7 : ℤ) ^ 4 ∣ (H 16733).num :=
  not_dvd_of_goodH h_16733 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16734 : ¬ (7 : ℤ) ^ 4 ∣ (H 16734).num :=
  not_dvd_of_goodH h_16734 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16735 : ¬ (7 : ℤ) ^ 4 ∣ (H 16735).num :=
  not_dvd_of_goodH h_16735 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_16736 : ¬ (7 : ℤ) ^ 4 ∣ (H 16736).num :=
  not_dvd_of_goodH h_16736 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102725 : ¬ (7 : ℤ) ^ 4 ∣ (H 102725).num :=
  not_dvd_of_goodH h_102725 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102726 : ¬ (7 : ℤ) ^ 4 ∣ (H 102726).num :=
  not_dvd_of_goodH h_102726 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102727 : ¬ (7 : ℤ) ^ 4 ∣ (H 102727).num :=
  not_dvd_of_goodH h_102727 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102728 : ¬ (7 : ℤ) ^ 4 ∣ (H 102728).num :=
  not_dvd_of_goodH h_102728 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102729 : ¬ (7 : ℤ) ^ 4 ∣ (H 102729).num :=
  not_dvd_of_goodH h_102729 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102730 : ¬ (7 : ℤ) ^ 4 ∣ (H 102730).num :=
  not_dvd_of_goodH h_102730 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_102731 : ¬ (7 : ℤ) ^ 4 ∣ (H 102731).num :=
  not_dvd_of_goodH h_102731 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117117 : ¬ (7 : ℤ) ^ 4 ∣ (H 117117).num :=
  not_dvd_of_goodH h_117117 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117118 : ¬ (7 : ℤ) ^ 4 ∣ (H 117118).num :=
  not_dvd_of_goodH h_117118 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117119 : ¬ (7 : ℤ) ^ 4 ∣ (H 117119).num :=
  not_dvd_of_goodH h_117119 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117120 : ¬ (7 : ℤ) ^ 4 ∣ (H 117120).num :=
  not_dvd_of_goodH h_117120 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117121 : ¬ (7 : ℤ) ^ 4 ∣ (H 117121).num :=
  not_dvd_of_goodH h_117121 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117122 : ¬ (7 : ℤ) ^ 4 ∣ (H 117122).num :=
  not_dvd_of_goodH h_117122 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117123 : ¬ (7 : ℤ) ^ 4 ∣ (H 117123).num :=
  not_dvd_of_goodH h_117123 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117145 : ¬ (7 : ℤ) ^ 4 ∣ (H 117145).num :=
  not_dvd_of_goodH h_117145 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117146 : ¬ (7 : ℤ) ^ 4 ∣ (H 117146).num :=
  not_dvd_of_goodH h_117146 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117147 : ¬ (7 : ℤ) ^ 4 ∣ (H 117147).num :=
  not_dvd_of_goodH h_117147 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117148 : ¬ (7 : ℤ) ^ 4 ∣ (H 117148).num :=
  not_dvd_of_goodH h_117148 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117149 : ¬ (7 : ℤ) ^ 4 ∣ (H 117149).num :=
  not_dvd_of_goodH h_117149 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117150 : ¬ (7 : ℤ) ^ 4 ∣ (H 117150).num :=
  not_dvd_of_goodH h_117150 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_117151 : ¬ (7 : ℤ) ^ 4 ∣ (H 117151).num :=
  not_dvd_of_goodH h_117151 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719096 : ¬ (7 : ℤ) ^ 4 ∣ (H 719096).num :=
  not_dvd_of_goodH h_719096 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719097 : ¬ (7 : ℤ) ^ 4 ∣ (H 719097).num :=
  not_dvd_of_goodH h_719097 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719098 : ¬ (7 : ℤ) ^ 4 ∣ (H 719098).num :=
  not_dvd_of_goodH h_719098 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719099 : ¬ (7 : ℤ) ^ 4 ∣ (H 719099).num :=
  not_dvd_of_goodH h_719099 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719100 : ¬ (7 : ℤ) ^ 4 ∣ (H 719100).num :=
  not_dvd_of_goodH h_719100 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719101 : ¬ (7 : ℤ) ^ 4 ∣ (H 719101).num :=
  not_dvd_of_goodH h_719101 (by norm_num) (by norm_num) (by decide +kernel)
lemma f4_719102 : ¬ (7 : ℤ) ^ 4 ∣ (H 719102).num :=
  not_dvd_of_goodH h_719102 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_1 : ¬ (7 : ℤ) ^ 1 ∣ (H 1).num :=
  not_dvd_of_goodH h_1 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2 : ¬ (7 : ℤ) ^ 1 ∣ (H 2).num :=
  not_dvd_of_goodH h_2 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_3 : ¬ (7 : ℤ) ^ 1 ∣ (H 3).num :=
  not_dvd_of_goodH h_3 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_4 : ¬ (7 : ℤ) ^ 1 ∣ (H 4).num :=
  not_dvd_of_goodH h_4 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_5 : ¬ (7 : ℤ) ^ 1 ∣ (H 5).num :=
  not_dvd_of_goodH h_5 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_43 : ¬ (7 : ℤ) ^ 1 ∣ (H 43).num :=
  not_dvd_of_goodH h_43 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_44 : ¬ (7 : ℤ) ^ 1 ∣ (H 44).num :=
  not_dvd_of_goodH h_44 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_45 : ¬ (7 : ℤ) ^ 1 ∣ (H 45).num :=
  not_dvd_of_goodH h_45 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_46 : ¬ (7 : ℤ) ^ 1 ∣ (H 46).num :=
  not_dvd_of_goodH h_46 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_47 : ¬ (7 : ℤ) ^ 1 ∣ (H 47).num :=
  not_dvd_of_goodH h_47 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_294 : ¬ (7 : ℤ) ^ 1 ∣ (H 294).num :=
  not_dvd_of_goodH h_294 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_296 : ¬ (7 : ℤ) ^ 1 ∣ (H 296).num :=
  not_dvd_of_goodH h_296 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_297 : ¬ (7 : ℤ) ^ 1 ∣ (H 297).num :=
  not_dvd_of_goodH h_297 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_298 : ¬ (7 : ℤ) ^ 1 ∣ (H 298).num :=
  not_dvd_of_goodH h_298 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_300 : ¬ (7 : ℤ) ^ 1 ∣ (H 300).num :=
  not_dvd_of_goodH h_300 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_336 : ¬ (7 : ℤ) ^ 1 ∣ (H 336).num :=
  not_dvd_of_goodH h_336 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_338 : ¬ (7 : ℤ) ^ 1 ∣ (H 338).num :=
  not_dvd_of_goodH h_338 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_339 : ¬ (7 : ℤ) ^ 1 ∣ (H 339).num :=
  not_dvd_of_goodH h_339 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_340 : ¬ (7 : ℤ) ^ 1 ∣ (H 340).num :=
  not_dvd_of_goodH h_340 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_342 : ¬ (7 : ℤ) ^ 1 ∣ (H 342).num :=
  not_dvd_of_goodH h_342 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2065 : ¬ (7 : ℤ) ^ 1 ∣ (H 2065).num :=
  not_dvd_of_goodH h_2065 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2066 : ¬ (7 : ℤ) ^ 1 ∣ (H 2066).num :=
  not_dvd_of_goodH h_2066 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2067 : ¬ (7 : ℤ) ^ 1 ∣ (H 2067).num :=
  not_dvd_of_goodH h_2067 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2068 : ¬ (7 : ℤ) ^ 1 ∣ (H 2068).num :=
  not_dvd_of_goodH h_2068 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2069 : ¬ (7 : ℤ) ^ 1 ∣ (H 2069).num :=
  not_dvd_of_goodH h_2069 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2070 : ¬ (7 : ℤ) ^ 1 ∣ (H 2070).num :=
  not_dvd_of_goodH h_2070 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2071 : ¬ (7 : ℤ) ^ 1 ∣ (H 2071).num :=
  not_dvd_of_goodH h_2071 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2093 : ¬ (7 : ℤ) ^ 1 ∣ (H 2093).num :=
  not_dvd_of_goodH h_2093 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2094 : ¬ (7 : ℤ) ^ 1 ∣ (H 2094).num :=
  not_dvd_of_goodH h_2094 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2095 : ¬ (7 : ℤ) ^ 1 ∣ (H 2095).num :=
  not_dvd_of_goodH h_2095 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2097 : ¬ (7 : ℤ) ^ 1 ∣ (H 2097).num :=
  not_dvd_of_goodH h_2097 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2098 : ¬ (7 : ℤ) ^ 1 ∣ (H 2098).num :=
  not_dvd_of_goodH h_2098 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2099 : ¬ (7 : ℤ) ^ 1 ∣ (H 2099).num :=
  not_dvd_of_goodH h_2099 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2359 : ¬ (7 : ℤ) ^ 1 ∣ (H 2359).num :=
  not_dvd_of_goodH h_2359 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2360 : ¬ (7 : ℤ) ^ 1 ∣ (H 2360).num :=
  not_dvd_of_goodH h_2360 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2361 : ¬ (7 : ℤ) ^ 1 ∣ (H 2361).num :=
  not_dvd_of_goodH h_2361 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2362 : ¬ (7 : ℤ) ^ 1 ∣ (H 2362).num :=
  not_dvd_of_goodH h_2362 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2363 : ¬ (7 : ℤ) ^ 1 ∣ (H 2363).num :=
  not_dvd_of_goodH h_2363 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2364 : ¬ (7 : ℤ) ^ 1 ∣ (H 2364).num :=
  not_dvd_of_goodH h_2364 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2365 : ¬ (7 : ℤ) ^ 1 ∣ (H 2365).num :=
  not_dvd_of_goodH h_2365 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2387 : ¬ (7 : ℤ) ^ 1 ∣ (H 2387).num :=
  not_dvd_of_goodH h_2387 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2388 : ¬ (7 : ℤ) ^ 1 ∣ (H 2388).num :=
  not_dvd_of_goodH h_2388 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2389 : ¬ (7 : ℤ) ^ 1 ∣ (H 2389).num :=
  not_dvd_of_goodH h_2389 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2391 : ¬ (7 : ℤ) ^ 1 ∣ (H 2391).num :=
  not_dvd_of_goodH h_2391 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2392 : ¬ (7 : ℤ) ^ 1 ∣ (H 2392).num :=
  not_dvd_of_goodH h_2392 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_2393 : ¬ (7 : ℤ) ^ 1 ∣ (H 2393).num :=
  not_dvd_of_goodH h_2393 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14672 : ¬ (7 : ℤ) ^ 1 ∣ (H 14672).num :=
  not_dvd_of_goodH h_14672 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14673 : ¬ (7 : ℤ) ^ 1 ∣ (H 14673).num :=
  not_dvd_of_goodH h_14673 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14674 : ¬ (7 : ℤ) ^ 1 ∣ (H 14674).num :=
  not_dvd_of_goodH h_14674 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14676 : ¬ (7 : ℤ) ^ 1 ∣ (H 14676).num :=
  not_dvd_of_goodH h_14676 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14677 : ¬ (7 : ℤ) ^ 1 ∣ (H 14677).num :=
  not_dvd_of_goodH h_14677 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_14678 : ¬ (7 : ℤ) ^ 1 ∣ (H 14678).num :=
  not_dvd_of_goodH h_14678 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_16730 : ¬ (7 : ℤ) ^ 1 ∣ (H 16730).num :=
  not_dvd_of_goodH h_16730 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_16732 : ¬ (7 : ℤ) ^ 1 ∣ (H 16732).num :=
  not_dvd_of_goodH h_16732 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_16733 : ¬ (7 : ℤ) ^ 1 ∣ (H 16733).num :=
  not_dvd_of_goodH h_16733 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_16734 : ¬ (7 : ℤ) ^ 1 ∣ (H 16734).num :=
  not_dvd_of_goodH h_16734 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_16736 : ¬ (7 : ℤ) ^ 1 ∣ (H 16736).num :=
  not_dvd_of_goodH h_16736 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102725 : ¬ (7 : ℤ) ^ 1 ∣ (H 102725).num :=
  not_dvd_of_goodH h_102725 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102726 : ¬ (7 : ℤ) ^ 1 ∣ (H 102726).num :=
  not_dvd_of_goodH h_102726 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102727 : ¬ (7 : ℤ) ^ 1 ∣ (H 102727).num :=
  not_dvd_of_goodH h_102727 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102729 : ¬ (7 : ℤ) ^ 1 ∣ (H 102729).num :=
  not_dvd_of_goodH h_102729 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102730 : ¬ (7 : ℤ) ^ 1 ∣ (H 102730).num :=
  not_dvd_of_goodH h_102730 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_102731 : ¬ (7 : ℤ) ^ 1 ∣ (H 102731).num :=
  not_dvd_of_goodH h_102731 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117117 : ¬ (7 : ℤ) ^ 1 ∣ (H 117117).num :=
  not_dvd_of_goodH h_117117 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117118 : ¬ (7 : ℤ) ^ 1 ∣ (H 117118).num :=
  not_dvd_of_goodH h_117118 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117119 : ¬ (7 : ℤ) ^ 1 ∣ (H 117119).num :=
  not_dvd_of_goodH h_117119 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117120 : ¬ (7 : ℤ) ^ 1 ∣ (H 117120).num :=
  not_dvd_of_goodH h_117120 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117121 : ¬ (7 : ℤ) ^ 1 ∣ (H 117121).num :=
  not_dvd_of_goodH h_117121 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117122 : ¬ (7 : ℤ) ^ 1 ∣ (H 117122).num :=
  not_dvd_of_goodH h_117122 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117123 : ¬ (7 : ℤ) ^ 1 ∣ (H 117123).num :=
  not_dvd_of_goodH h_117123 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117145 : ¬ (7 : ℤ) ^ 1 ∣ (H 117145).num :=
  not_dvd_of_goodH h_117145 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117146 : ¬ (7 : ℤ) ^ 1 ∣ (H 117146).num :=
  not_dvd_of_goodH h_117146 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117147 : ¬ (7 : ℤ) ^ 1 ∣ (H 117147).num :=
  not_dvd_of_goodH h_117147 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117148 : ¬ (7 : ℤ) ^ 1 ∣ (H 117148).num :=
  not_dvd_of_goodH h_117148 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117149 : ¬ (7 : ℤ) ^ 1 ∣ (H 117149).num :=
  not_dvd_of_goodH h_117149 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117150 : ¬ (7 : ℤ) ^ 1 ∣ (H 117150).num :=
  not_dvd_of_goodH h_117150 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_117151 : ¬ (7 : ℤ) ^ 1 ∣ (H 117151).num :=
  not_dvd_of_goodH h_117151 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719096 : ¬ (7 : ℤ) ^ 1 ∣ (H 719096).num :=
  not_dvd_of_goodH h_719096 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719097 : ¬ (7 : ℤ) ^ 1 ∣ (H 719097).num :=
  not_dvd_of_goodH h_719097 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719098 : ¬ (7 : ℤ) ^ 1 ∣ (H 719098).num :=
  not_dvd_of_goodH h_719098 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719099 : ¬ (7 : ℤ) ^ 1 ∣ (H 719099).num :=
  not_dvd_of_goodH h_719099 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719100 : ¬ (7 : ℤ) ^ 1 ∣ (H 719100).num :=
  not_dvd_of_goodH h_719100 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719101 : ¬ (7 : ℤ) ^ 1 ∣ (H 719101).num :=
  not_dvd_of_goodH h_719101 (by norm_num) (by norm_num) (by decide +kernel)
lemma f1_719102 : ¬ (7 : ℤ) ^ 1 ∣ (H 719102).num :=
  not_dvd_of_goodH h_719102 (by norm_num) (by norm_num) (by decide +kernel)

def Jl : List ℕ := [6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728]
def candL : List ℕ := [1, 2, 3, 4, 5, 6, 42, 43, 44, 45, 46, 47, 48, 294, 295, 296, 297, 298, 299, 300, 336, 337, 338, 339, 340, 341, 342, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 14672, 14673, 14674, 14675, 14676, 14677, 14678, 16730, 16731, 16732, 16733, 16734, 16735, 16736, 102725, 102726, 102727, 102728, 102729, 102730, 102731, 117117, 117118, 117119, 117120, 117121, 117122, 117123, 117145, 117146, 117147, 117148, 117149, 117150, 117151, 719096, 719097, 719098, 719099, 719100, 719101, 719102]
def nonJL : List ℕ := [1, 2, 3, 4, 5, 43, 44, 45, 46, 47, 294, 296, 297, 298, 300, 336, 338, 339, 340, 342, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2093, 2094, 2095, 2097, 2098, 2099, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2387, 2388, 2389, 2391, 2392, 2393, 14672, 14673, 14674, 14676, 14677, 14678, 16730, 16732, 16733, 16734, 16736, 102725, 102726, 102727, 102729, 102730, 102731, 117117, 117118, 117119, 117120, 117121, 117122, 117123, 117145, 117146, 117147, 117148, 117149, 117150, 117151, 719096, 719097, 719098, 719099, 719100, 719101, 719102]

lemma fact4 : ∀ c ∈ candL, ¬ (7 : ℤ) ^ 4 ∣ (H c).num := by
  simp only [candL, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  exact ⟨f4_1, f4_2, f4_3, f4_4, f4_5, f4_6, f4_42, f4_43, f4_44, f4_45, f4_46, f4_47, f4_48, f4_294, f4_295, f4_296, f4_297, f4_298, f4_299, f4_300, f4_336, f4_337, f4_338, f4_339, f4_340, f4_341, f4_342, f4_2065, f4_2066, f4_2067, f4_2068, f4_2069, f4_2070, f4_2071, f4_2093, f4_2094, f4_2095, f4_2096, f4_2097, f4_2098, f4_2099, f4_2359, f4_2360, f4_2361, f4_2362, f4_2363, f4_2364, f4_2365, f4_2387, f4_2388, f4_2389, f4_2390, f4_2391, f4_2392, f4_2393, f4_14672, f4_14673, f4_14674, f4_14675, f4_14676, f4_14677, f4_14678, f4_16730, f4_16731, f4_16732, f4_16733, f4_16734, f4_16735, f4_16736, f4_102725, f4_102726, f4_102727, f4_102728, f4_102729, f4_102730, f4_102731, f4_117117, f4_117118, f4_117119, f4_117120, f4_117121, f4_117122, f4_117123, f4_117145, f4_117146, f4_117147, f4_117148, f4_117149, f4_117150, f4_117151, f4_719096, f4_719097, f4_719098, f4_719099, f4_719100, f4_719101, f4_719102, trivial⟩

lemma fact1 : ∀ c ∈ nonJL, ¬ (7 : ℤ) ^ 1 ∣ (H c).num := by
  simp only [nonJL, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  exact ⟨f1_1, f1_2, f1_3, f1_4, f1_5, f1_43, f1_44, f1_45, f1_46, f1_47, f1_294, f1_296, f1_297, f1_298, f1_300, f1_336, f1_338, f1_339, f1_340, f1_342, f1_2065, f1_2066, f1_2067, f1_2068, f1_2069, f1_2070, f1_2071, f1_2093, f1_2094, f1_2095, f1_2097, f1_2098, f1_2099, f1_2359, f1_2360, f1_2361, f1_2362, f1_2363, f1_2364, f1_2365, f1_2387, f1_2388, f1_2389, f1_2391, f1_2392, f1_2393, f1_14672, f1_14673, f1_14674, f1_14676, f1_14677, f1_14678, f1_16730, f1_16732, f1_16733, f1_16734, f1_16736, f1_102725, f1_102726, f1_102727, f1_102729, f1_102730, f1_102731, f1_117117, f1_117118, f1_117119, f1_117120, f1_117121, f1_117122, f1_117123, f1_117145, f1_117146, f1_117147, f1_117148, f1_117149, f1_117150, f1_117151, f1_719096, f1_719097, f1_719098, f1_719099, f1_719100, f1_719101, f1_719102, trivial⟩

lemma mem_cand_of (m : ℕ) (h : m / 7 ∈ Jl) : m ∈ candL := by
  simp only [Jl, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [candL, List.mem_cons, List.not_mem_nil, or_false]
  omega

lemma mem_nonJ_all : ∀ m ∈ candL, m ∉ Jl → m ∈ nonJL := by decide +kernel

lemma mem_nonJ (m : ℕ) (h1 : m ∈ candL) (h2 : m ∉ Jl) : m ∈ nonJL := mem_nonJ_all m h1 h2

lemma closure : ∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ m / 7 ^ j → (7 : ℤ) ∣ (H (m / 7 ^ j)).num) → m ∈ Jl := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hall
    have hdiv : (7 : ℤ) ^ 1 ∣ (H m).num := by simpa using hall 0 (by simpa using hm)
    have hcand : m ∈ candL := by
      by_cases h7 : m < 7
      · simp only [candL, List.mem_cons, List.not_mem_nil, or_false]; omega
      · apply mem_cand_of
        refine ih (m / 7) (by omega) (by omega) (fun j hj => ?_)
        have hj' : 1 ≤ m / 7 ^ (j + 1) := by rwa [pow_succ', ← Nat.div_div_eq_div_mul]
        have := hall (j + 1) hj'
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    by_contra hJ
    exact fact1 m (mem_nonJ m hcand hJ) hdiv

end A268

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1.H1 := by
  intro k hk hpref
  have hc : k ∈ A268.candL := by
    by_cases h7 : k < 7
    · simp only [A268.candL, List.mem_cons, List.not_mem_nil, or_false]; omega
    · apply A268.mem_cand_of
      refine A268.closure (k / 7) (by omega) (fun j hj => ?_)
      have hj' : 1 ≤ k / 7 ^ (j + 1) := by rwa [pow_succ', ← Nat.div_div_eq_div_mul]
      have := hpref (j + 1) (by omega) hj'
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
  exact A268.fact4 k hc
