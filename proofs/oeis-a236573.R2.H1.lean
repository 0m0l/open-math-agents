import OMAReductions.R_oeis_a236573_R2

/-!
Proof of `oeis-a236573.R2.H1`: for every `712 < n ≤ 2453`, there exist `k, m > 0` with `n = k + m`,
`p = 2k + φ(m) - 1`, such that `p`, `prime(p + 2) + 2`, and `2n - p` are all prime.
Certified via trial-division primality up to `181^2`, segmented prime counting for the 50 used `p`,
2D-chunked prime-power factorizations for the 310 used `m`, and 18 linear-checked witness blocks.
-/

private def smallPrime (bound : ℕ) (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ bound * bound) &&
  (List.range (bound + 1)).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

private lemma smallPrime_sound {bound p : ℕ} (h : smallPrime bound p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hsq hdiv
  have hrt : p.sqrt ≤ bound := by
    by_contra hgt
    have : (bound + 1) ^ 2 ≤ p := Nat.le_sqrt'.mp (by omega)
    nlinarith [h.1.2]
  have hchk := h.2 d (List.mem_range.mpr (by omega))
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hdlt : d < p := by
    by_contra hge
    have : p ≤ d := by omega
    have h2 : p * p ≤ d * d := Nat.mul_le_mul this this
    have h3 : d * d ≤ p := le_trans (Nat.mul_le_mul hsq hsq) (Nat.sqrt_le p)
    nlinarith [h.1.1]
  omega

private def smallPrimes180 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private lemma smallPrimes180_allPrime : smallPrimes180.all (smallPrime 14) = true := by decide +kernel
private lemma smallPrimes180_sorted : smallPrimes180.Pairwise (· < ·) := by decide +kernel
private lemma smallPrimes180_complete :
    (List.range 181).all (fun q => !smallPrime 14 q || smallPrimes180.contains q) = true := by decide +kernel

private def checkDivs (m : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if m < d * d then true else if m % d == 0 then false else checkDivs m ds

private lemma checkDivs_sound (m : ℕ) :
    ∀ L : List ℕ, L.Pairwise (· < ·) → checkDivs m L = true →
      ∀ d ∈ L, d * d ≤ m → ¬ d ∣ m
  | [], _, _, _, h, _ => by cases h
  | a :: ds, hsort, hchk, d, hmem, hsq => by
    simp only [List.pairwise_cons] at hsort
    simp only [checkDivs] at hchk
    by_cases hlt : m < a * a
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · omega
      · have := hsort.1 d hmem'
        have : a * a ≤ d * d := Nat.mul_le_mul (le_of_lt this) (le_of_lt this)
        omega
    · rw [if_neg hlt] at hchk
      by_cases hmod : (m % a == 0) = true
      · rw [if_pos hmod] at hchk; cases hchk
      · rw [if_neg hmod] at hchk
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · intro hdvd; exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact checkDivs_sound m ds hsort.2 hchk d hmem' hsq

private lemma checkDivs_complete (m : ℕ) (hm : m.Prime) :
    ∀ L : List ℕ, (∀ d ∈ L, d.Prime) → checkDivs m L = true
  | [], _ => rfl
  | a :: ds, hP => by
    simp only [checkDivs]
    split_ifs with hlt hmod
    · rfl
    · have haP : a.Prime := hP a (List.mem_cons_self ..)
      have hadvd : a ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      rcases hm.eq_one_or_self_of_dvd a hadvd with h1 | h2
      · have := haP.two_le; omega
      · have := haP.two_le; nlinarith
    · exact checkDivs_complete m hm ds (fun x hx => hP x (List.mem_cons_of_mem a hx))

private def isPrime181 (m : ℕ) : Bool :=
  2 ≤ m && m < 181 * 181 && checkDivs m smallPrimes180

private lemma isPrime181_iff {m : ℕ} (hm : m < 181 * 181) :
    isPrime181 m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isPrime181, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hm2, _⟩, hdivs⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hm2, ?_⟩
    intro d hd2 hdsq hdvd
    set q := d.minFac
    have hqP : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqm : q ∣ m := dvd_trans hqd hdvd
    have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hqsq : q * q ≤ m := by
      have h1 : q * q ≤ d * d := Nat.mul_le_mul hqle hqle
      have h2 : d * d ≤ m := le_trans (Nat.mul_le_mul hdsq hdsq) (Nat.sqrt_le m)
      exact le_trans h1 h2
    have hqlt : q < 181 := by nlinarith
    have hqSmall : smallPrime 14 q = true := by
      simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hqP.two_le, by omega⟩, ?_⟩
      intro x _
      by_cases hx2 : x < 2
      · exact Or.inl hx2
      · by_cases hqx : q ≤ x
        · exact Or.inr (Or.inl hqx)
        · right; right; intro hmod
          rcases hqP.eq_one_or_self_of_dvd x (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
    have hmem_bool := List.all_eq_true.mp smallPrimes180_complete q (List.mem_range.mpr hqlt)
    simp only [hqSmall, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hmem_bool
    exact checkDivs_sound m smallPrimes180 smallPrimes180_sorted hdivs q hmem_bool hqsq hqm
  · intro hP
    simp only [isPrime181, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hP.two_le, hm⟩, checkDivs_complete m hP smallPrimes180 ?_⟩
    intro d hd
    exact smallPrime_sound (List.all_eq_true.mp smallPrimes180_allPrime d hd)

private lemma isPrime181_sound {m : ℕ} (h : isPrime181 m = true) : m.Prime := by
  have hlt : m < 181 * 181 := by
    simp only [isPrime181, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact (isPrime181_iff hlt).mp h

private def countRange (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if isPrime181 (lo + len) then 1 else 0) + countRange lo len

private lemma countRange_eq (lo : ℕ) : ∀ len, lo + len < 181 * 181 →
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + countRange lo len
  | 0, _ => by simp [countRange]
  | len + 1, hlt => by
    rw [show lo + (len + 1) = (lo + len) + 1 by omega, Nat.count_succ,
      countRange_eq lo len (by omega), countRange]
    have hiff := isPrime181_iff (m := lo + len) (by omega)
    by_cases hp : (lo + len).Prime
    · have ht : isPrime181 (lo + len) = true := hiff.mpr hp
      simp [hp, ht]; omega
    · have hf : isPrime181 (lo + len) = false := by
        cases hb : isPrime181 (lo + len)
        · rfl
        · exact absurd (hiff.mp hb) hp
      simp [hp, hf]

private def checkSeg (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  s.1 + s.2.1 < 181 * 181 && countRange s.1 s.2.1 == s.2.2.1

private def segBlk0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 250, 53, 0), (250, 250, 42, 53), (500, 250, 37, 95), (750, 250, 36, 132)]
private lemma segBlk0_ok : segBlk0.all checkSeg = true := by decide +kernel

private def segBlk1 : List (ℕ × ℕ × ℕ × ℕ) := [(1000, 229, 32, 168), (1229, 198, 24, 200), (1427, 180, 28, 224), (1607, 90, 12, 252)]
private lemma segBlk1_ok : segBlk1.all checkSeg = true := by decide +kernel

private def segBlk2 : List (ℕ × ℕ × ℕ × ℕ) := [(1697, 250, 31, 264), (1947, 134, 17, 295), (2081, 6, 2, 312), (2087, 250, 31, 314)]
private lemma segBlk2_ok : segBlk2.all checkSeg = true := by decide +kernel

private def segBlk3 : List (ℕ × ℕ × ℕ × ℕ) := [(2337, 250, 31, 345), (2587, 250, 35, 376), (2837, 250, 30, 411), (3087, 212, 21, 441)]
private lemma segBlk3_ok : segBlk3.all checkSeg = true := by decide +kernel

private def segBlk4 : List (ℕ × ℕ × ℕ × ℕ) := [(3299, 30, 6, 462), (3329, 250, 32, 468), (3579, 2, 0, 500), (3581, 250, 31, 500)]
private lemma segBlk4_ok : segBlk4.all checkSeg = true := by decide +kernel

private def segBlk5 : List (ℕ × ℕ × ℕ × ℕ) := [(3831, 250, 31, 531), (4081, 148, 16, 562), (4229, 192, 22, 578), (4421, 250, 31, 600)]
private lemma segBlk5_ok : segBlk5.all checkSeg = true := by decide +kernel

private def segBlk6 : List (ℕ × ℕ × ℕ × ℕ) := [(4671, 116, 11, 631), (4787, 250, 32, 642), (5037, 250, 27, 674), (5287, 232, 27, 701)]
private lemma segBlk6_ok : segBlk6.all checkSeg = true := by decide +kernel

private def segBlk7 : List (ℕ × ℕ × ℕ × ℕ) := [(5519, 138, 16, 728), (5657, 250, 33, 744), (5907, 224, 21, 777), (6131, 250, 34, 798)]
private lemma segBlk7_ok : segBlk7.all checkSeg = true := by decide +kernel

private def segBlk8 : List (ℕ × ℕ × ℕ × ℕ) := [(6381, 250, 23, 832), (6631, 250, 30, 855), (6881, 246, 27, 885), (7127, 84, 8, 912)]
private lemma segBlk8_ok : segBlk8.all checkSeg = true := by decide +kernel

private def segBlk9 : List (ℕ × ℕ × ℕ × ℕ) := [(7211, 96, 10, 920), (7307, 250, 28, 930), (7557, 250, 29, 958), (7807, 250, 25, 987)]
private lemma segBlk9_ok : segBlk9.all checkSeg = true := by decide +kernel

private def segBlk10 : List (ℕ × ℕ × ℕ × ℕ) := [(8057, 250, 30, 1012), (8307, 250, 24, 1042), (8557, 250, 30, 1066), (8807, 250, 29, 1096)]
private lemma segBlk10_ok : segBlk10.all checkSeg = true := by decide +kernel

private def segBlk11 : List (ℕ × ℕ × ℕ × ℕ) := [(9057, 250, 26, 1125), (9307, 112, 13, 1151), (9419, 210, 24, 1164), (9629, 250, 30, 1188)]
private lemma segBlk11_ok : segBlk11.all checkSeg = true := by decide +kernel

private def segBlk12 : List (ℕ × ℕ × ℕ × ℕ) := [(9879, 250, 24, 1218), (10129, 250, 30, 1242), (10379, 78, 6, 1272), (10457, 250, 26, 1278)]
private lemma segBlk12_ok : segBlk12.all checkSeg = true := by decide +kernel

private def segBlk13 : List (ℕ × ℕ × ℕ × ℕ) := [(10707, 2, 0, 1304), (10709, 250, 27, 1304), (10959, 250, 25, 1331), (11209, 250, 25, 1356)]
private lemma segBlk13_ok : segBlk13.all checkSeg = true := by decide +kernel

private def segBlk14 : List (ℕ × ℕ × ℕ × ℕ) := [(11459, 250, 24, 1381), (11709, 230, 25, 1405), (11939, 30, 4, 1430), (11969, 138, 14, 1434)]
private lemma segBlk14_ok : segBlk14.all checkSeg = true := by decide +kernel

private def segBlk15 : List (ℕ × ℕ × ℕ × ℕ) := [(12107, 250, 27, 1448), (12357, 250, 30, 1475), (12607, 250, 27, 1505), (12857, 250, 27, 1532)]
private lemma segBlk15_ok : segBlk15.all checkSeg = true := by decide +kernel

private def segBlk16 : List (ℕ × ℕ × ℕ × ℕ) := [(13107, 250, 26, 1559), (13357, 250, 23, 1585), (13607, 72, 6, 1608), (13679, 30, 6, 1614)]
private lemma segBlk16_ok : segBlk16.all checkSeg = true := by decide +kernel

private def segBlk17 : List (ℕ × ℕ × ℕ × ℕ) := [(13709, 12, 2, 1620), (13721, 156, 16, 1622), (13877, 250, 25, 1638), (14127, 250, 21, 1663)]
private lemma segBlk17_ok : segBlk17.all checkSeg = true := by decide +kernel

private def segBlk18 : List (ℕ × ℕ × ℕ × ℕ) := [(14377, 250, 27, 1684), (14627, 250, 31, 1711), (14877, 250, 24, 1742), (15127, 160, 18, 1766)]
private lemma segBlk18_ok : segBlk18.all checkSeg = true := by decide +kernel

private def segBlk19 : List (ℕ × ℕ × ℕ × ℕ) := [(15287, 42, 6, 1784), (15329, 250, 26, 1790), (15579, 68, 8, 1816), (15647, 84, 8, 1824)]
private lemma segBlk19_ok : segBlk19.all checkSeg = true := by decide +kernel

private def segBlk20 : List (ℕ × ℕ × ℕ × ℕ) := [(15731, 250, 29, 1832), (15981, 86, 7, 1861), (16067, 120, 12, 1868), (16187, 250, 25, 1880)]
private lemma segBlk20_ok : segBlk20.all checkSeg = true := by decide +kernel

private def segBlk21 : List (ℕ × ℕ × ℕ × ℕ) := [(16437, 250, 24, 1905), (16687, 250, 24, 1929), (16937, 250, 25, 1953), (17187, 200, 20, 1978)]
private lemma segBlk21_ok : segBlk21.all checkSeg = true := by decide +kernel

private def segBlk22 : List (ℕ × ℕ × ℕ × ℕ) := [(17387, 250, 29, 1998), (17637, 44, 3, 2027), (17681, 108, 10, 2030), (17789, 250, 25, 2040)]
private lemma segBlk22_ok : segBlk22.all checkSeg = true := by decide +kernel

private def segBlk23 : List (ℕ × ℕ × ℕ × ℕ) := [(18039, 212, 25, 2065), (18251, 250, 28, 2090), (18501, 250, 22, 2118), (18751, 250, 18, 2140)]
private lemma segBlk23_ok : segBlk23.all checkSeg = true := by decide +kernel

private def segBlk24 : List (ℕ × ℕ × ℕ × ℕ) := [(19001, 250, 25, 2158), (19251, 250, 29, 2183), (19501, 250, 22, 2212), (19751, 250, 28, 2234)]
private lemma segBlk24_ok : segBlk24.all checkSeg = true := by decide +kernel

private def segBlk25 : List (ℕ × ℕ × ℕ × ℕ) := [(20001, 250, 27, 2262), (20251, 226, 21, 2289), (20477, 250, 23, 2310), (20727, 80, 9, 2333)]
private lemma segBlk25_ok : segBlk25.all checkSeg = true := by decide +kernel

private def segBlk26 : List (ℕ × ℕ × ℕ × ℕ) := [(20807, 174, 16, 2342), (20981, 210, 24, 2358), (21191, 250, 24, 2382), (21441, 158, 18, 2406)]
private lemma segBlk26_ok : segBlk26.all checkSeg = true := by decide +kernel

private def segBlk27 : List (ℕ × ℕ × ℕ × ℕ) := [(21599, 240, 24, 2424), (21839, 250, 27, 2448), (22089, 250, 25, 2475), (22339, 250, 24, 2500)]
private lemma segBlk27_ok : segBlk27.all checkSeg = true := by decide +kernel

private def segBlk28 : List (ℕ × ℕ × ℕ × ℕ) := [(22589, 250, 26, 2524), (22839, 250, 29, 2550), (23089, 250, 23, 2579), (23339, 250, 21, 2602)]
private lemma segBlk28_ok : segBlk28.all checkSeg = true := by decide +kernel

private def segBlk29 : List (ℕ × ℕ × ℕ × ℕ) := [(23589, 250, 29, 2623), (23839, 250, 27, 2652), (24089, 90, 11, 2679), (24179, 250, 22, 2690)]
private lemma segBlk29_ok : segBlk29.all checkSeg = true := by decide +kernel

private def segBlk30 : List (ℕ × ℕ × ℕ × ℕ) := [(24429, 250, 20, 2712), (24679, 250, 23, 2732), (24929, 250, 24, 2755), (25179, 128, 11, 2779)]
private lemma segBlk30_ok : segBlk30.all checkSeg = true := by decide +kernel

private def segBlk31 : List (ℕ × ℕ × ℕ × ℕ) := [(25307, 250, 23, 2790), (25557, 250, 28, 2813), (25807, 190, 17, 2841), (25997, 250, 25, 2858)]
private lemma segBlk31_ok : segBlk31.all checkSeg = true := by decide +kernel

private def segBlk32 : List (ℕ × ℕ × ℕ × ℕ) := [(26247, 250, 26, 2883), (26497, 250, 27, 2909), (26747, 250, 25, 2936), (26997, 110, 11, 2961)]
private lemma segBlk32_ok : segBlk32.all checkSeg = true := by decide +kernel

private def segBlk33 : List (ℕ × ℕ × ℕ × ℕ) := [(27107, 250, 19, 2972), (27357, 250, 21, 2991), (27607, 250, 30, 3012), (27857, 250, 24, 3042)]
private lemma segBlk33_ok : segBlk33.all checkSeg = true := by decide +kernel

private def segBlk34 : List (ℕ × ℕ × ℕ × ℕ) := [(28107, 250, 21, 3066), (28357, 250, 26, 3087), (28607, 250, 28, 3113), (28857, 250, 22, 3141)]
private lemma segBlk34_ok : segBlk34.all checkSeg = true := by decide +kernel

private def segBlk35 : List (ℕ × ℕ × ℕ × ℕ) := [(29107, 250, 26, 3163), (29357, 250, 24, 3189), (29607, 250, 20, 3213), (29857, 250, 22, 3233)]
private lemma segBlk35_ok : segBlk35.all checkSeg = true := by decide +kernel

private def segBlk36 : List (ℕ × ℕ × ℕ × ℕ) := [(30107, 250, 26, 3255), (30357, 250, 21, 3281), (30607, 250, 25, 3302), (30857, 250, 23, 3327)]
private lemma segBlk36_ok : segBlk36.all checkSeg = true := by decide +kernel

private def segBlk37 : List (ℕ × ℕ × ℕ × ℕ) := [(31107, 250, 29, 3350), (31357, 250, 21, 3379), (31607, 250, 22, 3400), (31857, 250, 23, 3422)]
private lemma segBlk37_ok : segBlk37.all checkSeg = true := by decide +kernel

private def segBlk38 : List (ℕ × ℕ × ℕ × ℕ) := [(32107, 250, 25, 3445), (32357, 204, 22, 3470)]
private lemma segBlk38_ok : segBlk38.all checkSeg = true := by decide +kernel


private lemma all_flatten_true {α : Type} (p : α → Bool) :
    ∀ Ls : List (List α), Ls.all (fun L => L.all p) = true → Ls.flatten.all p = true
  | [], _ => rfl
  | L :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatten_cons, List.all_append, h.1, all_flatten_true p rest h.2, Bool.and_self]

private def segBlks : List (List (ℕ × ℕ × ℕ × ℕ)) := [segBlk0, segBlk1, segBlk2, segBlk3, segBlk4, segBlk5, segBlk6, segBlk7, segBlk8, segBlk9, segBlk10, segBlk11, segBlk12, segBlk13, segBlk14, segBlk15, segBlk16, segBlk17, segBlk18, segBlk19, segBlk20, segBlk21, segBlk22, segBlk23, segBlk24, segBlk25, segBlk26, segBlk27, segBlk28, segBlk29, segBlk30, segBlk31, segBlk32, segBlk33, segBlk34, segBlk35, segBlk36, segBlk37, segBlk38]

private def allSegs : List (ℕ × ℕ × ℕ × ℕ) := segBlks.flatten

private lemma allSegs_ok : allSegs.all checkSeg = true := by
  apply all_flatten_true
  simp only [segBlks, List.all_cons, List.all_nil, segBlk0_ok, segBlk1_ok, segBlk2_ok, segBlk3_ok, segBlk4_ok, segBlk5_ok, segBlk6_ok, segBlk7_ok, segBlk8_ok, segBlk9_ok, segBlk10_ok, segBlk11_ok, segBlk12_ok, segBlk13_ok, segBlk14_ok, segBlk15_ok, segBlk16_ok, segBlk17_ok, segBlk18_ok, segBlk19_ok, segBlk20_ok, segBlk21_ok, segBlk22_ok, segBlk23_ok, segBlk24_ok, segBlk25_ok, segBlk26_ok, segBlk27_ok, segBlk28_ok, segBlk29_ok, segBlk30_ok, segBlk31_ok, segBlk32_ok, segBlk33_ok, segBlk34_ok, segBlk35_ok, segBlk36_ok, segBlk37_ok, segBlk38_ok, Bool.and_self]

private def checkChain (curPos curCum : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | s :: rest => (s.1 == curPos) && (s.2.2.2 == curCum) && checkChain (curPos + s.2.1) (curCum + s.2.2.1) rest

private lemma allSegs_chain : checkChain 0 0 allSegs = true := by decide +kernel

private lemma chain_counts : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (curPos curCum : ℕ),
    L.all checkSeg = true →
    checkChain curPos curCum L = true →
    Nat.count Nat.Prime curPos = curCum →
    ∀ s ∈ L, Nat.count Nat.Prime (s.1 + s.2.1) = s.2.2.2 + s.2.2.1
  | [], _, _, _, _, _, _, hs => by cases hs
  | s :: rest, curPos, curCum, hok, hch, hcnt, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨⟨hpos, hcum⟩, hrest⟩
    have hseg := hok.1
    simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hseg
    have hnext : Nat.count Nat.Prime (curPos + s.2.1) = curCum + s.2.2.1 := by
      rw [← hpos, countRange_eq s.1 s.2.1 hseg.1, hseg.2, hpos, hcnt]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · rwa [hpos, hcum]
    · exact chain_counts rest (curPos + s.2.1) (curCum + s.2.2.1) hok.2 hrest hnext x hmem

private def goodPs : List (ℕ × ℕ) := [(199, 1229), (223, 1427), (251, 1607), (263, 1697), (311, 2081), (313, 2087), (461, 3299), (467, 3329), (499, 3581), (577, 4229), (599, 4421), (641, 4787), (727, 5519), (743, 5657), (797, 6131), (911, 7127), (919, 7211), (929, 7307), (1163, 9419), (1187, 9629), (1277, 10457), (1303, 10709), (1429, 11939), (1433, 11969), (1447, 12107), (1613, 13679), (1619, 13709), (1621, 13721), (1637, 13877), (1783, 15287), (1789, 15329), (1823, 15647), (1831, 15731), (1867, 16067), (1879, 16187), (1997, 17387), (2029, 17681), (2039, 17789), (2089, 18251), (2309, 20477), (2341, 20807), (2357, 20981), (2381, 21191), (2423, 21599), (2447, 21839), (2689, 24179), (2789, 25307), (2857, 25997), (2971, 27107), (3491, 32561)]

private def checkGoodP (g : ℕ × ℕ) : Bool :=
  isPrime181 g.1 && isPrime181 g.2 && isPrime181 (g.2 + 2) &&
  allSegs.any (fun s => (s.1 + s.2.1 == g.2) && (s.2.2.2 + s.2.2.1 == g.1 + 1))

private lemma goodPs_ok : goodPs.all checkGoodP = true := by decide +kernel

private lemma goodPs_spec {g : ℕ × ℕ} (hg : g ∈ goodPs) :
    g.1.Prime ∧ (OMA.S_oeis_a236573.prime (g.1 + 2) + 2).Prime := by
  have h := List.all_eq_true.mp goodPs_ok g hg
  simp only [checkGoodP, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hp1, hp2⟩, hp3⟩, ⟨s, hsmem, hspos, hscum⟩⟩
  have hcnt0 : Nat.count Nat.Prime 0 = 0 := by simp
  have hcnt := chain_counts allSegs 0 0 allSegs_ok allSegs_chain hcnt0 s hsmem
  rw [hspos, hscum] at hcnt
  have hP1 : g.1.Prime := isPrime181_sound hp1
  have hP2 : g.2.Prime := isPrime181_sound hp2
  have hP3 : (g.2 + 2).Prime := isPrime181_sound hp3
  have hnth : OMA.S_oeis_a236573.prime (g.1 + 2) = g.2 := by
    unfold OMA.S_oeis_a236573.prime
    have hsub : g.1 + 2 - 1 = g.1 + 1 := by omega
    rw [hsub, ← hcnt]
    exact Nat.nth_count hP2
  rw [hnth]
  exact ⟨hP1, hP3⟩

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (r, e) :: rest => r ^ e * prodPow rest

private def phiPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (r, e) :: rest => (r - 1) * r ^ (e - 1) * phiPow rest

private def isStrictChain : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.1 < b.1) && isStrictChain (b :: rest)

private lemma strictChain_lt : ∀ (a : ℕ × ℕ) (L : List (ℕ × ℕ)),
    isStrictChain (a :: L) = true → ∀ x ∈ L, a.1 < x.1
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    simp only [isStrictChain, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (strictChain_lt b rest h.2 x hx')

private lemma coprime_prodPow {r : ℕ} (hr : r.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime ∧ r < x.1) → Nat.Coprime r (prodPow L)
  | [], _ => Nat.coprime_one_right r
  | (q, e) :: rest, h => by
    have hq := h (q, e) (List.mem_cons_self ..)
    have hcop1 : Nat.Coprime r q := (Nat.coprime_primes hr hq.1).mpr (ne_of_lt hq.2)
    have hcop2 : Nat.Coprime r (prodPow rest) :=
      coprime_prodPow hr rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [prodPow] using (hcop1.pow_right e).mul_right hcop2

private lemma totient_prodPow : ∀ L : List (ℕ × ℕ),
    isStrictChain L = true →
    (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) →
    Nat.totient (prodPow L) = phiPow L
  | [], _, _ => by simp [prodPow, phiPow]
  | (r, e) :: rest, hsc, hP => by
    have hre := hP (r, e) (List.mem_cons_self ..)
    have hrestP : ∀ x ∈ rest, x.1.Prime ∧ 1 ≤ x.2 := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hrestSc : isStrictChain rest = true := by
      cases rest with
      | nil => rfl
      | cons b bs =>
        simp only [isStrictChain, Bool.and_eq_true] at hsc
        exact hsc.2
    have hcop : Nat.Coprime (r ^ e) (prodPow rest) :=
      (coprime_prodPow hre.1 rest (fun x hx => ⟨(hrestP x hx).1, strictChain_lt (r, e) rest hsc x hx⟩)).pow_left e
    simp only [prodPow, phiPow]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hre.1 hre.2, totient_prodPow rest hrestSc hrestP]
    ring

private def checkTot (t : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  isStrictChain t.2.2 &&
  t.2.2.all (fun x => isPrime181 x.1 && 1 ≤ x.2) &&
  prodPow t.2.2 == t.1 &&
  phiPow t.2.2 == t.2.1

private def totCh0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(38, 18, [(2, 1), (19, 1)]), (93, 60, [(3, 1), (31, 1)]), (102, 32, [(2, 1), (3, 1), (17, 1)]), (111, 72, [(3, 1), (37, 1)]), (135, 72, [(3, 3), (5, 1)]), (147, 84, [(3, 1), (7, 2)]), (160, 64, [(2, 5), (5, 1)]), (170, 64, [(2, 1), (5, 1), (17, 1)]), (184, 88, [(2, 3), (23, 1)]), (198, 60, [(2, 1), (3, 2), (11, 1)]), (224, 96, [(2, 5), (7, 1)]), (225, 120, [(3, 2), (5, 2)]), (279, 180, [(3, 2), (31, 1)]), (289, 272, [(17, 2)]), (300, 80, [(2, 2), (3, 1), (5, 2)]), (315, 144, [(3, 2), (5, 1), (7, 1)]), (327, 216, [(3, 1), (109, 1)]), (334, 166, [(2, 1), (167, 1)])]
private lemma totCh0_ok : totCh0.all checkTot = true := by decide +kernel

private def totCh1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(357, 192, [(3, 1), (7, 1), (17, 1)]), (366, 120, [(2, 1), (3, 1), (61, 1)]), (380, 144, [(2, 2), (5, 1), (19, 1)]), (395, 312, [(5, 1), (79, 1)]), (396, 120, [(2, 2), (3, 2), (11, 1)]), (410, 160, [(2, 1), (5, 1), (41, 1)]), (423, 276, [(3, 2), (47, 1)]), (435, 224, [(3, 1), (5, 1), (29, 1)]), (441, 252, [(3, 2), (7, 2)]), (453, 300, [(3, 1), (151, 1)]), (461, 460, [(461, 1)]), (465, 240, [(3, 1), (5, 1), (31, 1)]), (466, 232, [(2, 1), (233, 1)]), (470, 184, [(2, 1), (5, 1), (47, 1)]), (476, 192, [(2, 2), (7, 1), (17, 1)]), (477, 312, [(3, 2), (53, 1)]), (478, 238, [(2, 1), (239, 1)]), (486, 162, [(2, 1), (3, 5)])]
private lemma totCh1_ok : totCh1.all checkTot = true := by decide +kernel

private def totCh2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(494, 216, [(2, 1), (13, 1), (19, 1)]), (495, 240, [(3, 2), (5, 1), (11, 1)]), (518, 216, [(2, 1), (7, 1), (37, 1)]), (522, 168, [(2, 1), (3, 2), (29, 1)]), (530, 208, [(2, 1), (5, 1), (53, 1)]), (536, 264, [(2, 3), (67, 1)]), (540, 144, [(2, 2), (3, 3), (5, 1)]), (549, 360, [(3, 2), (61, 1)]), (552, 176, [(2, 3), (3, 1), (23, 1)]), (555, 288, [(3, 1), (5, 1), (37, 1)]), (568, 280, [(2, 3), (71, 1)]), (570, 144, [(2, 1), (3, 1), (5, 1), (19, 1)]), (584, 288, [(2, 3), (73, 1)]), (585, 288, [(3, 2), (5, 1), (13, 1)]), (588, 168, [(2, 2), (3, 1), (7, 2)]), (599, 598, [(599, 1)]), (602, 252, [(2, 1), (7, 1), (43, 1)]), (606, 200, [(2, 1), (3, 1), (101, 1)])]
private lemma totCh2_ok : totCh2.all checkTot = true := by decide +kernel

private def totCh3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(612, 192, [(2, 2), (3, 2), (17, 1)]), (615, 320, [(3, 1), (5, 1), (41, 1)]), (626, 312, [(2, 1), (313, 1)]), (630, 144, [(2, 1), (3, 2), (5, 1), (7, 1)]), (639, 420, [(3, 2), (71, 1)]), (650, 240, [(2, 1), (5, 2), (13, 1)]), (654, 216, [(2, 1), (3, 1), (109, 1)]), (671, 600, [(11, 1), (61, 1)]), (672, 192, [(2, 5), (3, 1), (7, 1)]), (675, 360, [(3, 3), (5, 2)]), (685, 544, [(5, 1), (137, 1)]), (687, 456, [(3, 1), (229, 1)]), (695, 552, [(5, 1), (139, 1)]), (698, 348, [(2, 1), (349, 1)]), (714, 192, [(2, 1), (3, 1), (7, 1), (17, 1)]), (720, 192, [(2, 4), (3, 2), (5, 1)]), (722, 342, [(2, 1), (19, 2)]), (723, 480, [(3, 1), (241, 1)])]
private lemma totCh3_ok : totCh3.all checkTot = true := by decide +kernel

private def totCh4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(740, 288, [(2, 2), (5, 1), (37, 1)]), (741, 432, [(3, 1), (13, 1), (19, 1)]), (749, 636, [(7, 1), (107, 1)]), (750, 200, [(2, 1), (3, 1), (5, 3)]), (756, 216, [(2, 2), (3, 3), (7, 1)]), (766, 382, [(2, 1), (383, 1)]), (771, 512, [(3, 1), (257, 1)]), (777, 432, [(3, 1), (7, 1), (37, 1)]), (782, 352, [(2, 1), (17, 1), (23, 1)]), (783, 504, [(3, 3), (29, 1)]), (785, 624, [(5, 1), (157, 1)]), (798, 216, [(2, 1), (3, 1), (7, 1), (19, 1)]), (803, 720, [(11, 1), (73, 1)]), (808, 400, [(2, 3), (101, 1)]), (812, 336, [(2, 2), (7, 1), (29, 1)]), (813, 540, [(3, 1), (271, 1)]), (815, 648, [(5, 1), (163, 1)]), (818, 408, [(2, 1), (409, 1)])]
private lemma totCh4_ok : totCh4.all checkTot = true := by decide +kernel

private def totCh5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(820, 320, [(2, 2), (5, 1), (41, 1)]), (822, 272, [(2, 1), (3, 1), (137, 1)]), (827, 826, [(827, 1)]), (838, 418, [(2, 1), (419, 1)]), (840, 192, [(2, 3), (3, 1), (5, 1), (7, 1)]), (855, 432, [(3, 2), (5, 1), (19, 1)]), (873, 576, [(3, 2), (97, 1)]), (878, 438, [(2, 1), (439, 1)]), (885, 464, [(3, 1), (5, 1), (59, 1)]), (890, 352, [(2, 1), (5, 1), (89, 1)]), (894, 296, [(2, 1), (3, 1), (149, 1)]), (896, 384, [(2, 7), (7, 1)]), (901, 832, [(17, 1), (53, 1)]), (903, 504, [(3, 1), (7, 1), (43, 1)]), (904, 448, [(2, 3), (113, 1)]), (905, 720, [(5, 1), (181, 1)]), (918, 288, [(2, 1), (3, 3), (17, 1)]), (921, 612, [(3, 1), (307, 1)])]
private lemma totCh5_ok : totCh5.all checkTot = true := by decide +kernel

private def totCh6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(924, 240, [(2, 2), (3, 1), (7, 1), (11, 1)]), (930, 240, [(2, 1), (3, 1), (5, 1), (31, 1)]), (938, 396, [(2, 1), (7, 1), (67, 1)]), (945, 432, [(3, 3), (5, 1), (7, 1)]), (954, 312, [(2, 1), (3, 2), (53, 1)]), (958, 478, [(2, 1), (479, 1)]), (963, 636, [(3, 2), (107, 1)]), (965, 768, [(5, 1), (193, 1)]), (966, 264, [(2, 1), (3, 1), (7, 1), (23, 1)]), (975, 480, [(3, 1), (5, 2), (13, 1)]), (985, 784, [(5, 1), (197, 1)]), (987, 552, [(3, 1), (7, 1), (47, 1)]), (990, 240, [(2, 1), (3, 2), (5, 1), (11, 1)]), (993, 660, [(3, 1), (331, 1)]), (998, 498, [(2, 1), (499, 1)]), (1000, 400, [(2, 3), (5, 3)]), (1001, 720, [(7, 1), (11, 1), (13, 1)]), (1005, 528, [(3, 1), (5, 1), (67, 1)])]
private lemma totCh6_ok : totCh6.all checkTot = true := by decide +kernel

private def totCh7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1006, 502, [(2, 1), (503, 1)]), (1019, 1018, [(1019, 1)]), (1022, 432, [(2, 1), (7, 1), (73, 1)]), (1023, 600, [(3, 1), (11, 1), (31, 1)]), (1035, 528, [(3, 2), (5, 1), (23, 1)]), (1038, 344, [(2, 1), (3, 1), (173, 1)]), (1040, 384, [(2, 4), (5, 1), (13, 1)]), (1044, 336, [(2, 2), (3, 2), (29, 1)]), (1046, 522, [(2, 1), (523, 1)]), (1047, 696, [(3, 1), (349, 1)]), (1050, 240, [(2, 1), (3, 1), (5, 2), (7, 1)]), (1062, 348, [(2, 1), (3, 2), (59, 1)]), (1071, 576, [(3, 2), (7, 1), (17, 1)]), (1080, 288, [(2, 3), (3, 3), (5, 1)]), (1085, 720, [(5, 1), (7, 1), (31, 1)]), (1100, 400, [(2, 2), (5, 2), (11, 1)]), (1110, 288, [(2, 1), (3, 1), (5, 1), (37, 1)]), (1111, 1000, [(11, 1), (101, 1)])]
private lemma totCh7_ok : totCh7.all checkTot = true := by decide +kernel

private def totCh8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1128, 368, [(2, 3), (3, 1), (47, 1)]), (1138, 568, [(2, 1), (569, 1)]), (1140, 288, [(2, 2), (3, 1), (5, 1), (19, 1)]), (1143, 756, [(3, 2), (127, 1)]), (1146, 380, [(2, 1), (3, 1), (191, 1)]), (1155, 480, [(3, 1), (5, 1), (7, 1), (11, 1)]), (1167, 776, [(3, 1), (389, 1)]), (1170, 288, [(2, 1), (3, 2), (5, 1), (13, 1)]), (1176, 336, [(2, 3), (3, 1), (7, 2)]), (1179, 780, [(3, 2), (131, 1)]), (1182, 392, [(2, 1), (3, 1), (197, 1)]), (1185, 624, [(3, 1), (5, 1), (79, 1)]), (1190, 384, [(2, 1), (5, 1), (7, 1), (17, 1)]), (1200, 320, [(2, 4), (3, 1), (5, 2)]), (1203, 800, [(3, 1), (401, 1)]), (1209, 720, [(3, 1), (13, 1), (31, 1)]), (1214, 606, [(2, 1), (607, 1)]), (1215, 648, [(3, 5), (5, 1)])]
private lemma totCh8_ok : totCh8.all checkTot = true := by decide +kernel

private def totCh9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1221, 720, [(3, 1), (11, 1), (37, 1)]), (1230, 320, [(2, 1), (3, 1), (5, 1), (41, 1)]), (1242, 396, [(2, 1), (3, 3), (23, 1)]), (1248, 384, [(2, 5), (3, 1), (13, 1)]), (1272, 416, [(2, 3), (3, 1), (53, 1)]), (1278, 420, [(2, 1), (3, 2), (71, 1)]), (1286, 642, [(2, 1), (643, 1)]), (1296, 432, [(2, 4), (3, 4)]), (1313, 1200, [(13, 1), (101, 1)]), (1315, 1048, [(5, 1), (263, 1)]), (1317, 876, [(3, 1), (439, 1)]), (1318, 658, [(2, 1), (659, 1)]), (1326, 384, [(2, 1), (3, 1), (13, 1), (17, 1)]), (1331, 1210, [(11, 3)]), (1340, 528, [(2, 2), (5, 1), (67, 1)]), (1345, 1072, [(5, 1), (269, 1)]), (1350, 360, [(2, 1), (3, 3), (5, 2)]), (1353, 800, [(3, 1), (11, 1), (41, 1)])]
private lemma totCh9_ok : totCh9.all checkTot = true := by decide +kernel

private def totCh10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1362, 452, [(2, 1), (3, 1), (227, 1)]), (1374, 456, [(2, 1), (3, 1), (229, 1)]), (1383, 920, [(3, 1), (461, 1)]), (1385, 1104, [(5, 1), (277, 1)]), (1398, 464, [(2, 1), (3, 1), (233, 1)]), (1401, 932, [(3, 1), (467, 1)]), (1404, 432, [(2, 2), (3, 3), (13, 1)]), (1419, 840, [(3, 1), (11, 1), (43, 1)]), (1420, 560, [(2, 2), (5, 1), (71, 1)]), (1425, 720, [(3, 1), (5, 2), (19, 1)]), (1428, 384, [(2, 2), (3, 1), (7, 1), (17, 1)]), (1430, 480, [(2, 1), (5, 1), (11, 1), (13, 1)]), (1434, 476, [(2, 1), (3, 1), (239, 1)]), (1455, 768, [(3, 1), (5, 1), (97, 1)]), (1461, 972, [(3, 1), (487, 1)]), (1479, 896, [(3, 1), (17, 1), (29, 1)]), (1485, 720, [(3, 3), (5, 1), (11, 1)]), (1490, 592, [(2, 1), (5, 1), (149, 1)])]
private lemma totCh10_ok : totCh10.all checkTot = true := by decide +kernel

private def totCh11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1503, 996, [(3, 2), (167, 1)]), (1505, 1008, [(5, 1), (7, 1), (43, 1)]), (1512, 432, [(2, 3), (3, 3), (7, 1)]), (1527, 1016, [(3, 1), (509, 1)]), (1528, 760, [(2, 3), (191, 1)]), (1530, 384, [(2, 1), (3, 2), (5, 1), (17, 1)]), (1533, 864, [(3, 1), (7, 1), (73, 1)]), (1538, 768, [(2, 1), (769, 1)]), (1557, 1032, [(3, 2), (173, 1)]), (1563, 1040, [(3, 1), (521, 1)]), (1578, 524, [(2, 1), (3, 1), (263, 1)]), (1584, 480, [(2, 4), (3, 2), (11, 1)]), (1599, 960, [(3, 1), (13, 1), (41, 1)]), (1610, 528, [(2, 1), (5, 1), (7, 1), (23, 1)]), (1626, 540, [(2, 1), (3, 1), (271, 1)]), (1629, 1080, [(3, 2), (181, 1)]), (1632, 512, [(2, 5), (3, 1), (17, 1)]), (1652, 696, [(2, 2), (7, 1), (59, 1)])]
private lemma totCh11_ok : totCh11.all checkTot = true := by decide +kernel

private def totCh12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1659, 936, [(3, 1), (7, 1), (79, 1)]), (1665, 864, [(3, 2), (5, 1), (37, 1)]), (1677, 1008, [(3, 1), (13, 1), (43, 1)]), (1692, 552, [(2, 2), (3, 2), (47, 1)]), (1694, 660, [(2, 1), (7, 1), (11, 2)]), (1713, 1140, [(3, 1), (571, 1)]), (1716, 480, [(2, 2), (3, 1), (11, 1), (13, 1)]), (1718, 858, [(2, 1), (859, 1)]), (1726, 862, [(2, 1), (863, 1)]), (1731, 1152, [(3, 1), (577, 1)]), (1743, 984, [(3, 1), (7, 1), (83, 1)]), (1745, 1392, [(5, 1), (349, 1)]), (1746, 576, [(2, 1), (3, 2), (97, 1)]), (1749, 1040, [(3, 1), (11, 1), (53, 1)]), (1755, 864, [(3, 3), (5, 1), (13, 1)]), (1761, 1172, [(3, 1), (587, 1)]), (1773, 1176, [(3, 2), (197, 1)]), (1774, 886, [(2, 1), (887, 1)])]
private lemma totCh12_ok : totCh12.all checkTot = true := by decide +kernel

private def totCh13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1778, 756, [(2, 1), (7, 1), (127, 1)]), (1780, 704, [(2, 2), (5, 1), (89, 1)]), (1785, 768, [(3, 1), (5, 1), (7, 1), (17, 1)]), (1794, 528, [(2, 1), (3, 1), (13, 1), (23, 1)]), (1797, 1196, [(3, 1), (599, 1)]), (1800, 480, [(2, 3), (3, 2), (5, 2)]), (1805, 1368, [(5, 1), (19, 2)]), (1806, 504, [(2, 1), (3, 1), (7, 1), (43, 1)]), (1818, 600, [(2, 1), (3, 2), (101, 1)]), (1830, 480, [(2, 1), (3, 1), (5, 1), (61, 1)]), (1835, 1464, [(5, 1), (367, 1)]), (1841, 1572, [(7, 1), (263, 1)]), (1845, 960, [(3, 2), (5, 1), (41, 1)]), (1848, 480, [(2, 3), (3, 1), (7, 1), (11, 1)]), (1858, 928, [(2, 1), (929, 1)]), (1862, 756, [(2, 1), (7, 2), (19, 1)]), (1863, 1188, [(3, 4), (23, 1)]), (1869, 1056, [(3, 1), (7, 1), (89, 1)])]
private lemma totCh13_ok : totCh13.all checkTot = true := by decide +kernel

private def totCh14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(1872, 576, [(2, 4), (3, 2), (13, 1)]), (1894, 946, [(2, 1), (947, 1)]), (1904, 768, [(2, 4), (7, 1), (17, 1)]), (1906, 952, [(2, 1), (953, 1)]), (1920, 512, [(2, 7), (3, 1), (5, 1)]), (1928, 960, [(2, 3), (241, 1)]), (1934, 966, [(2, 1), (967, 1)]), (1938, 576, [(2, 1), (3, 1), (17, 1), (19, 1)]), (1945, 1552, [(5, 1), (389, 1)]), (1972, 896, [(2, 2), (17, 1), (29, 1)]), (1976, 864, [(2, 3), (13, 1), (19, 1)]), (1986, 660, [(2, 1), (3, 1), (331, 1)]), (1988, 840, [(2, 2), (7, 1), (71, 1)]), (2005, 1600, [(5, 1), (401, 1)]), (2016, 576, [(2, 5), (3, 2), (7, 1)]), (2022, 672, [(2, 1), (3, 1), (337, 1)]), (2025, 1080, [(3, 4), (5, 2)]), (2028, 624, [(2, 2), (3, 1), (13, 2)])]
private lemma totCh14_ok : totCh14.all checkTot = true := by decide +kernel

private def totCh15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(2030, 672, [(2, 1), (5, 1), (7, 1), (29, 1)]), (2031, 1352, [(3, 1), (677, 1)]), (2055, 1088, [(3, 1), (5, 1), (137, 1)]), (2058, 588, [(2, 1), (3, 1), (7, 3)]), (2067, 1248, [(3, 1), (13, 1), (53, 1)]), (2070, 528, [(2, 1), (3, 2), (5, 1), (23, 1)]), (2073, 1380, [(3, 1), (691, 1)]), (2078, 1038, [(2, 1), (1039, 1)]), (2079, 1080, [(3, 3), (7, 1), (11, 1)]), (2085, 1104, [(3, 1), (5, 1), (139, 1)]), (2090, 720, [(2, 1), (5, 1), (11, 1), (19, 1)]), (2105, 1680, [(5, 1), (421, 1)]), (2108, 960, [(2, 2), (17, 1), (31, 1)]), (2116, 1012, [(2, 2), (23, 2)]), (2118, 704, [(2, 1), (3, 1), (353, 1)]), (2126, 1062, [(2, 1), (1063, 1)]), (2130, 560, [(2, 1), (3, 1), (5, 1), (71, 1)]), (2138, 1068, [(2, 1), (1069, 1)])]
private lemma totCh15_ok : totCh15.all checkTot = true := by decide +kernel

private def totCh16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(2142, 576, [(2, 1), (3, 2), (7, 1), (17, 1)]), (2145, 960, [(3, 1), (5, 1), (11, 1), (13, 1)]), (2154, 716, [(2, 1), (3, 1), (359, 1)]), (2178, 660, [(2, 1), (3, 2), (11, 2)]), (2184, 576, [(2, 3), (3, 1), (7, 1), (13, 1)]), (2196, 720, [(2, 2), (3, 2), (61, 1)]), (2219, 1896, [(7, 1), (317, 1)]), (2238, 744, [(2, 1), (3, 1), (373, 1)]), (2246, 1122, [(2, 1), (1123, 1)]), (2259, 1500, [(3, 2), (251, 1)]), (2262, 672, [(2, 1), (3, 1), (13, 1), (29, 1)]), (2268, 648, [(2, 2), (3, 4), (7, 1)]), (2270, 904, [(2, 1), (5, 1), (227, 1)]), (2288, 960, [(2, 4), (11, 1), (13, 1)]), (2298, 764, [(2, 1), (3, 1), (383, 1)]), (2318, 1080, [(2, 1), (19, 1), (61, 1)]), (2326, 1162, [(2, 1), (1163, 1)]), (2346, 704, [(2, 1), (3, 1), (17, 1), (23, 1)])]
private lemma totCh16_ok : totCh16.all checkTot = true := by decide +kernel

private def totCh17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [(2355, 1248, [(3, 1), (5, 1), (157, 1)]), (2367, 1572, [(3, 2), (263, 1)]), (2386, 1192, [(2, 1), (1193, 1)]), (2405, 1728, [(5, 1), (13, 1), (37, 1)])]
private lemma totCh17_ok : totCh17.all checkTot = true := by decide +kernel


private def totChunks : List (List (ℕ × ℕ × List (ℕ × ℕ))) := [totCh0, totCh1, totCh2, totCh3, totCh4, totCh5, totCh6, totCh7, totCh8, totCh9, totCh10, totCh11, totCh12, totCh13, totCh14, totCh15, totCh16, totCh17]

private lemma totChunks_ok : totChunks.all (fun ch => ch.all checkTot) = true := by
  simp only [totChunks, List.all_cons, List.all_nil, totCh0_ok, totCh1_ok, totCh2_ok, totCh3_ok, totCh4_ok, totCh5_ok, totCh6_ok, totCh7_ok, totCh8_ok, totCh9_ok, totCh10_ok, totCh11_ok, totCh12_ok, totCh13_ok, totCh14_ok, totCh15_ok, totCh16_ok, totCh17_ok, Bool.and_self]

private lemma totChunks_spec {ch : List (ℕ × ℕ × List (ℕ × ℕ))} {t : ℕ × ℕ × List (ℕ × ℕ)}
    (hch : ch ∈ totChunks) (ht : t ∈ ch) : Nat.totient t.1 = t.2.1 := by
  have h1 := List.all_eq_true.mp totChunks_ok ch hch
  have h := List.all_eq_true.mp h1 t ht
  simp only [checkTot, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hsc, hall⟩, hprod⟩, hphi⟩
  rw [← hprod, ← hphi]
  exact totient_prodPow t.2.2 hsc (fun x hx => ⟨isPrime181_sound (hall x hx).1, (hall x hx).2⟩)

private def checkWit (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let n := w.1; let pi := w.2.1; let mc := w.2.2.1; let mo := w.2.2.2
  let gp := goodPs.getD pi (0, 0)
  let ch := totChunks.getD mc []
  let mp := ch.getD mo (0, 0, [])
  let p := gp.1; let m := mp.1; let phi := mp.2.1
  pi < goodPs.length && mc < totChunks.length && mo < ch.length &&
  0 < m && m < n && p < 2 * n &&
  2 * (n - m) + phi == p + 1 &&
  isPrime181 (2 * n - p)

private def checkSeq (cur : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: rest => (w.1 == cur) && checkSeq (cur + 1) rest

private lemma checkSeq_cover : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (cur : ℕ),
    checkSeq cur L = true →
    ∀ n, cur ≤ n → n < cur + L.length → ∃ w ∈ L, w.1 = n
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | w :: rest, cur, hchk, n, h1, h2 => by
    simp only [checkSeq, Bool.and_eq_true, beq_iff_eq] at hchk
    simp only [List.length_cons] at h2
    by_cases hne : n = cur
    · exact ⟨w, List.mem_cons_self .., by omega⟩
    · obtain ⟨w', hw', hw'n⟩ := checkSeq_cover rest (cur + 1) hchk.2 n (by omega) (by omega)
      exact ⟨w', List.mem_cons_of_mem _ hw', hw'n⟩

private def witBlk0 : List (ℕ × ℕ × ℕ × ℕ) := [(713, 10, 3, 10), (714, 4, 3, 3), (715, 5, 3, 3), (716, 15, 0, 14), (717, 9, 2, 10), (718, 0, 3, 14), (719, 10, 3, 12), (720, 8, 3, 2), (721, 16, 1, 0), (722, 13, 1, 12), (723, 12, 1, 16), (724, 0, 3, 15), (725, 11, 2, 5), (726, 6, 3, 9), (727, 9, 2, 3), (728, 10, 2, 10), (729, 6, 2, 11), (730, 1, 3, 14), (731, 11, 2, 2), (732, 4, 3, 8), (733, 5, 3, 8), (734, 11, 3, 10), (735, 6, 2, 14), (736, 1, 3, 15), (737, 6, 2, 17), (738, 7, 2, 14), (739, 12, 2, 1), (740, 7, 2, 17), (741, 10, 2, 13), (742, 12, 1, 13), (743, 13, 3, 7), (744, 2, 3, 14), (745, 8, 3, 9), (746, 23, 0, 0), (747, 6, 3, 0), (748, 8, 2, 11), (749, 11, 2, 10), (750, 2, 3, 15), (751, 21, 0, 4), (752, 4, 4, 0), (753, 5, 4, 0), (754, 8, 2, 14), (755, 6, 3, 13), (756, 3, 3, 15), (757, 9, 2, 6), (758, 7, 3, 13), (759, 7, 4, 1), (760, 1, 4, 4), (761, 6, 3, 5), (762, 1, 4, 3), (763, 16, 1, 9), (764, 7, 3, 5), (765, 9, 2, 16), (766, 8, 3, 0), (767, 20, 0, 6), (768, 10, 2, 6), (769, 12, 1, 17), (770, 10, 3, 2), (771, 15, 1, 8), (772, 9, 3, 17), (773, 17, 1, 2), (774, 2, 4, 4), (775, 5, 3, 14), (776, 2, 4, 3), (777, 6, 3, 6), (778, 22, 0, 1), (779, 14, 1, 14), (780, 3, 4, 4), (781, 5, 3, 15), (782, 3, 4, 3), (783, 10, 3, 17), (784, 9, 3, 9), (785, 7, 3, 16), (786, 15, 1, 5), (787, 9, 2, 11), (788, 17, 1, 7), (789, 6, 3, 3), (790, 12, 2, 4), (791, 11, 3, 2), (792, 6, 4, 7), (793, 9, 2, 14), (794, 11, 4, 10), (795, 7, 4, 7), (796, 8, 3, 6), (797, 11, 2, 16), (798, 10, 2, 11), (799, 24, 0, 3), (800, 13, 2, 10), (801, 8, 3, 16), (802, 1, 4, 11), (803, 13, 4, 2), (804, 4, 4, 4), (805, 5, 4, 4), (806, 4, 4, 3), (807, 5, 4, 3), (808, 8, 3, 3), (809, 7, 4, 5), (810, 7, 3, 8), (811, 8, 4, 7), (812, 13, 2, 12)]
private lemma witBlk0_ok : witBlk0.all checkWit = true := by decide +kernel
private lemma witBlk0_seq : checkSeq 713 witBlk0 = true := by decide +kernel
private lemma witBlk0_len : witBlk0.length = 100 := by decide

private def witBlk1 : List (ℕ × ℕ × ℕ × ℕ) := [(813, 9, 3, 13), (814, 9, 4, 1), (815, 10, 4, 6), (816, 2, 4, 11), (817, 21, 0, 11), (818, 14, 3, 12), (819, 9, 3, 5), (820, 9, 4, 9), (821, 18, 1, 3), (822, 3, 4, 11), (823, 12, 3, 11), (824, 10, 3, 13), (825, 8, 4, 5), (826, 8, 3, 8), (827, 6, 4, 0), (828, 12, 2, 8), (829, 16, 2, 7), (830, 7, 4, 0), (831, 10, 4, 9), (832, 9, 4, 15), (833, 18, 0, 17), (834, 12, 3, 2), (835, 9, 3, 6), (836, 11, 4, 6), (837, 6, 4, 8), (838, 16, 1, 13), (839, 6, 4, 13), (840, 7, 4, 8), (841, 21, 0, 12), (842, 4, 5, 1), (843, 5, 5, 1), (844, 0, 5, 4), (845, 6, 4, 17), (846, 4, 4, 11), (847, 5, 4, 11), (848, 7, 4, 17), (849, 6, 3, 14), (850, 9, 4, 7), (851, 10, 3, 16), (852, 7, 3, 14), (853, 22, 0, 7), (854, 14, 3, 1), (855, 6, 3, 15), (856, 1, 5, 4), (857, 23, 0, 8), (858, 7, 3, 15), (859, 12, 3, 9), (860, 6, 5, 3), (861, 10, 4, 7), (862, 12, 2, 11), (863, 7, 5, 3), (864, 8, 4, 17), (865, 9, 3, 8), (866, 15, 2, 2), (867, 11, 3, 6), (868, 8, 3, 14), (869, 14, 3, 2), (870, 2, 5, 4), (871, 16, 2, 9), (872, 11, 3, 16), (873, 7, 5, 5), (874, 8, 3, 15), (875, 6, 4, 14), (876, 3, 5, 4), (877, 24, 0, 13), (878, 7, 4, 14), (879, 6, 4, 4), (880, 12, 3, 0), (881, 6, 4, 3), (882, 7, 4, 4), (883, 21, 1, 10), (884, 7, 4, 3), (885, 9, 4, 0), (886, 16, 2, 4), (887, 7, 5, 8), (888, 12, 3, 13), (889, 8, 5, 5), (890, 6, 5, 7), (891, 6, 5, 0), (892, 24, 0, 9), (893, 7, 5, 7), (894, 7, 5, 0), (895, 9, 4, 8), (896, 10, 4, 0), (897, 9, 4, 13), (898, 8, 4, 4), (899, 15, 4, 12), (900, 4, 5, 4), (901, 5, 5, 4), (902, 4, 5, 10), (903, 5, 5, 10), (904, 22, 0, 12), (905, 14, 2, 17), (906, 10, 4, 8), (907, 9, 3, 14), (908, 10, 4, 13), (909, 8, 5, 7), (910, 8, 5, 0), (911, 6, 5, 14), (912, 18, 1, 5)]
private lemma witBlk1_ok : witBlk1.all checkWit = true := by decide +kernel
private lemma witBlk1_seq : checkSeq 813 witBlk1 = true := by decide +kernel
private lemma witBlk1_len : witBlk1.length = 100 := by decide

private def witBlk2 : List (ℕ × ℕ × ℕ × ℕ) := [(913, 9, 3, 15), (914, 7, 5, 14), (915, 12, 3, 16), (916, 27, 0, 5), (917, 6, 5, 1), (918, 9, 5, 3), (919, 16, 3, 11), (920, 7, 5, 1), (921, 6, 4, 11), (922, 12, 3, 3), (923, 13, 3, 16), (924, 7, 4, 11), (925, 12, 4, 7), (926, 15, 3, 2), (927, 11, 4, 8), (928, 9, 5, 5), (929, 10, 5, 3), (930, 2, 6, 0), (931, 5, 5, 16), (932, 15, 2, 16), (933, 9, 4, 14), (934, 22, 0, 16), (935, 6, 5, 11), (936, 2, 6, 1), (937, 9, 4, 4), (938, 7, 5, 11), (939, 9, 4, 3), (940, 8, 4, 11), (941, 15, 5, 12), (942, 3, 6, 1), (943, 16, 3, 17), (944, 10, 4, 14), (945, 6, 5, 9), (946, 22, 1, 10), (947, 13, 4, 5), (948, 7, 5, 9), (949, 9, 5, 0), (950, 10, 4, 3), (951, 10, 5, 13), (952, 21, 2, 15), (953, 10, 5, 8), (954, 8, 5, 11), (955, 5, 6, 4), (956, 17, 4, 16), (957, 13, 5, 6), (958, 16, 2, 11), (959, 10, 5, 7), (960, 4, 6, 0), (961, 5, 6, 0), (962, 15, 2, 17), (963, 7, 6, 3), (964, 8, 5, 9), (965, 11, 4, 14), (966, 4, 6, 1), (967, 5, 6, 1), (968, 13, 4, 0), (969, 8, 6, 5), (970, 12, 4, 8), (971, 6, 6, 2), (972, 11, 5, 13), (973, 21, 1, 15), (974, 7, 6, 2), (975, 6, 5, 4), (976, 16, 3, 0), (977, 6, 5, 10), (978, 7, 5, 4), (979, 8, 6, 3), (980, 7, 5, 10), (981, 11, 5, 0), (982, 12, 3, 14), (983, 25, 0, 10), (984, 14, 5, 6), (985, 8, 6, 9), (986, 10, 5, 1), (987, 13, 5, 17), (988, 12, 3, 15), (989, 17, 3, 13), (990, 4, 6, 8), (991, 5, 6, 8), (992, 14, 6, 10), (993, 9, 5, 11), (994, 8, 5, 4), (995, 14, 4, 0), (996, 2, 6, 12), (997, 21, 1, 11), (998, 19, 2, 5), (999, 8, 6, 14), (1000, 9, 6, 11), (1001, 11, 5, 14), (1002, 3, 6, 12), (1003, 9, 5, 9), (1004, 10, 5, 11), (1005, 6, 5, 16), (1006, 16, 3, 6), (1007, 11, 5, 1), (1008, 7, 5, 16), (1009, 12, 6, 6), (1010, 17, 5, 15), (1011, 10, 6, 11), (1012, 12, 4, 4)]
private lemma witBlk2_ok : witBlk2.all checkWit = true := by decide +kernel
private lemma witBlk2_seq : checkSeq 913 witBlk2 = true := by decide +kernel
private lemma witBlk2_len : witBlk2.length = 100 := by decide

private def witBlk3 : List (ℕ × ℕ × ℕ × ℕ) := [(1013, 13, 6, 16), (1014, 10, 5, 9), (1015, 12, 5, 13), (1016, 13, 4, 14), (1017, 12, 5, 8), (1018, 9, 6, 3), (1019, 10, 6, 5), (1020, 13, 4, 4), (1021, 16, 4, 7), (1022, 13, 4, 3), (1023, 12, 5, 7), (1024, 8, 5, 16), (1025, 11, 5, 11), (1026, 4, 6, 12), (1027, 5, 6, 12), (1028, 14, 5, 3), (1029, 6, 6, 4), (1030, 9, 6, 17), (1031, 6, 6, 15), (1032, 7, 6, 4), (1033, 9, 5, 4), (1034, 7, 6, 15), (1035, 6, 6, 0), (1036, 16, 3, 8), (1037, 6, 7, 2), (1038, 7, 6, 0), (1039, 24, 1, 8), (1040, 7, 7, 2), (1041, 6, 6, 1), (1042, 27, 1, 10), (1043, 14, 4, 14), (1044, 7, 6, 1), (1045, 16, 5, 6), (1046, 10, 5, 10), (1047, 14, 4, 4), (1048, 8, 6, 4), (1049, 10, 6, 14), (1050, 8, 6, 15), (1051, 22, 1, 4), (1052, 13, 5, 14), (1053, 16, 6, 10), (1054, 8, 6, 0), (1055, 10, 7, 0), (1056, 2, 7, 10), (1057, 21, 1, 17), (1058, 13, 5, 1), (1059, 14, 5, 0), (1060, 8, 6, 1), (1061, 11, 6, 2), (1062, 3, 7, 10), (1063, 9, 5, 16), (1064, 15, 4, 13), (1065, 6, 6, 8), (1066, 16, 4, 8), (1067, 11, 5, 10), (1068, 7, 6, 8), (1069, 24, 1, 11), (1070, 11, 6, 14), (1071, 10, 7, 4), (1072, 9, 7, 12), (1073, 17, 4, 13), (1074, 9, 7, 8), (1075, 12, 6, 11), (1076, 11, 7, 0), (1077, 18, 3, 9), (1078, 12, 5, 9), (1079, 6, 7, 6), (1080, 15, 3, 15), (1081, 21, 3, 4), (1082, 7, 7, 6), (1083, 10, 7, 12), (1084, 8, 6, 8), (1085, 10, 7, 8), (1086, 4, 7, 10), (1087, 5, 7, 10), (1088, 18, 2, 17), (1089, 9, 6, 15), (1090, 21, 2, 3), (1091, 13, 6, 5), (1092, 4, 7, 13), (1093, 5, 7, 13), (1094, 17, 5, 3), (1095, 9, 7, 2), (1096, 27, 1, 6), (1097, 6, 7, 5), (1098, 8, 7, 6), (1099, 9, 6, 1), (1100, 7, 7, 5), (1101, 6, 6, 12), (1102, 24, 1, 13), (1103, 14, 5, 11), (1104, 7, 6, 12), (1105, 12, 6, 17), (1106, 10, 7, 2), (1107, 6, 7, 7), (1108, 12, 5, 4), (1109, 15, 5, 8), (1110, 7, 7, 7), (1111, 16, 5, 13), (1112, 13, 6, 2)]
private lemma witBlk3_ok : witBlk3.all checkWit = true := by decide +kernel
private lemma witBlk3_seq : checkSeq 1013 witBlk3 = true := by decide +kernel
private lemma witBlk3_len : witBlk3.length = 100 := by decide

private def witBlk4 : List (ℕ × ℕ × ℕ × ℕ) := [(1113, 12, 6, 14), (1114, 27, 1, 9), (1115, 15, 5, 7), (1116, 8, 7, 5), (1117, 27, 1, 1), (1118, 13, 5, 10), (1119, 6, 7, 11), (1120, 8, 6, 12), (1121, 11, 6, 15), (1122, 4, 7, 16), (1123, 5, 7, 16), (1124, 14, 7, 14), (1125, 11, 6, 0), (1126, 8, 7, 7), (1127, 11, 7, 2), (1128, 14, 6, 3), (1129, 22, 5, 2), (1130, 20, 4, 16), (1131, 6, 7, 15), (1132, 27, 1, 15), (1133, 18, 3, 16), (1134, 7, 7, 15), (1135, 12, 7, 4), (1136, 15, 5, 14), (1137, 9, 7, 6), (1138, 8, 7, 11), (1139, 14, 6, 2), (1140, 14, 6, 17), (1141, 22, 2, 4), (1142, 15, 5, 1), (1143, 9, 8, 1), (1144, 22, 3, 4), (1145, 14, 5, 10), (1146, 13, 5, 16), (1147, 12, 7, 12), (1148, 10, 7, 6), (1149, 12, 7, 8), (1150, 8, 7, 15), (1151, 17, 5, 1), (1152, 4, 8, 2), (1153, 5, 8, 2), (1154, 10, 8, 1), (1155, 9, 7, 5), (1156, 21, 2, 14), (1157, 13, 7, 8), (1158, 18, 3, 8), (1159, 9, 6, 12), (1160, 15, 5, 11), (1161, 6, 7, 10), (1162, 12, 6, 4), (1163, 18, 6, 7), (1164, 7, 7, 10), (1165, 8, 8, 5), (1166, 10, 7, 5), (1167, 6, 7, 13), (1168, 12, 6, 0), (1169, 11, 7, 6), (1170, 7, 7, 13), (1171, 16, 6, 11), (1172, 13, 6, 15), (1173, 14, 5, 16), (1174, 12, 6, 1), (1175, 6, 8, 0), (1176, 10, 7, 7), (1177, 9, 7, 11), (1178, 7, 8, 0), (1179, 15, 7, 3), (1180, 8, 7, 10), (1181, 15, 7, 14), (1182, 4, 8, 7), (1183, 5, 8, 7), (1184, 14, 7, 8), (1185, 15, 6, 3), (1186, 8, 7, 13), (1187, 6, 8, 4), (1188, 10, 7, 11), (1189, 9, 7, 15), (1190, 7, 8, 4), (1191, 11, 6, 12), (1192, 24, 2, 6), (1193, 18, 7, 17), (1194, 8, 8, 0), (1195, 16, 6, 9), (1196, 15, 6, 2), (1197, 6, 7, 16), (1198, 12, 6, 8), (1199, 14, 6, 15), (1200, 7, 7, 16), (1201, 16, 6, 17), (1202, 15, 5, 10), (1203, 14, 6, 0), (1204, 9, 8, 5), (1205, 14, 7, 2), (1206, 8, 8, 4), (1207, 24, 3, 17), (1208, 19, 4, 17), (1209, 11, 7, 11), (1210, 21, 3, 3), (1211, 15, 7, 0), (1212, 12, 7, 6)]
private lemma witBlk4_ok : witBlk4.all checkWit = true := by decide +kernel
private lemma witBlk4_seq : checkSeq 1113 witBlk4 = true := by decide +kernel
private lemma witBlk4_len : witBlk4.length = 100 := by decide

private def witBlk5 : List (ℕ × ℕ × ℕ × ℕ) := [(1213, 12, 8, 15), (1214, 17, 6, 14), (1215, 10, 8, 5), (1216, 8, 7, 16), (1217, 6, 8, 10), (1218, 12, 8, 1), (1219, 9, 7, 10), (1220, 7, 8, 10), (1221, 11, 7, 15), (1222, 24, 2, 11), (1223, 18, 6, 16), (1224, 20, 5, 6), (1225, 9, 7, 13), (1226, 13, 8, 1), (1227, 6, 8, 2), (1228, 21, 3, 8), (1229, 6, 8, 12), (1230, 7, 8, 2), (1231, 16, 7, 4), (1232, 7, 8, 12), (1233, 9, 8, 0), (1234, 12, 6, 12), (1235, 15, 8, 6), (1236, 8, 8, 10), (1237, 12, 8, 11), (1238, 13, 7, 5), (1239, 6, 8, 8), (1240, 12, 7, 7), (1241, 15, 7, 8), (1242, 7, 8, 8), (1243, 16, 7, 12), (1244, 10, 8, 0), (1245, 9, 8, 4), (1246, 8, 8, 2), (1247, 14, 7, 6), (1248, 8, 8, 12), (1249, 16, 8, 9), (1250, 17, 7, 8), (1251, 11, 7, 10), (1252, 12, 7, 11), (1253, 14, 8, 1), (1254, 15, 6, 4), (1255, 9, 7, 16), (1256, 10, 8, 4), (1257, 6, 8, 7), (1258, 8, 8, 8), (1259, 15, 8, 14), (1260, 7, 8, 7), (1261, 22, 3, 6), (1262, 15, 7, 2), (1263, 13, 8, 17), (1264, 12, 7, 15), (1265, 11, 8, 0), (1266, 10, 7, 16), (1267, 21, 5, 17), (1268, 17, 8, 14), (1269, 14, 6, 12), (1270, 16, 6, 1), (1271, 6, 8, 13), (1272, 13, 7, 15), (1273, 22, 3, 3), (1274, 7, 8, 13), (1275, 6, 9, 2), (1276, 8, 8, 7), (1277, 11, 8, 4), (1278, 7, 9, 2), (1279, 12, 8, 5), (1280, 19, 5, 1), (1281, 18, 7, 9), (1282, 24, 3, 3), (1283, 13, 8, 16), (1284, 19, 4, 11), (1285, 9, 8, 2), (1286, 10, 8, 10), (1287, 6, 9, 3), (1288, 38, 0, 15), (1289, 20, 4, 3), (1290, 7, 9, 3), (1291, 21, 5, 5), (1292, 20, 5, 8), (1293, 18, 6, 11), (1294, 8, 9, 2), (1295, 6, 9, 4), (1296, 10, 8, 2), (1297, 9, 8, 8), (1298, 7, 9, 4), (1299, 6, 9, 5), (1300, 12, 7, 13), (1301, 6, 9, 1), (1302, 7, 9, 5), (1303, 21, 5, 13), (1304, 7, 9, 1), (1305, 15, 8, 15), (1306, 8, 9, 3), (1307, 11, 8, 10), (1308, 10, 8, 8), (1309, 16, 8, 15), (1310, 14, 8, 16), (1311, 6, 9, 7), (1312, 21, 5, 0)]
private lemma witBlk5_ok : witBlk5.all checkWit = true := by decide +kernel
private lemma witBlk5_seq : checkSeq 1213 witBlk5 = true := by decide +kernel
private lemma witBlk5_len : witBlk5.length = 100 := by decide

private def witBlk6 : List (ℕ × ℕ × ℕ × ℕ) := [(1313, 17, 7, 6), (1314, 7, 9, 7), (1315, 9, 8, 7), (1316, 13, 8, 0), (1317, 11, 8, 2), (1318, 8, 9, 5), (1319, 11, 8, 12), (1320, 8, 9, 1), (1321, 16, 9, 0), (1322, 15, 7, 5), (1323, 18, 6, 17), (1324, 30, 3, 4), (1325, 20, 5, 1), (1326, 10, 8, 7), (1327, 27, 3, 0), (1328, 13, 8, 4), (1329, 9, 8, 13), (1330, 8, 9, 7), (1331, 17, 7, 5), (1332, 15, 7, 7), (1333, 9, 9, 2), (1334, 19, 6, 2), (1335, 14, 7, 13), (1336, 16, 7, 7), (1337, 13, 9, 6), (1338, 13, 7, 16), (1339, 16, 9, 10), (1340, 10, 8, 13), (1341, 17, 7, 7), (1342, 21, 4, 11), (1343, 14, 8, 0), (1344, 10, 9, 2), (1345, 9, 9, 3), (1346, 23, 5, 3), (1347, 11, 8, 7), (1348, 16, 7, 11), (1349, 19, 7, 0), (1350, 12, 8, 10), (1351, 16, 8, 17), (1352, 20, 9, 8), (1353, 9, 9, 4), (1354, 22, 5, 5), (1355, 14, 8, 4), (1356, 10, 9, 3), (1357, 9, 9, 5), (1358, 13, 8, 10), (1359, 9, 9, 1), (1360, 12, 8, 2), (1361, 11, 8, 13), (1362, 12, 8, 12), (1363, 21, 6, 11), (1364, 10, 9, 4), (1365, 6, 9, 12), (1366, 21, 5, 9), (1367, 6, 10, 0), (1368, 7, 9, 12), (1369, 9, 9, 7), (1370, 7, 10, 0), (1371, 15, 8, 5), (1372, 12, 8, 8), (1373, 18, 9, 9), (1374, 20, 6, 9), (1375, 16, 8, 5), (1376, 10, 9, 14), (1377, 6, 10, 1), (1378, 21, 9, 13), (1379, 19, 7, 8), (1380, 7, 10, 1), (1381, 21, 6, 3), (1382, 18, 6, 15), (1383, 19, 8, 9), (1384, 8, 9, 12), (1385, 11, 9, 4), (1386, 8, 10, 0), (1387, 21, 6, 9), (1388, 14, 9, 11), (1389, 11, 9, 5), (1390, 12, 8, 7), (1391, 11, 9, 1), (1392, 15, 7, 13), (1393, 21, 6, 17), (1394, 19, 6, 15), (1395, 14, 8, 2), (1396, 8, 10, 1), (1397, 11, 9, 14), (1398, 13, 8, 7), (1399, 30, 2, 14), (1400, 7, 10, 4), (1401, 6, 9, 16), (1402, 29, 7, 1), (1403, 19, 9, 15), (1404, 7, 9, 16), (1405, 22, 4, 11), (1406, 26, 4, 0), (1407, 14, 8, 8), (1408, 12, 9, 2), (1409, 15, 9, 17), (1410, 20, 7, 4), (1411, 30, 3, 0), (1412, 13, 8, 13)]
private lemma witBlk6_ok : witBlk6.all checkWit = true := by decide +kernel
private lemma witBlk6_seq : checkSeq 1313 witBlk6 = true := by decide +kernel
private lemma witBlk6_len : witBlk6.length = 100 := by decide

private def witBlk7 : List (ℕ × ℕ × ℕ × ℕ) := [(1413, 16, 9, 17), (1414, 22, 7, 9), (1415, 18, 10, 3), (1416, 8, 10, 4), (1417, 21, 8, 3), (1418, 17, 9, 17), (1419, 6, 10, 6), (1420, 8, 9, 16), (1421, 15, 9, 6), (1422, 7, 10, 6), (1423, 9, 9, 12), (1424, 20, 7, 8), (1425, 9, 10, 0), (1426, 16, 7, 16), (1427, 19, 10, 3), (1428, 12, 9, 4), (1429, 9, 10, 8), (1430, 17, 9, 6), (1431, 17, 7, 16), (1432, 12, 9, 5), (1433, 28, 4, 17), (1434, 10, 9, 12), (1435, 9, 10, 1), (1436, 10, 10, 0), (1437, 13, 10, 9), (1438, 8, 10, 6), (1439, 14, 8, 13), (1440, 8, 10, 11), (1441, 21, 8, 9), (1442, 13, 9, 1), (1443, 14, 9, 2), (1444, 12, 9, 7), (1445, 15, 9, 11), (1446, 8, 10, 12), (1447, 24, 7, 3), (1448, 13, 9, 14), (1449, 16, 9, 11), (1450, 21, 6, 4), (1451, 17, 8, 10), (1452, 13, 9, 7), (1453, 24, 6, 3), (1454, 15, 8, 12), (1455, 9, 10, 4), (1456, 16, 8, 2), (1457, 11, 10, 0), (1458, 16, 8, 12), (1459, 9, 9, 16), (1460, 19, 7, 5), (1461, 11, 10, 8), (1462, 21, 6, 1), (1463, 14, 9, 4), (1464, 14, 10, 9), (1465, 24, 6, 17), (1466, 10, 10, 4), (1467, 6, 10, 10), (1468, 16, 8, 8), (1469, 14, 9, 1), (1470, 7, 10, 10), (1471, 27, 5, 0), (1472, 20, 10, 3), (1473, 17, 8, 8), (1474, 27, 6, 13), (1475, 14, 9, 14), (1476, 30, 6, 7), (1477, 9, 10, 6), (1478, 28, 5, 7), (1479, 9, 10, 11), (1480, 22, 8, 3), (1481, 46, 0, 2), (1482, 15, 8, 7), (1483, 34, 4, 15), (1484, 35, 5, 12), (1485, 9, 10, 12), (1486, 8, 10, 10), (1487, 11, 10, 4), (1488, 10, 10, 6), (1489, 12, 10, 16), (1490, 10, 10, 11), (1491, 11, 9, 16), (1492, 32, 3, 8), (1493, 18, 8, 16), (1494, 10, 10, 17), (1495, 24, 7, 4), (1496, 10, 10, 12), (1497, 13, 10, 16), (1498, 12, 9, 12), (1499, 28, 5, 14), (1500, 12, 10, 0), (1501, 21, 8, 15), (1502, 23, 7, 8), (1503, 24, 8, 6), (1504, 12, 10, 8), (1505, 17, 8, 13), (1506, 13, 9, 12), (1507, 24, 7, 12), (1508, 13, 10, 0), (1509, 11, 10, 6), (1510, 12, 10, 1), (1511, 11, 10, 11), (1512, 13, 10, 8)]
private lemma witBlk7_ok : witBlk7.all checkWit = true := by decide +kernel
private lemma witBlk7_seq : checkSeq 1413 witBlk7 = true := by decide +kernel
private lemma witBlk7_len : witBlk7.length = 100 := by decide

private def witBlk8 : List (ℕ × ℕ × ℕ × ℕ) := [(1513, 21, 9, 0), (1514, 26, 5, 11), (1515, 11, 10, 17), (1516, 16, 9, 3), (1517, 11, 10, 12), (1518, 13, 10, 1), (1519, 22, 6, 0), (1520, 15, 9, 4), (1521, 15, 10, 9), (1522, 21, 6, 12), (1523, 23, 7, 2), (1524, 14, 10, 16), (1525, 9, 10, 10), (1526, 15, 9, 1), (1527, 6, 11, 2), (1528, 16, 9, 5), (1529, 17, 9, 4), (1530, 7, 11, 2), (1531, 16, 10, 13), (1532, 15, 9, 14), (1533, 14, 9, 12), (1534, 12, 9, 16), (1535, 14, 10, 0), (1536, 10, 10, 10), (1537, 27, 9, 13), (1538, 13, 10, 4), (1539, 14, 10, 8), (1540, 16, 9, 7), (1541, 17, 9, 14), (1542, 13, 9, 16), (1543, 21, 8, 17), (1544, 28, 7, 14), (1545, 14, 10, 1), (1546, 8, 11, 2), (1547, 14, 11, 4), (1548, 18, 7, 16), (1549, 22, 6, 8), (1550, 19, 8, 4), (1551, 23, 6, 8), (1552, 12, 10, 6), (1553, 14, 11, 7), (1554, 12, 10, 11), (1555, 27, 5, 4), (1556, 25, 6, 14), (1557, 11, 10, 10), (1558, 12, 10, 17), (1559, 19, 9, 6), (1560, 12, 10, 12), (1561, 16, 11, 6), (1562, 13, 10, 11), (1563, 21, 8, 16), (1564, 22, 8, 15), (1565, 14, 10, 4), (1566, 13, 10, 17), (1567, 21, 8, 5), (1568, 13, 10, 12), (1569, 6, 11, 5), (1570, 38, 4, 1), (1571, 18, 9, 11), (1572, 7, 11, 5), (1573, 24, 8, 15), (1574, 20, 10, 5), (1575, 20, 7, 13), (1576, 22, 9, 0), (1577, 42, 2, 0), (1578, 18, 8, 2), (1579, 32, 6, 13), (1580, 18, 8, 12), (1581, 15, 10, 16), (1582, 21, 7, 10), (1583, 18, 11, 1), (1584, 26, 5, 16), (1585, 9, 11, 2), (1586, 25, 8, 6), (1587, 14, 10, 6), (1588, 8, 11, 5), (1589, 14, 10, 11), (1590, 15, 9, 12), (1591, 22, 7, 7), (1592, 15, 10, 0), (1593, 14, 10, 17), (1594, 8, 11, 11), (1595, 14, 10, 12), (1596, 10, 11, 2), (1597, 24, 8, 11), (1598, 25, 9, 9), (1599, 17, 9, 12), (1600, 12, 10, 10), (1601, 17, 10, 0), (1602, 15, 10, 1), (1603, 22, 7, 11), (1604, 15, 11, 4), (1605, 9, 11, 10), (1606, 16, 10, 1), (1607, 25, 6, 15), (1608, 13, 10, 10), (1609, 27, 6, 4), (1610, 15, 11, 7), (1611, 17, 10, 1), (1612, 24, 7, 11)]
private lemma witBlk8_ok : witBlk8.all checkWit = true := by decide +kernel
private lemma witBlk8_seq : checkSeq 1513 witBlk8 = true := by decide +kernel
private lemma witBlk8_len : witBlk8.length = 100 := by decide

private def witBlk9 : List (ℕ × ℕ × ℕ × ℕ) := [(1613, 17, 11, 4), (1614, 16, 11, 7), (1615, 22, 7, 15), (1616, 10, 11, 10), (1617, 11, 11, 2), (1618, 21, 7, 16), (1619, 17, 11, 7), (1620, 19, 8, 7), (1621, 27, 6, 1), (1622, 15, 10, 4), (1623, 18, 11, 8), (1624, 24, 7, 15), (1625, 18, 11, 9), (1626, 15, 9, 16), (1627, 9, 11, 5), (1628, 20, 9, 11), (1629, 28, 6, 1), (1630, 16, 9, 16), (1631, 17, 10, 4), (1632, 23, 8, 5), (1633, 9, 11, 11), (1634, 19, 8, 13), (1635, 9, 11, 13), (1636, 29, 5, 4), (1637, 11, 11, 10), (1638, 10, 11, 5), (1639, 24, 8, 5), (1640, 20, 11, 1), (1641, 21, 9, 11), (1642, 32, 9, 13), (1643, 26, 10, 3), (1644, 10, 11, 11), (1645, 9, 11, 14), (1646, 10, 11, 13), (1647, 18, 10, 9), (1648, 16, 10, 6), (1649, 35, 4, 3), (1650, 15, 10, 17), (1651, 21, 10, 7), (1652, 15, 10, 12), (1653, 17, 10, 6), (1654, 16, 10, 17), (1655, 17, 10, 11), (1656, 10, 11, 14), (1657, 21, 11, 0), (1658, 18, 9, 14), (1659, 11, 11, 5), (1660, 12, 11, 2), (1661, 17, 10, 12), (1662, 18, 9, 7), (1663, 29, 7, 4), (1664, 19, 9, 1), (1665, 9, 11, 16), (1666, 29, 5, 16), (1667, 11, 11, 13), (1668, 12, 11, 17), (1669, 30, 5, 16), (1670, 19, 9, 14), (1671, 18, 11, 15), (1672, 27, 9, 0), (1673, 23, 8, 4), (1674, 19, 9, 7), (1675, 29, 7, 12), (1676, 10, 11, 16), (1677, 11, 11, 14), (1678, 21, 8, 7), (1679, 20, 8, 13), (1680, 12, 11, 10), (1681, 22, 7, 16), (1682, 20, 11, 9), (1683, 18, 11, 6), (1684, 27, 8, 11), (1685, 28, 7, 5), (1686, 25, 9, 10), (1687, 27, 7, 7), (1688, 13, 11, 10), (1689, 15, 12, 1), (1690, 22, 10, 14), (1691, 31, 8, 6), (1692, 15, 10, 10), (1693, 16, 12, 1), (1694, 41, 4, 6), (1695, 14, 11, 2), (1696, 16, 10, 10), (1697, 11, 11, 16), (1698, 17, 12, 1), (1699, 24, 10, 14), (1700, 37, 5, 14), (1701, 17, 10, 10), (1702, 12, 11, 5), (1703, 14, 11, 17), (1704, 20, 10, 9), (1705, 9, 12, 3), (1706, 23, 9, 11), (1707, 18, 10, 16), (1708, 12, 11, 11), (1709, 20, 9, 1), (1710, 12, 11, 13), (1711, 22, 8, 2), (1712, 31, 6, 15)]
private lemma witBlk9_ok : witBlk9.all checkWit = true := by decide +kernel
private lemma witBlk9_seq : checkSeq 1613 witBlk9 = true := by decide +kernel
private lemma witBlk9_len : witBlk9.length = 100 := by decide

private def witBlk10 : List (ℕ × ℕ × ℕ × ℕ) := [(1713, 19, 11, 12), (1714, 22, 10, 7), (1715, 14, 11, 10), (1716, 10, 12, 3), (1717, 21, 10, 9), (1718, 13, 11, 13), (1719, 19, 10, 16), (1720, 12, 11, 14), (1721, 26, 8, 16), (1722, 18, 10, 8), (1723, 21, 10, 13), (1724, 35, 7, 14), (1725, 18, 12, 5), (1726, 8, 12, 6), (1727, 43, 4, 6), (1728, 12, 12, 4), (1729, 24, 11, 0), (1730, 18, 11, 4), (1731, 34, 9, 9), (1732, 21, 9, 7), (1733, 26, 10, 2), (1734, 19, 10, 8), (1735, 38, 4, 11), (1736, 13, 12, 4), (1737, 11, 12, 3), (1738, 33, 6, 0), (1739, 35, 6, 2), (1740, 12, 11, 16), (1741, 21, 11, 15), (1742, 19, 11, 4), (1743, 14, 11, 11), (1744, 30, 8, 15), (1745, 14, 11, 13), (1746, 22, 10, 15), (1747, 9, 12, 12), (1748, 13, 11, 16), (1749, 16, 12, 7), (1750, 24, 8, 7), (1751, 15, 12, 8), (1752, 15, 11, 2), (1753, 21, 11, 6), (1754, 17, 12, 7), (1755, 14, 11, 14), (1756, 16, 11, 2), (1757, 23, 8, 13), (1758, 10, 12, 12), (1759, 22, 9, 2), (1760, 15, 11, 17), (1761, 17, 11, 2), (1762, 29, 6, 12), (1763, 14, 12, 4), (1764, 16, 11, 17), (1765, 9, 12, 6), (1766, 23, 12, 11), (1767, 19, 12, 2), (1768, 24, 9, 2), (1769, 17, 11, 17), (1770, 18, 10, 6), (1771, 21, 11, 12), (1772, 15, 11, 10), (1773, 18, 12, 0), (1774, 30, 9, 10), (1775, 14, 11, 16), (1776, 10, 12, 6), (1777, 21, 10, 16), (1778, 18, 10, 12), (1779, 11, 12, 12), (1780, 12, 12, 3), (1781, 17, 11, 10), (1782, 19, 10, 6), (1783, 16, 12, 14), (1784, 19, 10, 11), (1785, 19, 12, 0), (1786, 21, 9, 12), (1787, 15, 12, 17), (1788, 13, 12, 3), (1789, 24, 10, 9), (1790, 19, 10, 12), (1791, 16, 12, 17), (1792, 12, 13, 1), (1793, 20, 11, 7), (1794, 15, 11, 5), (1795, 21, 12, 5), (1796, 17, 12, 17), (1797, 11, 12, 6), (1798, 16, 11, 5), (1799, 14, 13, 0), (1800, 13, 13, 1), (1801, 34, 9, 0), (1802, 15, 11, 13), (1803, 17, 11, 5), (1804, 16, 11, 11), (1805, 20, 10, 4), (1806, 16, 11, 13), (1807, 21, 12, 9), (1808, 25, 11, 1), (1809, 17, 11, 11), (1810, 8, 13, 5), (1811, 17, 11, 13), (1812, 15, 11, 14)]
private lemma witBlk10_ok : witBlk10.all checkWit = true := by decide +kernel
private lemma witBlk10_seq : checkSeq 1713 witBlk10 = true := by decide +kernel
private lemma witBlk10_len : witBlk10.length = 100 := by decide

private def witBlk11 : List (ℕ × ℕ × ℕ × ℕ) := [(1813, 24, 11, 15), (1814, 20, 12, 15), (1815, 14, 12, 3), (1816, 16, 11, 14), (1817, 28, 8, 12), (1818, 18, 10, 10), (1819, 9, 13, 3), (1820, 15, 12, 4), (1821, 17, 11, 14), (1822, 12, 12, 12), (1823, 19, 12, 13), (1824, 16, 12, 4), (1825, 21, 12, 2), (1826, 25, 11, 3), (1827, 14, 13, 1), (1828, 29, 7, 13), (1829, 17, 12, 4), (1830, 10, 13, 3), (1831, 30, 7, 13), (1832, 15, 11, 16), (1833, 18, 12, 10), (1834, 22, 11, 12), (1835, 20, 10, 12), (1836, 16, 11, 16), (1837, 21, 12, 16), (1838, 20, 13, 4), (1839, 11, 13, 8), (1840, 8, 13, 9), (1841, 17, 11, 16), (1842, 21, 10, 11), (1843, 9, 13, 7), (1844, 42, 5, 8), (1845, 19, 12, 10), (1846, 21, 10, 17), (1847, 25, 8, 13), (1848, 13, 12, 6), (1849, 9, 13, 5), (1850, 25, 11, 9), (1851, 11, 13, 3), (1852, 27, 11, 8), (1853, 23, 10, 0), (1854, 10, 13, 7), (1855, 22, 10, 8), (1856, 15, 13, 0), (1857, 14, 12, 12), (1858, 8, 13, 13), (1859, 17, 13, 14), (1860, 10, 13, 5), (1861, 16, 13, 2), (1862, 25, 13, 11), (1863, 22, 11, 4), (1864, 24, 10, 8), (1865, 17, 13, 0), (1866, 17, 13, 2), (1867, 24, 12, 5), (1868, 20, 12, 13), (1869, 22, 11, 7), (1870, 22, 12, 9), (1871, 18, 12, 7), (1872, 15, 12, 3), (1873, 9, 14, 0), (1874, 26, 9, 4), (1875, 11, 13, 7), (1876, 16, 12, 3), (1877, 18, 12, 8), (1878, 18, 11, 2), (1879, 9, 13, 9), (1880, 26, 9, 1), (1881, 11, 13, 5), (1882, 12, 13, 8), (1883, 14, 13, 15), (1884, 10, 14, 0), (1885, 21, 12, 1), (1886, 18, 11, 17), (1887, 23, 9, 16), (1888, 16, 13, 1), (1889, 19, 12, 8), (1890, 10, 13, 9), (1891, 27, 9, 7), (1892, 23, 12, 15), (1893, 17, 13, 1), (1894, 12, 13, 3), (1895, 28, 9, 14), (1896, 25, 11, 15), (1897, 9, 13, 13), (1898, 18, 11, 10), (1899, 24, 12, 15), (1900, 22, 12, 16), (1901, 31, 9, 11), (1902, 13, 13, 3), (1903, 21, 12, 10), (1904, 39, 6, 14), (1905, 11, 14, 0), (1906, 22, 12, 0), (1907, 23, 10, 11), (1908, 10, 13, 13), (1909, 22, 10, 17), (1910, 19, 11, 10), (1911, 11, 13, 9), (1912, 24, 10, 6)]
private lemma witBlk11_ok : witBlk11.all checkWit = true := by decide +kernel
private lemma witBlk11_seq : checkSeq 1813 witBlk11 = true := by decide +kernel
private lemma witBlk11_len : witBlk11.length = 100 := by decide

private def witBlk12 : List (ℕ × ℕ × ℕ × ℕ) := [(1913, 18, 12, 17), (1914, 15, 12, 12), (1915, 24, 12, 0), (1916, 23, 13, 4), (1917, 14, 13, 8), (1918, 12, 13, 7), (1919, 14, 14, 2), (1920, 18, 11, 5), (1921, 21, 13, 16), (1922, 28, 13, 10), (1923, 17, 12, 12), (1924, 12, 13, 5), (1925, 19, 12, 17), (1926, 13, 13, 7), (1927, 47, 2, 11), (1928, 18, 11, 13), (1929, 11, 13, 13), (1930, 27, 11, 12), (1931, 26, 13, 6), (1932, 13, 13, 5), (1933, 29, 11, 8), (1934, 20, 12, 8), (1935, 19, 13, 17), (1936, 16, 12, 6), (1937, 42, 5, 10), (1938, 18, 11, 14), (1939, 9, 14, 7), (1940, 15, 13, 15), (1941, 17, 12, 6), (1942, 32, 8, 7), (1943, 20, 11, 17), (1944, 16, 13, 15), (1945, 27, 9, 12), (1946, 18, 12, 4), (1947, 18, 13, 12), (1948, 12, 14, 0), (1949, 17, 13, 15), (1950, 10, 14, 7), (1951, 22, 10, 10), (1952, 31, 8, 13), (1953, 9, 14, 4), (1954, 12, 13, 9), (1955, 20, 11, 10), (1956, 13, 14, 0), (1957, 24, 12, 1), (1958, 18, 11, 16), (1959, 14, 13, 5), (1960, 24, 10, 10), (1961, 25, 11, 7), (1962, 13, 13, 9), (1963, 29, 10, 13), (1964, 10, 14, 4), (1965, 26, 12, 9), (1966, 22, 12, 10), (1967, 28, 11, 4), (1968, 21, 11, 10), (1969, 40, 6, 4), (1970, 19, 11, 16), (1971, 11, 14, 7), (1972, 12, 13, 13), (1973, 25, 10, 4), (1974, 15, 13, 8), (1975, 21, 12, 14), (1976, 15, 14, 2), (1977, 20, 11, 5), (1978, 16, 13, 8), (1979, 26, 14, 8), (1980, 13, 13, 13), (1981, 27, 9, 16), (1982, 18, 13, 0), (1983, 14, 14, 0), (1984, 16, 14, 9), (1985, 11, 14, 4), (1986, 15, 13, 3), (1987, 32, 10, 13), (1988, 19, 13, 14), (1989, 14, 13, 9), (1990, 16, 13, 3), (1991, 42, 6, 15), (1992, 25, 12, 16), (1993, 21, 13, 17), (1994, 19, 13, 0), (1995, 17, 13, 3), (1996, 21, 11, 11), (1997, 25, 10, 11), (1998, 18, 12, 3), (1999, 27, 10, 6), (2000, 15, 14, 10), (2001, 25, 10, 17), (2002, 27, 12, 0), (2003, 18, 14, 1), (2004, 16, 14, 10), (2005, 27, 10, 17), (2006, 23, 12, 7), (2007, 14, 13, 13), (2008, 21, 11, 14), (2009, 17, 14, 10), (2010, 15, 13, 7), (2011, 22, 11, 2), (2012, 18, 14, 3)]
private lemma witBlk12_ok : witBlk12.all checkWit = true := by decide +kernel
private lemma witBlk12_seq : checkSeq 1913 witBlk12 = true := by decide +kernel
private lemma witBlk12_len : witBlk12.length = 100 := by decide

private def witBlk13 : List (ℕ × ℕ × ℕ × ℕ) := [(2013, 23, 11, 2), (2014, 12, 14, 7), (2015, 19, 14, 1), (2016, 15, 13, 5), (2017, 9, 14, 14), (2018, 28, 13, 4), (2019, 17, 13, 7), (2020, 12, 14, 11), (2021, 23, 11, 17), (2022, 13, 14, 7), (2023, 33, 11, 15), (2024, 15, 14, 12), (2025, 17, 13, 5), (2026, 29, 9, 12), (2027, 41, 7, 6), (2028, 10, 14, 14), (2029, 30, 9, 12), (2030, 18, 14, 5), (2031, 22, 11, 10), (2032, 29, 10, 8), (2033, 17, 14, 12), (2034, 36, 11, 3), (2035, 29, 12, 5), (2036, 13, 14, 4), (2037, 11, 14, 17), (2038, 22, 12, 14), (2039, 20, 13, 0), (2040, 15, 14, 0), (2041, 30, 10, 1), (2042, 19, 14, 5), (2043, 25, 10, 10), (2044, 16, 14, 0), (2045, 19, 14, 6), (2046, 15, 13, 9), (2047, 24, 12, 14), (2048, 23, 12, 17), (2049, 11, 14, 14), (2050, 12, 14, 15), (2051, 37, 10, 15), (2052, 19, 12, 12), (2053, 21, 13, 2), (2054, 35, 13, 11), (2055, 14, 14, 11), (2056, 22, 13, 17), (2057, 42, 7, 5), (2058, 12, 15, 0), (2059, 22, 11, 11), (2060, 20, 14, 1), (2061, 22, 11, 13), (2062, 24, 11, 5), (2063, 14, 14, 4), (2064, 10, 15, 3), (2065, 24, 13, 17), (2066, 13, 15, 0), (2067, 18, 14, 16), (2068, 16, 13, 13), (2069, 20, 14, 3), (2070, 19, 12, 6), (2071, 22, 11, 14), (2072, 23, 15, 1), (2073, 17, 13, 13), (2074, 33, 10, 8), (2075, 35, 9, 14), (2076, 25, 13, 16), (2077, 29, 12, 16), (2078, 19, 13, 15), (2079, 19, 14, 16), (2080, 12, 14, 17), (2081, 23, 12, 4), (2082, 20, 15, 4), (2083, 29, 12, 0), (2084, 37, 9, 4), (2085, 11, 15, 3), (2086, 29, 10, 17), (2087, 20, 14, 5), (2088, 13, 14, 17), (2089, 24, 13, 12), (2090, 20, 14, 6), (2091, 22, 11, 16), (2092, 12, 14, 14), (2093, 14, 15, 0), (2094, 12, 15, 10), (2095, 9, 15, 5), (2096, 25, 12, 7), (2097, 20, 12, 12), (2098, 22, 15, 6), (2099, 26, 12, 7), (2100, 13, 14, 14), (2101, 32, 12, 16), (2102, 13, 15, 10), (2103, 21, 14, 6), (2104, 32, 10, 6), (2105, 19, 15, 2), (2106, 10, 15, 5), (2107, 24, 15, 6), (2108, 28, 12, 7), (2109, 22, 13, 14), (2110, 16, 14, 7), (2111, 23, 13, 14), (2112, 15, 14, 11)]
private lemma witBlk13_ok : witBlk13.all checkWit = true := by decide +kernel
private lemma witBlk13_seq : checkSeq 2013 witBlk13 = true := by decide +kernel
private lemma witBlk13_len : witBlk13.length = 100 := by decide

private def witBlk14 : List (ℕ × ℕ × ℕ × ℕ) := [(2113, 34, 12, 2), (2114, 19, 14, 2), (2115, 14, 14, 17), (2116, 16, 14, 11), (2117, 23, 13, 0), (2118, 19, 14, 9), (2119, 33, 12, 16), (2120, 15, 14, 4), (2121, 17, 14, 11), (2122, 33, 10, 6), (2123, 20, 13, 15), (2124, 16, 14, 4), (2125, 24, 13, 2), (2126, 18, 14, 10), (2127, 11, 15, 5), (2128, 12, 15, 3), (2129, 14, 15, 10), (2130, 12, 15, 14), (2131, 22, 12, 3), (2132, 41, 9, 17), (2133, 19, 15, 8), (2134, 27, 12, 14), (2135, 28, 11, 10), (2136, 13, 15, 3), (2137, 21, 14, 16), (2138, 13, 15, 14), (2139, 9, 15, 16), (2140, 24, 12, 3), (2141, 18, 15, 7), (2142, 15, 14, 15), (2143, 9, 16, 0), (2144, 39, 9, 11), (2145, 22, 14, 3), (2146, 16, 14, 15), (2147, 23, 14, 3), (2148, 19, 13, 7), (2149, 27, 11, 5), (2150, 10, 15, 16), (2151, 17, 14, 15), (2152, 24, 13, 1), (2153, 19, 15, 7), (2154, 10, 16, 0), (2155, 27, 11, 11), (2156, 26, 11, 13), (2157, 20, 13, 8), (2158, 22, 15, 4), (2159, 17, 15, 0), (2160, 12, 16, 2), (2161, 29, 13, 16), (2162, 19, 14, 12), (2163, 14, 15, 3), (2164, 30, 13, 16), (2165, 14, 15, 14), (2166, 18, 14, 0), (2167, 24, 15, 4), (2168, 13, 16, 2), (2169, 20, 13, 3), (2170, 12, 15, 5), (2171, 11, 15, 16), (2172, 15, 14, 17), (2173, 22, 12, 12), (2174, 26, 12, 4), (2175, 11, 16, 0), (2176, 16, 14, 17), (2177, 18, 15, 15), (2178, 13, 15, 5), (2179, 38, 9, 12), (2180, 41, 11, 1), (2181, 17, 14, 17), (2182, 21, 13, 3), (2183, 20, 14, 10), (2184, 15, 14, 14), (2185, 9, 16, 4), (2186, 15, 15, 10), (2187, 27, 11, 16), (2188, 16, 14, 14), (2189, 19, 15, 15), (2190, 16, 15, 10), (2191, 21, 15, 8), (2192, 18, 15, 13), (2193, 17, 14, 14), (2194, 27, 15, 6), (2195, 14, 16, 2), (2196, 10, 16, 4), (2197, 40, 8, 7), (2198, 19, 15, 17), (2199, 20, 13, 5), (2200, 12, 16, 5), (2201, 23, 13, 15), (2202, 19, 13, 13), (2203, 33, 13, 16), (2204, 19, 15, 13), (2205, 14, 15, 5), (2206, 21, 13, 7), (2207, 20, 14, 12), (2208, 13, 16, 5), (2209, 24, 14, 16), (2210, 18, 15, 12), (2211, 21, 15, 7), (2212, 12, 16, 3)]
private lemma witBlk14_ok : witBlk14.all checkWit = true := by decide +kernel
private lemma witBlk14_seq : checkSeq 2113 witBlk14 = true := by decide +kernel
private lemma witBlk14_len : witBlk14.length = 100 := by decide

private def witBlk15 : List (ℕ × ℕ × ℕ × ℕ) := [(2213, 28, 13, 14), (2214, 12, 15, 16), (2215, 29, 12, 14), (2216, 31, 11, 17), (2217, 11, 16, 4), (2218, 12, 16, 0), (2219, 28, 13, 0), (2220, 13, 16, 3), (2221, 45, 7, 7), (2222, 13, 15, 16), (2223, 20, 14, 0), (2224, 16, 15, 3), (2225, 37, 14, 13), (2226, 13, 16, 0), (2227, 27, 12, 3), (2228, 23, 15, 2), (2229, 17, 15, 3), (2230, 29, 11, 5), (2231, 17, 15, 14), (2232, 18, 14, 7), (2233, 22, 13, 8), (2234, 20, 15, 15), (2235, 14, 16, 5), (2236, 21, 14, 0), (2237, 23, 14, 2), (2238, 18, 14, 11), (2239, 22, 14, 9), (2240, 26, 14, 3), (2241, 23, 14, 9), (2242, 21, 13, 9), (2243, 20, 15, 17), (2244, 19, 14, 7), (2245, 22, 13, 3), (2246, 18, 14, 4), (2247, 14, 16, 3), (2248, 22, 15, 9), (2249, 14, 15, 16), (2250, 19, 14, 11), (2251, 30, 11, 14), (2252, 15, 16, 2), (2253, 14, 16, 0), (2254, 22, 15, 8), (2255, 25, 14, 5), (2256, 16, 16, 2), (2257, 24, 15, 9), (2258, 19, 14, 4), (2259, 19, 16, 1), (2260, 12, 16, 4), (2261, 17, 16, 2), (2262, 15, 15, 5), (2263, 24, 15, 8), (2264, 35, 15, 11), (2265, 14, 16, 7), (2266, 16, 15, 5), (2267, 18, 16, 8), (2268, 13, 16, 4), (2269, 22, 13, 7), (2270, 28, 14, 6), (2271, 17, 15, 5), (2272, 32, 11, 14), (2273, 44, 12, 11), (2274, 15, 16, 12), (2275, 22, 13, 5), (2276, 18, 15, 0), (2277, 23, 13, 5), (2278, 16, 16, 12), (2279, 19, 16, 8), (2280, 19, 14, 15), (2281, 32, 13, 12), (2282, 41, 13, 10), (2283, 17, 16, 12), (2284, 24, 13, 5), (2285, 23, 14, 12), (2286, 26, 12, 6), (2287, 27, 12, 6), (2288, 19, 15, 0), (2289, 20, 14, 7), (2290, 12, 16, 10), (2291, 25, 13, 15), (2292, 15, 16, 5), (2293, 29, 13, 2), (2294, 26, 13, 15), (2295, 14, 16, 4), (2296, 16, 16, 5), (2297, 49, 3, 16), (2298, 13, 16, 10), (2299, 22, 14, 0), (2300, 41, 13, 6), (2301, 17, 16, 5), (2302, 21, 14, 7), (2303, 20, 14, 4), (2304, 15, 16, 3), (2305, 22, 13, 9), (2306, 15, 15, 16), (2307, 23, 13, 9), (2308, 12, 16, 11), (2309, 37, 12, 7), (2310, 15, 16, 0), (2311, 30, 12, 3), (2312, 18, 15, 10)]
private lemma witBlk15_ok : witBlk15.all checkWit = true := by decide +kernel
private lemma witBlk15_seq : checkSeq 2213 witBlk15 = true := by decide +kernel
private lemma witBlk15_len : witBlk15.length = 100 := by decide

private def witBlk16 : List (ℕ × ℕ × ℕ × ℕ) := [(2313, 17, 16, 3), (2314, 16, 16, 0), (2315, 14, 16, 14), (2316, 13, 16, 11), (2317, 21, 16, 1), (2318, 25, 15, 2), (2319, 17, 16, 0), (2320, 27, 16, 9), (2321, 23, 15, 17), (2322, 15, 16, 7), (2323, 22, 13, 13), (2324, 19, 15, 10), (2325, 14, 16, 10), (2326, 16, 16, 7), (2327, 18, 16, 16), (2328, 24, 15, 17), (2329, 27, 13, 8), (2330, 26, 14, 2), (2331, 17, 16, 7), (2332, 24, 13, 13), (2333, 20, 15, 0), (2334, 24, 15, 13), (2335, 27, 14, 9), (2336, 37, 11, 10), (2337, 21, 16, 8), (2338, 21, 14, 15), (2339, 19, 16, 16), (2340, 25, 15, 9), (2341, 27, 13, 3), (2342, 31, 14, 3), (2343, 14, 16, 11), (2344, 27, 15, 9), (2345, 23, 15, 12), (2346, 18, 15, 3), (2347, 48, 9, 0), (2348, 18, 15, 14), (2349, 26, 15, 8), (2350, 27, 15, 8), (2351, 25, 14, 10), (2352, 15, 16, 4), (2353, 30, 12, 12), (2354, 26, 14, 10), (2355, 20, 14, 17), (2356, 16, 16, 4), (2357, 42, 10, 4), (2358, 12, 16, 17), (2359, 32, 15, 4), (2360, 18, 16, 15), (2361, 17, 16, 4), (2362, 33, 13, 1), (2363, 28, 14, 10), (2364, 26, 13, 7), (2365, 22, 14, 7), (2366, 13, 16, 17), (2367, 20, 14, 14), (2368, 21, 14, 17), (2369, 20, 15, 10), (2370, 20, 17, 0), (2371, 22, 14, 11), (2372, 15, 16, 14), (2373, 23, 14, 11), (2374, 24, 14, 7), (2375, 25, 14, 12), (2376, 16, 16, 14), (2377, 29, 14, 16), (2378, 18, 16, 2), (2379, 22, 14, 4), (2380, 21, 14, 14), (2381, 17, 16, 14), (2382, 15, 16, 10), (2383, 21, 17, 0), (2384, 20, 16, 16), (2385, 33, 14, 6), (2386, 16, 16, 10), (2387, 28, 14, 12), (2388, 18, 15, 5), (2389, 24, 16, 1), (2390, 18, 16, 13), (2391, 17, 16, 10), (2392, 27, 17, 1), (2393, 14, 16, 17), (2394, 26, 14, 0), (2395, 27, 14, 0), (2396, 31, 13, 15), (2397, 21, 16, 16), (2398, 34, 12, 12), (2399, 35, 13, 0), (2400, 15, 16, 11), (2401, 22, 14, 15), (2402, 19, 16, 13), (2403, 20, 15, 3), (2404, 16, 16, 11), (2405, 20, 15, 14), (2406, 27, 15, 15), (2407, 40, 10, 10), (2408, 41, 12, 13), (2409, 17, 16, 11), (2410, 24, 14, 15), (2411, 23, 15, 0), (2412, 19, 16, 12)]
private lemma witBlk16_ok : witBlk16.all checkWit = true := by decide +kernel
private lemma witBlk16_seq : checkSeq 2313 witBlk16 = true := by decide +kernel
private lemma witBlk16_len : witBlk16.length = 100 := by decide

private def witBlk17 : List (ℕ × ℕ × ℕ × ℕ) := [(2413, 30, 13, 8), (2414, 26, 15, 17), (2415, 25, 13, 13), (2416, 21, 15, 3), (2417, 20, 16, 15), (2418, 18, 16, 5), (2419, 27, 13, 13), (2420, 26, 15, 13), (2421, 27, 15, 13), (2422, 29, 13, 3), (2423, 28, 15, 17), (2424, 34, 13, 15), (2425, 29, 15, 9), (2426, 39, 16, 6), (2427, 28, 13, 13), (2428, 30, 15, 9), (2429, 20, 17, 2), (2430, 18, 16, 3), (2431, 22, 14, 17), (2432, 18, 15, 16), (2433, 23, 14, 17), (2434, 30, 15, 8), (2435, 20, 16, 2), (2436, 18, 16, 0), (2437, 47, 8, 8), (2438, 26, 15, 12), (2439, 27, 15, 12), (2440, 24, 14, 17), (2441, 37, 14, 1), (2442, 19, 16, 3), (2443, 22, 14, 14), (2444, 19, 15, 16), (2445, 20, 15, 5), (2446, 22, 17, 0), (2447, 20, 16, 13), (2448, 18, 16, 7), (2449, 30, 13, 7), (2450, 15, 16, 17), (2451, 29, 15, 7), (2452, 24, 14, 14), (2453, 31, 17, 3)]
private lemma witBlk17_ok : witBlk17.all checkWit = true := by decide +kernel
private lemma witBlk17_seq : checkSeq 2413 witBlk17 = true := by decide +kernel
private lemma witBlk17_len : witBlk17.length = 41 := by decide


private lemma cover_wits (n : ℕ) (h1 : 712 < n) (h2 : n ≤ 2453) :
    ∃ w : ℕ × ℕ × ℕ × ℕ, checkWit w = true ∧ w.1 = n :=
  if h0 : n ≤ 812 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk0 713 witBlk0_seq n (by omega) (by rw [witBlk0_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk0_ok w hmem, hwn⟩
  else
  if h1 : n ≤ 912 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk1 813 witBlk1_seq n (by omega) (by rw [witBlk1_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk1_ok w hmem, hwn⟩
  else
  if h2 : n ≤ 1012 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk2 913 witBlk2_seq n (by omega) (by rw [witBlk2_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk2_ok w hmem, hwn⟩
  else
  if h3 : n ≤ 1112 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk3 1013 witBlk3_seq n (by omega) (by rw [witBlk3_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk3_ok w hmem, hwn⟩
  else
  if h4 : n ≤ 1212 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk4 1113 witBlk4_seq n (by omega) (by rw [witBlk4_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk4_ok w hmem, hwn⟩
  else
  if h5 : n ≤ 1312 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk5 1213 witBlk5_seq n (by omega) (by rw [witBlk5_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk5_ok w hmem, hwn⟩
  else
  if h6 : n ≤ 1412 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk6 1313 witBlk6_seq n (by omega) (by rw [witBlk6_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk6_ok w hmem, hwn⟩
  else
  if h7 : n ≤ 1512 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk7 1413 witBlk7_seq n (by omega) (by rw [witBlk7_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk7_ok w hmem, hwn⟩
  else
  if h8 : n ≤ 1612 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk8 1513 witBlk8_seq n (by omega) (by rw [witBlk8_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk8_ok w hmem, hwn⟩
  else
  if h9 : n ≤ 1712 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk9 1613 witBlk9_seq n (by omega) (by rw [witBlk9_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk9_ok w hmem, hwn⟩
  else
  if h10 : n ≤ 1812 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk10 1713 witBlk10_seq n (by omega) (by rw [witBlk10_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk10_ok w hmem, hwn⟩
  else
  if h11 : n ≤ 1912 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk11 1813 witBlk11_seq n (by omega) (by rw [witBlk11_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk11_ok w hmem, hwn⟩
  else
  if h12 : n ≤ 2012 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk12 1913 witBlk12_seq n (by omega) (by rw [witBlk12_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk12_ok w hmem, hwn⟩
  else
  if h13 : n ≤ 2112 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk13 2013 witBlk13_seq n (by omega) (by rw [witBlk13_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk13_ok w hmem, hwn⟩
  else
  if h14 : n ≤ 2212 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk14 2113 witBlk14_seq n (by omega) (by rw [witBlk14_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk14_ok w hmem, hwn⟩
  else
  if h15 : n ≤ 2312 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk15 2213 witBlk15_seq n (by omega) (by rw [witBlk15_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk15_ok w hmem, hwn⟩
  else
  if h16 : n ≤ 2412 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk16 2313 witBlk16_seq n (by omega) (by rw [witBlk16_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk16_ok w hmem, hwn⟩
  else
  if h17 : n ≤ 2453 then
    let ⟨w, hmem, hwn⟩ := checkSeq_cover witBlk17 2413 witBlk17_seq n (by omega) (by rw [witBlk17_len]; omega)
    ⟨w, List.all_eq_true.mp witBlk17_ok w hmem, hwn⟩
  else
    by omega

theorem OMA.solution : OMA.R_oeis_a236573_R2.H1 := by
  intro n h1 h2
  obtain ⟨w, hok, hwn⟩ := cover_wits n h1 h2
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hpi, hmc⟩, hmo⟩, hmpos⟩, hmltn⟩, hplt⟩, heq⟩, hqP⟩
  have hgp_mem : goodPs.getD w.2.1 (0, 0) ∈ goodPs := by
    rw [List.getD_eq_getElem _ _ hpi]; exact List.getElem_mem hpi
  have hch_mem : totChunks.getD w.2.2.1 [] ∈ totChunks := by
    rw [List.getD_eq_getElem _ _ hmc]; exact List.getElem_mem hmc
  have hmp_mem : (totChunks.getD w.2.2.1 []).getD w.2.2.2 (0, 0, []) ∈ totChunks.getD w.2.2.1 [] := by
    rw [List.getD_eq_getElem _ _ hmo]; exact List.getElem_mem hmo
  obtain ⟨hpPrime, hpIdxPrime⟩ := goodPs_spec hgp_mem
  have hphi := totChunks_spec hch_mem hmp_mem
  set gp := goodPs.getD w.2.1 (0, 0)
  set mp := (totChunks.getD w.2.2.1 []).getD w.2.2.2 (0, 0, [])
  rw [hwn] at hmltn hplt heq hqP
  have hqPrime : (2 * n - gp.1).Prime := isPrime181_sound hqP
  refine ⟨n - mp.1, mp.1, by omega, hmpos, by omega, ?_⟩
  dsimp only
  have hpeq : 2 * (n - mp.1) + Nat.totient mp.1 - 1 = gp.1 := by
    rw [hphi]; omega
  rw [hpeq]
  exact ⟨hpPrime, hpIdxPrime, hqPrime⟩
