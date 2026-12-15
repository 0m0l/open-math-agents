import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

namespace Erdos470Step3011

private def D0 : ℕ := 342024292545
private def sigD0 : ℕ := 683971706880
private def U0 : ℕ := 341947414304

private def base8 : List ℕ := [31, 23, 19, 15, 13, 5, 3, 1]

private def rest247 : List ℕ :=
  [39, 43, 57, 65, 69, 93, 95, 115, 129, 155, 195, 215, 247, 285, 299, 345, 403, 437, 465, 559,
   589, 645, 713, 741, 817, 897, 989, 1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139, 2185,
   2451, 2795, 2945, 2967, 3011, 3565, 3705, 3999, 4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657,
   8385, 8835, 9033, 9269, 10621, 10695, 12255, 12857, 13547, 14835, 15055, 17043, 17329, 18791,
   19995, 22971, 25327, 27807, 28405, 30659, 31863, 38285, 38571, 39143, 40641, 45165, 46345,
   51987, 53105, 56373, 57209, 64285, 67735, 69253, 75981, 85215, 86645, 91977, 93341, 93955,
   114855, 117429, 126635, 129473, 139035, 153295, 159315, 171627, 176111, 192855, 195715, 203205,
   207759, 244283, 259935, 280023, 281865, 286045, 329251, 346265, 379905, 388419, 398567, 459885,
   466705, 528333, 582521, 587145, 647365, 732849, 743717, 858135, 880555, 900289, 987753,
   1038795, 1195701, 1213433, 1221415, 1315807, 1400115, 1646255, 1683149, 1747563, 1773479,
   1942095, 1992835, 2146843, 2231151, 2459987, 2641665, 2700867, 2912605, 2977879, 3640299,
   3664245, 3718585, 3947421, 4013663, 4501445, 4938765, 5049447, 5320437, 5978505, 6067165,
   6440529, 6579035, 7379961, 7572773, 8415745, 8737815, 8867395, 8933637, 10734215, 11155755,
   12040989, 12299935, 13504335, 14889395, 17105491, 18201495, 19737105, 20068315, 22718319,
   23055227, 25247235, 26602185, 27908959, 31979831, 32202645, 36899805, 37863865, 38712427,
   40790017, 44668185, 51316473, 52177619, 56579701, 60204945, 69165681, 76259597, 83726877,
   85527455, 92314249, 95939493, 113591595, 115276135, 116137281, 122370051, 139544795,
   156532857, 159899155, 169739103, 193562135, 203950085, 228778791, 256582365, 260888095,
   276942747, 282898505, 345828405, 381297985, 418634385, 461571245, 479697465, 530270221,
   580686405, 611850255, 735536113, 782664285, 848695515, 991374761, 1143893955, 1200085237,
   1384713735, 1590810663, 1753970731, 2206608339, 2651351105, 2974124283, 3600255711,
   3677680565, 4956873805, 5261912193, 6000426185, 7954053315, 8769853655, 11033041695,
   14870621415, 18001278555, 22801619503, 26309560965, 68404858509, 114008097515]

private def pickSub : List ℕ → ℕ → Option (List ℕ)
  | [], t => if t == 0 then some [] else none
  | x :: xs, t =>
    if x ≤ t then
      match pickSub xs (t - x) with
      | some ys => some (x :: ys)
      | none => pickSub xs t
    else pickSub xs t

private lemma pickSub_sound : ∀ (xs : List ℕ) (t : ℕ) (ys : List ℕ),
    pickSub xs t = some ys → ys.Sublist xs ∧ ys.sum = t
  | [], t, ys, h => by
    simp only [pickSub] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    have ht0 : t = 0 := by simpa using ht
    exact ⟨List.Sublist.refl [], ht0.symm⟩
  | x :: xs, t, ys, h => by
    simp only [pickSub] at h
    split_ifs at h with hxt
    · cases hrec : pickSub xs (t - x) with
      | some zs =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hsub, hsum⟩ := pickSub_sound xs (t - x) zs hrec
        exact ⟨List.Sublist.cons_cons x hsub, by simp only [List.sum_cons]; omega⟩
      | none =>
        rw [hrec] at h
        obtain ⟨hsub, hsum⟩ := pickSub_sound xs t ys h
        exact ⟨List.Sublist.cons x hsub, hsum⟩
    · obtain ⟨hsub, hsum⟩ := pickSub_sound xs t ys h
      exact ⟨List.Sublist.cons x hsub, hsum⟩

private def checkRangeBase (lo steps : ℕ) : Bool :=
  match steps with
  | 0 => true
  | k + 1 => (pickSub base8 lo).isSome && checkRangeBase (lo + 1) k

private lemma checkRangeBase_sound : ∀ (steps lo : ℕ),
    checkRangeBase lo steps = true →
    ∀ t, lo ≤ t → t < lo + steps → (pickSub base8 t).isSome = true
  | 0, _, _, _, ht1, ht2 => by omega
  | k + 1, lo, h, t, ht1, ht2 => by
    simp only [checkRangeBase, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
    · exact h.1
    · exact checkRangeBase_sound k (lo + 1) h.2 t hlt (by omega)

private lemma base8_nodup : base8.Nodup := by decide +kernel

private lemma base8_check : checkRangeBase 31 49 = true := by decide +kernel

private lemma base8_cover (t : ℕ) (ht1 : 31 ≤ t) (ht2 : t ≤ 79) :
    ∃ T ⊆ base8.toFinset, ∑ d ∈ T, d = t := by
  have hsome : (pickSub base8 t).isSome = true :=
    checkRangeBase_sound 49 31 base8_check t ht1 (by omega)
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hsub, hsum⟩ := pickSub_sound base8 t ys hys
  have hnd : ys.Nodup := hsub.nodup base8_nodup
  refine ⟨ys.toFinset, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hsub.subset hx
  · rw [List.sum_toFinset _ hnd]
    simpa using hsum

private def strictAfter (lo : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (lo < d) && strictAfter d ds

private lemma strictAfter_prop : ∀ (ds : List ℕ) (lo : ℕ),
    strictAfter lo ds = true → ds.Nodup ∧ ∀ d ∈ ds, lo < d
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | d :: ds, lo, h => by
    simp only [strictAfter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hnd, hgt⟩ := strictAfter_prop ds d h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun x hx => ?_⟩
    · have := hgt d hmem
      omega
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact lt_trans h.1 (hgt x hmem)

private def gapOK (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ hi - lo + 1) && gapOK lo (hi + d) ds

private lemma extend_cover : ∀ (l2 : List ℕ) (S : Finset ℕ) (lo hi : ℕ),
    lo ≤ hi → (∀ d ∈ l2, d ∉ S) → l2.Nodup →
    (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ S, ∑ d ∈ T, d = t) →
    gapOK lo hi l2 = true →
    ∀ t, lo ≤ t → t ≤ hi + l2.sum →
      ∃ T ⊆ S ∪ l2.toFinset, ∑ d ∈ T, d = t
  | [], S, lo, hi, _, _, _, hcov, _, t, ht1, ht2 => by
    simp only [List.sum_nil, Nat.add_zero] at ht2
    obtain ⟨T, hT, hsum⟩ := hcov t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hsum⟩
  | d :: ds, S, lo, hi, hlohi, hdisj, hnd, hcov, hgap, t, ht1, ht2 => by
    simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at hgap
    obtain ⟨hd_not_in_ds, hds_nd⟩ := List.nodup_cons.mp hnd
    have hd_not_in_S : d ∉ S := hdisj d (List.mem_cons_self ..)
    have hstep : ∀ u, lo ≤ u → u ≤ hi + d → ∃ T ⊆ insert d S, ∑ x ∈ T, x = u := by
      intro u hu1 hu2
      by_cases huh : u ≤ hi
      · obtain ⟨T, hT, hsum⟩ := hcov u hu1 huh
        exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hsum⟩
      · have hsub1 : lo ≤ u - d := by omega
        have hsub2 : u - d ≤ hi := by omega
        obtain ⟨T, hT, hsum⟩ := hcov (u - d) hsub1 hsub2
        have hd_not_in_T : d ∉ T := fun hm => hd_not_in_S (hT hm)
        refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
        rw [Finset.sum_insert hd_not_in_T, hsum]
        omega
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hxS
      · exact hd_not_in_ds hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxS
    have ht2' : t ≤ (hi + d) + ds.sum := by
      simp only [List.sum_cons] at ht2
      omega
    obtain ⟨T, hT, hsum⟩ :=
      extend_cover ds (insert d S) lo (hi + d) (by omega) hdisj' hds_nd hstep hgap.2 t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hsum⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hx ⊢
    rcases hx with (rfl | hxS) | hxds
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hxS
    · exact Or.inr (Or.inr hxds)

private lemma rest247_strict : strictAfter 31 rest247 = true := by decide +kernel
private lemma rest247_gap : gapOK 31 79 rest247 = true := by decide +kernel
private lemma rest247_sum : 79 + rest247.sum = U0 := by decide +kernel
private lemma base8_dvd : base8.all (fun d => decide (D0 % d = 0)) = true := by decide +kernel
private lemma rest247_dvd : rest247.all (fun d => decide (D0 % d = 0)) = true := by decide +kernel
private lemma base8_le31 : base8.all (fun d => decide (d ≤ 31)) = true := by decide +kernel

private lemma D0_cover (t : ℕ) (ht1 : 31 ≤ t) (ht2 : t ≤ U0) :
    ∃ T ⊆ D0.divisors, ∑ d ∈ T, d = t := by
  obtain ⟨hnd, hgt⟩ := strictAfter_prop rest247 31 rest247_strict
  have hle31 : ∀ d ∈ base8, d ≤ 31 := by
    intro d hd
    have h1 := List.all_eq_true.mp base8_le31 d hd
    exact decide_eq_true_eq.mp h1
  have hdisj : ∀ d ∈ rest247, d ∉ base8.toFinset := by
    intro d hd hmem
    rw [List.mem_toFinset] at hmem
    have h1 := hgt d hd
    have h2 := hle31 d hmem
    omega
  have ht2' : t ≤ 79 + rest247.sum := by rw [rest247_sum]; exact ht2
  obtain ⟨T, hT, hsum⟩ :=
    extend_cover rest247 base8.toFinset 31 79 (by omega) hdisj hnd base8_cover rest247_gap t ht1 ht2'
  refine ⟨T, fun d hd => ?_, hsum⟩
  have hmem := hT hd
  rw [Nat.mem_divisors]
  refine ⟨?_, by norm_num [D0]⟩
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hmem
  rcases hmem with h1 | h2
  · exact Nat.dvd_of_mod_eq_zero (decide_eq_true_eq.mp (List.all_eq_true.mp base8_dvd d h1))
  · exact Nat.dvd_of_mod_eq_zero (decide_eq_true_eq.mp (List.all_eq_true.mp rest247_dvd d h2))

private lemma lift_prime {A q U : ℕ} (hA : 0 < A) (hq : q.Prime) (hnd : ¬ q ∣ A)
    (hU : 31 ≤ U) (hstep : 31 * q + 30 ≤ U)
    (hcov : ∀ t, 31 ≤ t → t ≤ U → ∃ S ⊆ A.divisors, ∑ d ∈ S, d = t) :
    ∀ t, 31 ≤ t → t ≤ U * (q + 1) → ∃ S ⊆ (A * q).divisors, ∑ d ∈ S, d = t := by
  intro t ht1 ht2
  have hAq : A * q ≠ 0 := Nat.mul_ne_zero hA.ne' hq.ne_zero
  have hsubA : A.divisors ⊆ (A * q).divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans (dvd_mul_right A q), hAq⟩
  by_cases htU : t ≤ U
  · obtain ⟨S, hS, hsum⟩ := hcov t ht1 htU
    exact ⟨S, Finset.Subset.trans hS hsubA, hsum⟩
  · have hq0 : 0 < q := hq.pos
    have ht_lo : 31 * q + 31 ≤ t := by omega
    set x := min U ((t - 31) / q) with hx_def
    set y := t - q * x with hy_def
    have hx_ge : 31 ≤ x := by
      refine le_min hU ?_
      rw [Nat.le_div_iff_mul_le hq0]
      omega
    have hx_le : x ≤ U := min_le_left _ _
    have hqx_le : q * x ≤ t - 31 := by
      calc q * x ≤ q * ((t - 31) / q) := Nat.mul_le_mul_left q (min_le_right _ _)
        _ ≤ t - 31 := Nat.mul_div_le (t - 31) q
    have hy_ge : 31 ≤ y := by omega
    have hy_le : y ≤ U := by
      by_cases hcmp : (t - 31) / q ≤ U
      · have hxeq : x = (t - 31) / q := min_eq_right hcmp
        have hdm := Nat.div_add_mod (t - 31) q
        have hmod : (t - 31) % q < q := Nat.mod_lt _ hq0
        have hqU : q + 30 ≤ U := by
          have h2 : 2 ≤ q := hq.two_le
          nlinarith
        rw [hy_def, hxeq]
        omega
      · have hxeq : x = U := min_eq_left (le_of_not_ge hcmp)
        have hlt : U + 1 ≤ (t - 31) / q := by omega
        have hm : q * U + q ≤ t - 31 := by
          have := (Nat.le_div_iff_mul_le hq0).mp hlt
          linarith
        have hU1 : U * (q + 1) = q * U + U := by ring
        rw [hU1] at ht2
        rw [hy_def, hxeq]
        omega
    obtain ⟨Sy, hSy, hsumY⟩ := hcov y hy_ge hy_le
    obtain ⟨Sx, hSx, hsumX⟩ := hcov x hx_ge hx_le
    have hdisj : Disjoint Sy (Sx.image (q * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp himg
      have hdA : q * z ∣ A := Nat.dvd_of_mem_divisors (hSy hd)
      exact hnd ((dvd_mul_right q z).trans hdA)
    refine ⟨Sy ∪ Sx.image (q * ·), ?_, ?_⟩
    · refine Finset.union_subset (Finset.Subset.trans hSy hsubA) ?_
      intro d hd
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hAq⟩
      have hzA : z ∣ A := Nat.dvd_of_mem_divisors (hSx hz)
      rw [Nat.mul_comm A q]
      exact Nat.mul_dvd_mul_left q hzA
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq0 hab),
        ← Finset.mul_sum, hsumY, hsumX]
      omega

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_divisors_prime_one {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma sum_divisors_D0 : ∑ d ∈ D0.divisors, d = sigD0 := by
  have hD0 : D0 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 3011 := by norm_num [D0]
  rw [hD0]
  rw [sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_mul_coprime (by decide)]
  rw [sum_divisors_prime_one (by norm_num), sum_divisors_prime_one (by norm_num),
      sum_divisors_prime_one (by norm_num), sum_divisors_prime_one (by norm_num),
      sum_divisors_prime_one (by norm_num), sum_divisors_prime_one (by norm_num),
      sum_divisors_prime_one (by norm_num), sum_divisors_prime_one (by norm_num)]
  norm_num [sigD0]

private lemma not_dvd_D0 {q : ℕ} (hq : q.Prime) (h3013 : 3013 ≤ q) : ¬ q ∣ D0 := by
  have hD0 : D0 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 3011 := by norm_num [D0]
  rw [hD0]
  intro hd
  have hle : ∀ {p : ℕ}, 0 < p → p < 3013 → ¬ q ∣ p := fun hp0 hp3 hqp => by
    have := Nat.le_of_dvd hp0 hqp
    omega
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · rcases hq.dvd_mul.mp h2 with h3 | h3
      · rcases hq.dvd_mul.mp h3 with h4 | h4
        · rcases hq.dvd_mul.mp h4 with h5 | h5
          · rcases hq.dvd_mul.mp h5 with h6 | h6
            · exact hle (by norm_num) (by norm_num) h6
            · exact hle (by norm_num) (by norm_num) h6
          · exact hle (by norm_num) (by norm_num) h5
        · exact hle (by norm_num) (by norm_num) h4
      · exact hle (by norm_num) (by norm_num) h3
    · exact hle (by norm_num) (by norm_num) h2
  · exact hle (by norm_num) (by norm_num) h1

private def noDivTree : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 == hi then
      decide (519855420369837680081 % (2562607 * (8897 + 2 * lo) - 22799056896) ≠ 0)
    else
      let mid := (lo + hi) / 2
      noDivTree fuel lo mid && noDivTree fuel mid hi

private lemma noDivTree_sound : ∀ (fuel lo hi : ℕ),
    noDivTree fuel lo hi = true →
    ∀ k, lo ≤ k → k < hi →
      519855420369837680081 % (2562607 * (8897 + 2 * k) - 22799056896) ≠ 0
  | 0, lo, hi, h, _, hk1, hk2 => by
    simp only [noDivTree, decide_eq_true_eq] at h
    omega
  | fuel + 1, lo, hi, h, k, hk1, hk2 => by
    simp only [noDivTree] at h
    split_ifs at h with h1 h2
    · omega
    · have hhi : hi = lo + 1 := (by simpa using h2 : lo + 1 = hi).symm
      have hkeq : k = lo := by omega
      subst hkeq
      exact decide_eq_true_eq.mp h
    · simp only [Bool.and_eq_true] at h
      by_cases hkm : k < (lo + hi) / 2
      · exact noDivTree_sound fuel lo ((lo + hi) / 2) h.1 k hk1 hkm
      · exact noDivTree_sound fuel ((lo + hi) / 2) hi h.2 k (by omega) hk2

private lemma noDivTree_ok : noDivTree 14 0 4450 = true := by decide +kernel

private lemma no_e30 {q1 q2 : ℕ} (h3013 : 3013 ≤ q1) (hq12 : q1 < q2) (hodd : Odd q1)
    (heq : sigD0 * (q1 + 1) * (q2 + 1) = 2 * D0 * q1 * q2 + 30) : False := by
  have heq' : 22799056896 * (q1 + 1) * (q2 + 1) = 22801619503 * q1 * q2 + 1 := by
    have hmul : 30 * (22799056896 * (q1 + 1) * (q2 + 1)) =
        30 * (22801619503 * q1 * q2 + 1) := by
      dsimp only [sigD0, D0] at heq
      linarith [heq]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  have hz : (2562607 * (q1 : ℤ) - 22799056896) * (2562607 * (q2 : ℤ) - 22799056896) =
      519855420369837680081 := by
    zify at heq'
    nlinarith
  have hq1_lo : 8897 ≤ q1 := by
    by_contra! hlt
    have ha : 2562607 * (q1 : ℤ) - 22799056896 < 0 := by omega
    have hb : 2562607 * (q2 : ℤ) - 22799056896 < 0 := by nlinarith
    have hc : 22799056896 - 2562607 * (q1 : ℤ) ≤ 22799056896 - 2562607 * 3013 := by omega
    have hd : 22799056896 - 2562607 * (q2 : ℤ) < 22799056896 - 2562607 * (q1 : ℤ) := by omega
    nlinarith
  have hq1_hi : q1 ≤ 17794 := by
    by_contra! hgt
    have ha : 22800338164 ≤ 2562607 * (q1 : ℤ) - 22799056896 := by omega
    have hb : 22800338164 < 2562607 * (q2 : ℤ) - 22799056896 := by omega
    nlinarith
  have hnat : (2562607 * q1 - 22799056896) * (2562607 * q2 - 22799056896) =
      519855420369837680081 := by
    zify
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    exact hz
  have hmod : 519855420369837680081 % (2562607 * q1 - 22799056896) = 0 := by
    rw [← hnat]
    exact Nat.mul_mod_right _ _
  have hodd1 : q1 % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨k, hk⟩ : ∃ k, q1 = 8897 + 2 * k := ⟨(q1 - 8897) / 2, by omega⟩
  rw [hk] at hmod
  exact noDivTree_sound 14 0 4450 noDivTree_ok k (by omega) (by omega) hmod

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma core_3011 {e0 q1 e1 q2 e2 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h3013 : 3013 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hodd1 : Odd q1)
    (he0 : 1 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hn : 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 < 10 ^ 21)
    (hW : (113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2).Weird) : False := by
  have hq1_ge : q1 ≤ q1 ^ e1 := le_trans (by simp) (Nat.pow_le_pow_right hq1.pos he1)
  have hq2_ge : q2 ≤ q2 ^ e2 := le_trans (by simp) (Nat.pow_le_pow_right hq2.pos he2)
  have he0_eq : e0 = 1 := by
    by_contra! hne
    have h2 : 2 ≤ e0 := by omega
    have hp : 3011 ^ 2 ≤ 3011 ^ e0 := Nat.pow_le_pow_right (by norm_num) h2
    have hq1b : 3013 ≤ q1 ^ e1 := le_trans h3013 hq1_ge
    have hq2b : 3015 ≤ q2 ^ e2 := le_trans (by omega) hq2_ge
    have hbig : 10 ^ 21 ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by
      calc (10 ^ 21 : ℕ) ≤ 113591595 * 3011 ^ 2 * 3013 * 3015 := by norm_num
        _ ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by gcongr
    omega
  have he1_eq : e1 = 1 := by
    by_contra! hne
    have h2 : 2 ≤ e1 := by omega
    have hp : 3011 ≤ 3011 ^ e0 := by rw [he0_eq]; norm_num
    have hq1b : 3013 ^ 2 ≤ q1 ^ e1 :=
      le_trans (Nat.pow_le_pow_left h3013 2) (Nat.pow_le_pow_right hq1.pos h2)
    have hq2b : 3015 ≤ q2 ^ e2 := le_trans (by omega) hq2_ge
    have hbig : 10 ^ 21 ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by
      calc (10 ^ 21 : ℕ) ≤ 113591595 * 3011 * 3013 ^ 2 * 3015 := by norm_num
        _ ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by gcongr
    omega
  have he2_eq : e2 = 1 := by
    by_contra! hne
    have h2 : 2 ≤ e2 := by omega
    have hp : 3011 ≤ 3011 ^ e0 := by rw [he0_eq]; norm_num
    have hq1b : 3013 ≤ q1 ^ e1 := le_trans h3013 hq1_ge
    have hq2b : 3015 ^ 2 ≤ q2 ^ e2 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq2.pos h2)
    have hbig : 10 ^ 21 ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by
      calc (10 ^ 21 : ℕ) ≤ 113591595 * 3011 * 3013 * 3015 ^ 2 := by norm_num
        _ ≤ 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by gcongr
    omega
  subst he0_eq he1_eq he2_eq
  simp only [pow_one] at hn hW
  have hneq : 113591595 * 3011 * q1 * q2 = D0 * q1 * q2 := by
    norm_num [D0]
  rw [hneq] at hn hW
  set n := D0 * q1 * q2
  have hn_pos : 0 < n := by
    have : 0 < D0 := by norm_num [D0]
    exact Nat.mul_pos (Nat.mul_pos this hq1.pos) hq2.pos
  have hnd1 : ¬ q1 ∣ D0 := not_dvd_D0 hq1 h3013
  have hnd2 : ¬ q2 ∣ D0 * q1 := by
    intro hd
    rcases hq2.dvd_mul.mp hd with h | h
    · exact not_dvd_D0 hq2 (by omega) h
    · have := (Nat.prime_dvd_prime_iff_eq hq2 hq1).mp h
      omega
  have hcop1 : Nat.Coprime D0 q1 :=
    ((Nat.Prime.coprime_iff_not_dvd hq1).mpr hnd1).symm
  have hcop2 : Nat.Coprime (D0 * q1) q2 :=
    ((Nat.Prime.coprime_iff_not_dvd hq2).mpr hnd2).symm
  have hsig : ∑ d ∈ n.divisors, d = sigD0 * (q1 + 1) * (q2 + 1) := by
    change ∑ d ∈ (D0 * q1 * q2).divisors, d = sigD0 * (q1 + 1) * (q2 + 1)
    rw [sum_divisors_mul_coprime hcop2, sum_divisors_mul_coprime hcop1, sum_divisors_D0,
      sum_divisors_prime_one hq1, sum_divisors_prime_one hq2]
  rcases hW with ⟨hAb, hNotPP⟩
  unfold Nat.Abundant at hAb
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have hAb' : 2 * n < ∑ d ∈ n.divisors, d := by omega
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_pos : 0 < e := by omega
  have he_30 : 30 ∣ e := by
    have hs30 : 30 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig]
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      norm_num [sigD0]
    have hn30 : 30 ∣ 2 * n := by
      have : 15 ∣ D0 := by norm_num [D0]
      obtain ⟨k, hk⟩ := this
      refine ⟨k * q1 * q2, ?_⟩
      change 2 * (D0 * q1 * q2) = 30 * (k * q1 * q2)
      rw [hk]; ring
    exact Nat.dvd_sub hs30 hn30
  have he_ne30 : e ≠ 30 := by
    intro he30
    apply @no_e30 q1 q2 h3013 (by omega) hodd1
    rw [← hsig]
    have h2n : 2 * n = 2 * D0 * q1 * q2 := by dsimp only [n]; ring
    omega
  have he_ge31 : 31 ≤ e := by
    obtain ⟨m, hm⟩ := he_30
    have hm1 : 2 ≤ m := by omega
    omega
  have hq1_bound : 31 * q1 + 30 ≤ U0 := by
    have : q1 * q1 < 2923768931 := by
      have : D0 * q1 * q1 < D0 * q1 * q2 := by
        have hDq1 : 0 < D0 * q1 := Nat.mul_pos (by norm_num [D0]) hq1.pos
        exact Nat.mul_lt_mul_of_pos_left (by omega) hDq1
      have h1 : D0 * q1 * q1 < 10 ^ 21 := lt_trans this hn
      norm_num [D0] at h1
      nlinarith
    have hq1_le : q1 ≤ 54071 := by nlinarith
    norm_num [U0]
    omega
  have hq2_bound : 31 * q2 + 30 ≤ U0 * (q1 + 1) := by
    have : q2 ≤ 970384 := by
      have h1 : D0 * 3013 * q2 ≤ D0 * q1 * q2 := by
        have : D0 * 3013 ≤ D0 * q1 := Nat.mul_le_mul_left D0 h3013
        exact Nat.mul_le_mul_right q2 this
      have h2 : D0 * 3013 * q2 < 10 ^ 21 := lt_of_le_of_lt h1 hn
      have h3 : (10 ^ 21 : ℕ) ≤ D0 * 3013 * 970385 := by norm_num [D0]
      by_contra! hgt
      have h4 : D0 * 3013 * 970385 ≤ D0 * 3013 * q2 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hU : U0 * 3014 ≤ U0 * (q1 + 1) := Nat.mul_le_mul_left U0 (by omega)
    norm_num [U0] at hU ⊢
    nlinarith
  have hcov1 : ∀ t, 31 ≤ t → t ≤ U0 * (q1 + 1) →
      ∃ S ⊆ (D0 * q1).divisors, ∑ d ∈ S, d = t :=
    lift_prime (by norm_num [D0]) hq1 hnd1 (by norm_num [U0]) hq1_bound D0_cover
  have hcov2 : ∀ t, 31 ≤ t → t ≤ U0 * (q1 + 1) * (q2 + 1) →
      ∃ S ⊆ n.divisors, ∑ d ∈ S, d = t :=
    lift_prime (Nat.mul_pos (by norm_num [D0]) hq1.pos) hq2 hnd2
      (by dsimp only [U0]; nlinarith) hq2_bound hcov1
  have he_le_U2 : e ≤ U0 * (q1 + 1) * (q2 + 1) := by
    have hsum_eq : ∑ d ∈ n.divisors, d = sigD0 * (q1 + 1) * (q2 + 1) := hsig
    have hmul : sigD0 * (q1 + 1) * (q2 + 1) ≤ U0 * (q1 + 1) * (q2 + 1) + 2 * (D0 * q1 * q2) := by
      dsimp only [sigD0, D0, U0]
      nlinarith
    change (∑ d ∈ n.divisors, d) - 2 * (D0 * q1 * q2) ≤ U0 * (q1 + 1) * (q2 + 1)
    omega
  have he_lt_n : e < n := by
    have hsum_eq : ∑ d ∈ n.divisors, d = sigD0 * (q1 + 1) * (q2 + 1) := hsig
    have hmul : sigD0 * (q1 + 1) * (q2 + 1) < 3 * (D0 * q1 * q2) := by
      dsimp only [sigD0, D0]
      nlinarith
    change (∑ d ∈ n.divisors, d) - 2 * (D0 * q1 * q2) < D0 * q1 * q2
    omega
  obtain ⟨T, hT, hsumT⟩ := hcov2 e he_ge31 he_le_U2
  have hTprop : T ⊆ n.properDivisors := by
    intro d hd
    have hdiv := hT hd
    rw [Nat.mem_divisors] at hdiv
    rw [Nat.mem_properDivisors]
    refine ⟨hdiv.1, ?_⟩
    have hd_le : d ≤ ∑ x ∈ T, x :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    omega
  exact hNotPP (pseudoperfect_of_complement hn_pos hAb' hTprop hsumT)

private lemma box : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨_, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨_, e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨_, e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨_, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨_, e23⟩, xs5, h23, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨_, e31⟩, xs6, h31, hxs6, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs6 with ⟨⟨_, e43⟩, xs7, h43, hxs7, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs7 with ⟨⟨_, e0⟩, xs8, h0, hxs8, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs8 with rfl
  rcases h3 with ⟨_, rfl, _, he3⟩
  rcases h5 with ⟨_, rfl, _, he5⟩
  rcases h13 with ⟨_, rfl, _, he13⟩
  rcases h19 with ⟨_, rfl, _, he19⟩
  rcases h23 with ⟨_, rfl, _, he23⟩
  rcases h31 with ⟨_, rfl, _, he31⟩
  rcases h43 with ⟨_, rfl, _, he43⟩
  rcases h0 with ⟨_, rfl, he0, _⟩
  have he3' : e3 = 1 := (he3 rfl).symm
  have he5' : e5 = 1 := (he5 rfl).symm
  have he13' : e13 = 1 := (he13 rfl).symm
  have he19' : e19 = 1 := (he19 rfl).symm
  have he23' : e23 = 1 := (he23 rfl).symm
  have he31' : e31 = 1 := (he31 rfl).symm
  have he43' : e43 = 1 := (he43 rfl).symm
  subst he3' he5' he13' he19' he23' he31' he43'
  intro n hn hW _
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h3013, _, hq1, hodd1, he1, h12, _, hq2, _, he2, _⟩
  have hn_eq : n = 113591595 * 3011 ^ e0 * q1 ^ e1 * q2 ^ e2 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hn hW
  exact core_3011 hq1 hq2 h3013 h12 hodd1 he0 he1 he2 hn hW

end Erdos470Step3011

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 :=
  Erdos470Step3011.box
