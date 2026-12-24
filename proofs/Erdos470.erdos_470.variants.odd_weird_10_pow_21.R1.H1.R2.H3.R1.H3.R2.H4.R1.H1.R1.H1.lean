import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1

/-!
# Odd primitive abundant numbers below 10^21 with 8 prime factors, 5 | n, and v_3(n) = 3

Every odd primitive abundant number n < 10^21 with 8 distinct prime factors, 5 | n,
and n.factorization 3 = 3 is pseudoperfect. Since 40 = sigma(27) | sigma(n) and 5 | n,
the excess sigma(n) - 2 * n is a multiple of 5 (in fact 10). We establish multiple-of-5
subset-sum coverage on a base divisor A (27 * 5^b, 135 * p3^e3, or 135 * 41^e3 * 43^e4),
lift across the remaining prime powers, rule out premature large-prime jumps for j in {4..7}
via a small kernel-checked search, and close the final prime p8 analytically.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H1
-- Credit: @para1lel

namespace Erdos470Card8V3Eq3

open Finset ArithmeticFunction

/- Part 1: Subset-sum coverage primitives -/

private def CoversAll (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ s ⊆ S, ∑ d ∈ s, d = x

private def Covers5 (S : Finset ℕ) (hi : ℕ) : Prop :=
  ∀ x, x ≤ hi → 5 ∣ x → ∃ s ⊆ S, ∑ d ∈ s, d = x

private lemma coversAll_mono {S T : Finset ℕ} {lo hi : ℕ}
    (h : CoversAll S lo hi) (hsub : S ⊆ T) : CoversAll T lo hi := by
  intro x hlo hhi
  obtain ⟨s, hs, hsum⟩ := h x hlo hhi
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma covers5_mono {S T : Finset ℕ} {hi : ℕ}
    (h : Covers5 S hi) (hsub : S ⊆ T) : Covers5 T hi := by
  intro x hhi h5
  obtain ⟨s, hs, hsum⟩ := h x hhi h5
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma coversAll_insert {S : Finset ℕ} {lo hi d : ℕ}
    (h : CoversAll S lo hi) (hd : d ∉ S) (hoverlap : lo + d ≤ hi + 1) :
    CoversAll (insert d S) lo (hi + d) := by
  intro x hlo hhi
  by_cases hx : x ≤ hi
  · obtain ⟨s, hs, hsum⟩ := h x hlo hx
    exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
  · obtain ⟨s, hs, hsum⟩ := h (x - d) (by omega) (by omega)
    have hnot : d ∉ s := fun hm => hd (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

private lemma covers5_insert {S : Finset ℕ} {hi d : ℕ}
    (h : Covers5 S hi) (hd : d ∉ S) (h5d : 5 ∣ d) (hoverlap : d ≤ hi + 5) :
    Covers5 (insert d S) (hi + d) := by
  intro x hhi h5x
  by_cases hx : x ≤ hi
  · obtain ⟨s, hs, hsum⟩ := h x hx h5x
    exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
  · have h5sub : 5 ∣ x - d := by
      obtain ⟨a, rfl⟩ := h5x
      obtain ⟨b, rfl⟩ := h5d
      exact ⟨a - b, by omega⟩
    obtain ⟨s, hs, hsum⟩ := h (x - d) (by omega) h5sub
    have hnot : d ∉ s := fun hm => hd (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma testBit_subsetMask_spec {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (hx : (subsetMask ds).testBit x = true) : ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = x := by
  induction ds generalizing x with
  | nil =>
    simp only [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
    subst hx
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h | ⟨hge, hsub⟩
    · obtain ⟨s, hs, hsum⟩ := ih hds h
      exact ⟨s, hs.trans (by simp), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := ih hds hsub
      have hnot : d ∉ s := fun hm => hd (List.mem_toFinset.mp (hs hm))
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hnot, hsum]
        omega

private def maskCoversRange (mask lo len : ℕ) : Bool :=
  let ones := (1 <<< len) - 1
  ((mask >>> lo) &&& ones) == ones

private lemma testBit_of_maskCoversRange {mask lo len i : ℕ}
    (h : maskCoversRange mask lo len = true) (hi : i < len) :
    mask.testBit (lo + i) = true := by
  unfold maskCoversRange at h
  simp only [beq_iff_eq] at h
  have hbit := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight] at hbit
  have h1 : (1 <<< len) - 1 = 2 ^ len - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1] at hbit
  have hones : (2 ^ len - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hones, Bool.and_true] at hbit
  exact hbit

private def extendable (width : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ width) && extendable (width + d) ds

private lemma coversAll_extend {S : Finset ℕ} {tail : List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (h : CoversAll S lo hi)
    (hnd : tail.Nodup) (hdisj : ∀ d ∈ tail, d ∉ S)
    (hext : extendable (hi + 1 - lo) tail = true) :
    CoversAll (S ∪ tail.toFinset) lo (hi + tail.sum) := by
  induction tail generalizing S hi with
  | nil => simpa using h
  | cons d tail ih =>
    obtain ⟨hd_not, htl_nd⟩ := List.nodup_cons.mp hnd
    simp only [extendable, Bool.and_eq_true, decide_eq_true_eq] at hext
    have hcov1 : CoversAll (insert d S) lo (hi + d) :=
      coversAll_insert h (hdisj d (by simp)) (by omega)
    have hdisj' : ∀ y ∈ tail, y ∉ insert d S := by
      intro y hy hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hd_not hy
      · exact hdisj y (by simp [hy]) hm
    have hexp : hi + d + 1 - lo = hi + 1 - lo + d := by omega
    have hres := ih (by omega) hcov1 htl_nd hdisj' (by simpa only [hexp] using hext.2)
    have hunion : insert d S ∪ tail.toFinset = S ∪ (d :: tail).toFinset := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [hunion] at hres
    simpa only [List.sum_cons, Nat.add_assoc] using hres

private lemma pseudo_of_excess {n : ℕ} (hn : 0 < n) {s : Finset ℕ}
    (hsub : s ⊆ n.properDivisors) (hsum : sigma 1 n = 2 * n + ∑ d ∈ s, d) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private def powSum (p e : ℕ) : ℕ :=
  ∑ i ∈ range (e + 1), p ^ i

private lemma powSum_zero (p : ℕ) : powSum p 0 = 1 := by simp [powSum]

private lemma powSum_succ (p e : ℕ) : powSum p (e + 1) = powSum p e + p ^ (e + 1) := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_one (p : ℕ) : powSum p 1 = 1 + p := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_pos (p e : ℕ) : 1 ≤ powSum p e := by
  induction e with
  | zero => simp [powSum_zero]
  | succ e ih => rw [powSum_succ]; omega

private lemma powSum_mul_sub_one (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * powSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [powSum_zero]; omega
  | succ e ih =>
    rw [powSum_succ, mul_add]
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [hp1]
        _ = p ^ (e + 1 + 1) := (pow_succ' p (e + 1)).symm
    omega

private lemma powSum_ceiling {r q e : ℕ} (hr : 2 ≤ r) (hrq : r ≤ q) :
    (r - 1) * powSum q e < r * q ^ e := by
  have h1 : (q - 1) * powSum q e + 1 = q ^ (e + 1) := powSum_mul_sub_one q e (by omega)
  have h2 : (r - 1) * q ≤ r * (q - 1) := by
    have : (r - 1) * q + q = r * q := by
      have hr1 : r - 1 + 1 = r := by omega
      calc (r - 1) * q + q = (r - 1 + 1) * q := by ring
        _ = r * q := by rw [hr1]
    have : r * (q - 1) + r = r * q := by
      have hq1 : q - 1 + 1 = q := by omega
      calc r * (q - 1) + r = r * (q - 1 + 1) := by ring
        _ = r * q := by rw [hq1]
    omega
  have hlt : (q - 1) * powSum q e < q * q ^ e := by
    rw [pow_succ'] at h1; omega
  have h3 : r * ((q - 1) * powSum q e) < r * (q * q ^ e) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have h4 : ((r - 1) * q) * powSum q e ≤ (r * (q - 1)) * powSum q e :=
    Nat.mul_le_mul_right _ h2
  have h5 : ((r - 1) * powSum q e) * q < (r * q ^ e) * q := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h5

/- Part 2: Base multiple-of-5 coverage for 135, 27*5^b, 135*p3^e3, 135*41^e3*43^e4 -/

private lemma check_135_mult5 :
    ∀ k : Fin 22, (subsetMask [1, 3, 5, 9, 15, 27, 45]).testBit (5 * k.val) = true := by
  decide +kernel

private lemma covers5_135 : Covers5 (135 : ℕ).properDivisors 105 := by
  intro x hhi h5
  obtain ⟨k, rfl⟩ := h5
  have hk : k < 22 := by omega
  obtain ⟨s, hs, hsum⟩ := testBit_subsetMask_spec (by decide) (check_135_mult5 ⟨k, hk⟩)
  have hsub : ([1, 3, 5, 9, 15, 27, 45] : List ℕ).toFinset ⊆ (135 : ℕ).properDivisors := by
    decide
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma sigma_27_five_pow (b : ℕ) :
    sigma 1 (27 * 5 ^ b) = 40 * powSum 5 b := by
  have hcop : Nat.Coprime 27 (5 ^ b) := (by decide : Nat.Coprime 27 5).pow_right b
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    (by decide : sigma 1 27 = 40),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  rfl

private lemma covers5_27_five_pow :
    ∀ b : ℕ, 1 ≤ b →
      Covers5 (27 * 5 ^ b).properDivisors (sigma 1 (27 * 5 ^ b) - 27 * 5 ^ b) := by
  intro b hb
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  clear hb
  induction k with
  | zero =>
    have hval : sigma 1 (27 * 5 ^ 1) - 27 * 5 ^ 1 = 105 := by decide
    have h135 : 27 * 5 ^ 1 = 135 := by norm_num
    rw [hval, h135]
    exact covers5_135
  | succ k ih =>
    set m := 27 * 5 ^ (k + 1)
    set m' := 27 * 5 ^ (k + 2)
    have hpow : 5 ^ (k + 2) = 5 * 5 ^ (k + 1) := by rw [pow_succ']
    have hsig : sigma 1 m = 40 * powSum 5 (k + 1) := sigma_27_five_pow (k + 1)
    have hsig' : sigma 1 m' = 40 * powSum 5 (k + 2) := sigma_27_five_pow (k + 2)
    have hps_ge : 6 * 5 ^ k ≤ powSum 5 (k + 1) := by
      have : powSum 5 (k + 1) = powSum 5 k + 5 ^ (k + 1) := powSum_succ 5 k
      have hge1 : 5 ^ k ≤ powSum 5 k := by
        cases k with
        | zero => simp [powSum_zero]
        | succ j => rw [powSum_succ]; omega
      rw [pow_succ'] at this
      omega
    have hH_ge : 21 * 5 ^ (k + 1) ≤ sigma 1 m - m := by
      have h1 : 48 * 5 ^ (k + 1) ≤ 40 * powSum 5 (k + 1) := by
        have hps2 : 6 * 5 ^ (k + 1) ≤ 5 * powSum 5 (k + 1) := by
          have : powSum 5 (k + 1) ≥ 5 ^ (k + 1) + 5 ^ k := by
            rw [powSum_succ]
            cases k with
            | zero => simp [powSum_zero]
            | succ j => rw [powSum_succ]; omega
          rw [pow_succ'] at this ⊢
          omega
        omega
      omega
    have hH_step : sigma 1 m' - m' =
        (sigma 1 m - m) + 5 ^ (k + 2) + 3 * 5 ^ (k + 2) + 27 * 5 ^ (k + 1) + 9 * 5 ^ (k + 2) := by
      have hsub : m ≤ sigma 1 m := by omega
      have hsub' : m' ≤ sigma 1 m' := by
        rw [hsig', powSum_succ]
        have : 40 * 5 ^ (k + 2) ≥ 27 * 5 ^ (k + 2) := by omega
        omega
      rw [hsig', powSum_succ] at hsub' ⊢
      omega
    set S0 := m.properDivisors
    have hnot_div : ∀ c : ℕ, ¬ 5 ∣ c → c * 5 ^ (k + 2) ∉ S0 := by
      intro c hc hm_mem
      have hdvd : c * 5 ^ (k + 2) ∣ 27 * 5 ^ (k + 1) := (Nat.mem_properDivisors.mp hm_mem).1
      have h5dvd : 5 ^ (k + 2) ∣ 27 * 5 ^ (k + 1) := (dvd_mul_left _ c).trans hdvd
      rw [hpow, mul_comm 5, mul_comm 27] at h5dvd
      have h527 : 5 ∣ 27 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 5) (k + 1))).mp h5dvd
      omega
    have h1_not : 5 ^ (k + 2) ∉ S0 := by
      simpa using hnot_div 1 (by decide)
    have h2_not : 3 * 5 ^ (k + 2) ∉ insert (5 ^ (k + 2)) S0 := by
      rw [Finset.mem_insert]
      rintro (heq | hm)
      · have : 0 < 5 ^ (k + 2) := by positivity
        omega
      · exact hnot_div 3 (by decide) hm
    have h3_not : 27 * 5 ^ (k + 1) ∉ insert (3 * 5 ^ (k + 2)) (insert (5 ^ (k + 2)) S0) := by
      simp only [Finset.mem_insert]
      have hpos : 0 < 5 ^ (k + 1) := by positivity
      rintro (heq | heq | hm)
      · rw [hpow] at heq; omega
      · rw [hpow] at heq; omega
      · exact (lt_irrefl m) (Nat.mem_properDivisors.mp hm).2
    have h4_not : 9 * 5 ^ (k + 2) ∉
        insert (27 * 5 ^ (k + 1)) (insert (3 * 5 ^ (k + 2)) (insert (5 ^ (k + 2)) S0)) := by
      simp only [Finset.mem_insert]
      have hpos1 : 0 < 5 ^ (k + 1) := by positivity
      have hpos2 : 0 < 5 ^ (k + 2) := by positivity
      rintro (heq | heq | heq | hm)
      · rw [hpow] at heq; omega
      · omega
      · omega
      · exact hnot_div 9 (by decide) hm
    have h5p : 5 ∣ 5 ^ (k + 2) := dvd_pow_self 5 (by omega)
    have h5m : 5 ∣ 27 * 5 ^ (k + 1) := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 27
    have hc1 := covers5_insert ih h1_not h5p (by rw [hpow]; omega)
    have hc2 := covers5_insert hc1 h2_not (dvd_mul_of_dvd_right h5p 3) (by rw [hpow]; omega)
    have hc3 := covers5_insert hc2 h3_not h5m (by rw [hpow]; omega)
    have hc4 := covers5_insert hc3 h4_not (dvd_mul_of_dvd_right h5p 9) (by rw [hpow]; omega)
    rw [← hH_step] at hc4
    apply covers5_mono hc4
    intro d hd
    simp only [Finset.mem_insert] at hd
    rw [Nat.mem_properDivisors]
    have hpos1 : 0 < 5 ^ (k + 1) := by positivity
    have hpos2 : 0 < 5 ^ (k + 2) := by positivity
    rcases hd with rfl | rfl | rfl | rfl | hm
    · exact ⟨⟨3, by dsimp [m']; ring⟩, by dsimp [m']; omega⟩
    · exact ⟨⟨5, by dsimp [m']; rw [hpow]; ring⟩, by dsimp [m']; rw [hpow]; omega⟩
    · exact ⟨⟨9, by dsimp [m']; ring⟩, by dsimp [m']; omega⟩
    · exact ⟨⟨27, by dsimp [m']; ring⟩, by dsimp [m']; omega⟩
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm
      exact ⟨hdvd.trans ⟨5, by dsimp [m', m]; rw [hpow]; ring⟩,
        lt_of_lt_of_le hlt (by dsimp [m', m]; rw [hpow]; omega)⟩

private lemma covers5_of_coversAll_and_135 {m lo : ℕ} (hm_pos : 0 < m)
    (h135 : 135 ∣ m) (h5sig : 5 ∣ sigma 1 m) (hlo : lo ≤ 109)
    (hall : CoversAll m.properDivisors lo (sigma 1 m - m - lo)) :
    Covers5 m.properDivisors (sigma 1 m - m) := by
  have h135_sub : (135 : ℕ).properDivisors ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h135, lt_of_lt_of_le hlt (Nat.le_of_dvd hm_pos h135)⟩
  have hcov105 : Covers5 m.properDivisors 105 := covers5_mono covers5_135 h135_sub
  have h5H : 5 ∣ sigma 1 m - m := by
    obtain ⟨a, ha⟩ := h5sig
    obtain ⟨b, hb⟩ : 5 ∣ m := (by decide : 5 ∣ 135).trans h135
    exact ⟨a - b, by omega⟩
  intro x hhi h5x
  by_cases hx1 : x ≤ 105
  · exact hcov105 x hx1 h5x
  · by_cases hx2 : x ≤ sigma 1 m - m - lo
    · have hge : lo ≤ x := by
        obtain ⟨k, rfl⟩ := h5x
        omega
      exact hall x hge hx2
    · set y := sigma 1 m - m - x
      have hy5 : 5 ∣ y := by
        obtain ⟨a, ha⟩ := h5H
        obtain ⟨b, hb⟩ := h5x
        exact ⟨a - b, by omega⟩
      have hy105 : y ≤ 105 := by
        obtain ⟨k, hk⟩ := hy5
        omega
      obtain ⟨s, hs, hsum⟩ := hcov105 y hy105 hy5
      refine ⟨m.properDivisors \ s, Finset.sdiff_subset, ?_⟩
      have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hs
      have htot : ∑ d ∈ m.properDivisors, d = sigma 1 m - m := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      omega

private lemma add_eight_divs {S : Finset ℕ} {lo hi c : ℕ}
    (hc : 0 < c) (hcov : CoversAll S lo hi)
    (hW : 135 * c ≤ hi + 1 - lo + 105 * c)
    (hW1 : c ≤ hi + 1 - lo)
    (hW3 : 3 * c ≤ hi + 1 - lo + c)
    (_hW5 : 5 * c ≤ hi + 1 - lo + 4 * c)
    (hfresh : ∀ u ∈ ([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ), u * c ∉ S) :
    CoversAll (S ∪ (([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * c)).toFinset)
      lo (hi + 240 * c) := by
  have hlo_le : lo ≤ hi := by omega
  have hnd : (([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * c)).Nodup := by
    apply List.Nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_right hc h)
    decide
  have hdisj : ∀ d ∈ ([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * c), d ∉ S := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    exact hfresh u hu
  have hext : extendable (hi + 1 - lo) (([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * c)) = true := by
    simp only [List.map_cons, List.map_nil, extendable, Bool.and_eq_true, decide_eq_true_eq,
      and_true]
    omega
  have hres := coversAll_extend hlo_le hcov hnd hdisj hext
  have hsum : (([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * c)).sum = 240 * c := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rwa [hsum] at hres

private lemma add_seven_divs {S : Finset ℕ} {lo hi c : ℕ}
    (hc : 0 < c) (hcov : CoversAll S lo hi)
    (hW1 : c ≤ hi + 1 - lo)
    (hW3 : 3 * c ≤ hi + 1 - lo + c)
    (_hW5 : 5 * c ≤ hi + 1 - lo + 4 * c)
    (hfresh : ∀ u ∈ ([1, 3, 5, 9, 15, 27, 45] : List ℕ), u * c ∉ S) :
    CoversAll (S ∪ (([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * c)).toFinset)
      lo (hi + 105 * c) := by
  have hlo_le : lo ≤ hi := by omega
  have hnd : (([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * c)).Nodup := by
    apply List.Nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_right hc h)
    decide
  have hdisj : ∀ d ∈ ([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * c), d ∉ S := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    exact hfresh u hu
  have hext : extendable (hi + 1 - lo) (([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * c)) = true := by
    simp only [List.map_cons, List.map_nil, extendable, Bool.and_eq_true, decide_eq_true_eq,
      and_true]
    omega
  have hres := coversAll_extend hlo_le hcov hnd hdisj hext
  have hsum : (([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * c)).sum = 105 * c := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rwa [hsum] at hres

private lemma allInt_lift_prime {r q lo : ℕ} (hr : 1 ≤ r) (hq : q.Prime) (hq43 : q ≤ 43)
    (hcop135 : Nat.Coprime 135 r) (hcopq : Nat.Coprime q (135 * r))
    (hr_prop : ∀ v ∈ r.properDivisors, 41 * v ≤ r)
    (hlo : lo ≤ 109) :
    ∀ f : ℕ, 1 ≤ f →
      3105 ≤ 135 * r * q ^ f →
      CoversAll (135 * r * q ^ f).properDivisors lo
        (sigma 1 (135 * r * q ^ f) - 135 * r * q ^ f - lo) →
      CoversAll (135 * r * q ^ (f + 1)).properDivisors lo
        (sigma 1 (135 * r * q ^ (f + 1)) - 135 * r * q ^ (f + 1) - lo) := by
  intro f hf h3105 hcov0
  have hrqf : 23 ≤ r * q ^ f := by
    rw [mul_assoc] at h3105
    omega
  set m := 135 * r * q ^ f
  set m' := 135 * r * q ^ (f + 1)
  have hqpos : 0 < q := hq.pos
  have hsig_m : sigma 1 m = 240 * sigma 1 r * powSum q f := by
    have h1 : Nat.Coprime (135 * r) (q ^ f) := hcopq.symm.pow_right f
    rw [show m = (135 * r) * q ^ f from rfl,
      isMultiplicative_sigma.map_mul_of_coprime h1,
      isMultiplicative_sigma.map_mul_of_coprime hcop135,
      (by decide : sigma 1 135 = 240),
      sigma_one_apply_prime_pow hq]
    rfl
  have hsig_m' : sigma 1 m' = 240 * sigma 1 r * powSum q (f + 1) := by
    have h1 : Nat.Coprime (135 * r) (q ^ (f + 1)) := hcopq.symm.pow_right (f + 1)
    rw [show m' = (135 * r) * q ^ (f + 1) from rfl,
      isMultiplicative_sigma.map_mul_of_coprime h1,
      isMultiplicative_sigma.map_mul_of_coprime hcop135,
      (by decide : sigma 1 135 = 240),
      sigma_one_apply_prime_pow hq]
    rfl
  have hsig_r_ge : r ≤ sigma 1 r := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (by omega : r ≠ 0)⟩)
  have hps_ge : q ^ f ≤ powSum q f := by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [powSum_succ]; omega
  have hH_ge : 105 * (r * q ^ f) ≤ sigma 1 m - m := by
    have h1 : 240 * (r * q ^ f) ≤ sigma 1 m := by
      rw [hsig_m]
      have : r * q ^ f ≤ sigma 1 r * powSum q f := Nat.mul_le_mul hsig_r_ge hps_ge
      nlinarith only [this]
    have hm_eq : m = 135 * (r * q ^ f) := by dsimp [m]; ring
    omega
  set H := sigma 1 m - m
  have hW0 : 105 * (r * q ^ f) ≤ (H - lo) + 1 - lo + 217 := by omega
  have hnot_qpow : ∀ d ∈ m.properDivisors, ¬ q ^ (f + 1) ∣ d := by
    intro d hd hqd
    have hdvd : d ∣ m := (Nat.mem_properDivisors.mp hd).1
    have hqf : q ^ (f + 1) ∣ 135 * r * q ^ f := hqd.trans hdvd
    rw [pow_succ', mul_comm q, mul_comm (135 * r)] at hqf
    have hq135r : q ∣ 135 * r :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hqpos f)).mp hqf
    have := Nat.dvd_one.mp (hcopq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq135r)
    have := hq.two_le
    omega
  have h135_dvd : ∀ u ∈ ([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ), u ∣ 135 := by
    decide
  -- Step 1: iterate over U ⊆ r.properDivisors
  have hstep1 : ∀ U : Finset ℕ, U ⊆ r.properDivisors →
      ∃ S : Finset ℕ,
        CoversAll S lo ((H - lo) + 240 * q ^ (f + 1) * ∑ v ∈ U, v) ∧
        (∀ d ∈ S, d ∈ m.properDivisors ∨
          ∃ v ∈ U, ∃ u ∈ ([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ), d = u * (v * q ^ (f + 1))) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨m.properDivisors, by simpa using hcov0, fun d hd => Or.inl hd⟩
    | @insert v U hv_not ih =>
      intro hsub
      have hU_sub : U ⊆ r.properDivisors := (Finset.subset_insert v U).trans hsub
      have hv_mem : v ∈ r.properDivisors := hsub (Finset.mem_insert_self v U)
      have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hv_mem).1 (by omega)
      have hv41 : 41 * v ≤ r := hr_prop v hv_mem
      obtain ⟨S, hcovS, hS_mem⟩ := ih hU_sub
      set hiS := (H - lo) + 240 * q ^ (f + 1) * ∑ w ∈ U, w
      have hWS : 105 * (r * q ^ f) ≤ hiS + 1 - lo + 217 := by
        have : H - lo ≤ hiS := Nat.le_add_right _ _
        omega
      have hc_pos : 0 < v * q ^ (f + 1) := Nat.mul_pos hv_pos (pow_pos hqpos _)
      have hvqf_pos : 1 ≤ v * q ^ f := Nat.mul_pos hv_pos (pow_pos hqpos f)
      have hq1 : v * q ^ (f + 1) ≤ 43 * (v * q ^ f) := by
        have heq : v * q ^ (f + 1) = q * (v * q ^ f) := by rw [pow_succ']; ring
        rw [heq]
        exact Nat.mul_le_mul_right _ hq43
      have h41_vq : 41 * (v * q ^ f) ≤ r * q ^ f := by
        calc 41 * (v * q ^ f) = (41 * v) * q ^ f := by ring
          _ ≤ r * q ^ f := Nat.mul_le_mul_right _ hv41
      have hW_v : 4305 * (v * q ^ f) ≤ hiS + 1 - lo + 217 := by omega
      have hW1 : v * q ^ (f + 1) ≤ hiS + 1 - lo := by omega
      have hW3 : 3 * (v * q ^ (f + 1)) ≤ hiS + 1 - lo + v * q ^ (f + 1) := by omega
      have hW5 : 5 * (v * q ^ (f + 1)) ≤ hiS + 1 - lo + 4 * (v * q ^ (f + 1)) := by omega
      have hW135 : 135 * (v * q ^ (f + 1)) ≤ hiS + 1 - lo + 105 * (v * q ^ (f + 1)) := by omega
      have hfresh : ∀ u ∈ ([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ),
          u * (v * q ^ (f + 1)) ∉ S := by
        intro u hu hmem
        rcases hS_mem _ hmem with hm | ⟨w, hwU, u', hu', heq⟩
        · exact hnot_qpow _ hm ⟨u * v, by ring⟩
        · have huv : u * v = u' * w := by
            have : (u * v) * q ^ (f + 1) = (u' * w) * q ^ (f + 1) := by
              calc (u * v) * q ^ (f + 1) = u * (v * q ^ (f + 1)) := by ring
                _ = u' * (w * q ^ (f + 1)) := heq
                _ = (u' * w) * q ^ (f + 1) := by ring
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hqpos _) this
          have hw_dvd : w ∣ r := (Nat.mem_properDivisors.mp (hU_sub hwU)).1
          have hv_dvd : v ∣ r := (Nat.mem_properDivisors.mp hv_mem).1
          have hcop_uw : Nat.Coprime u w := (hcop135.coprime_dvd_left (h135_dvd u hu)).coprime_dvd_right hw_dvd
          have hcop_u'v : Nat.Coprime u' v := (hcop135.coprime_dvd_left (h135_dvd u' hu')).coprime_dvd_right hv_dvd
          have hvw : v ∣ w := hcop_u'v.symm.dvd_of_dvd_mul_left ⟨u, by rw [← huv, mul_comm]⟩
          have hwv : w ∣ v := hcop_uw.symm.dvd_of_dvd_mul_left ⟨u', by rw [huv, mul_comm]⟩
          have hveq : v = w := Nat.dvd_antisymm hvw hwv
          exact hv_not (hveq ▸ hwU)
      have hcov' := add_eight_divs hc_pos hcovS hW135 hW1 hW3 hW5 hfresh
      refine ⟨S ∪ (([1, 3, 5, 9, 15, 27, 45, 135] : List ℕ).map (· * (v * q ^ (f + 1)))).toFinset, ?_, ?_⟩
      · have hsum_eq : hiS + 240 * (v * q ^ (f + 1)) =
            (H - lo) + 240 * q ^ (f + 1) * ∑ w ∈ insert v U, w := by
          rw [Finset.sum_insert hv_not]; dsimp [hiS]; ring
        rwa [hsum_eq] at hcov'
      · intro d hd
        rw [Finset.mem_union] at hd
        rcases hd with h1 | h2
        · rcases hS_mem d h1 with hm | ⟨w, hwU, u', hu', heq⟩
          · exact Or.inl hm
          · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwU, u', hu', heq⟩
        · rw [List.mem_toFinset] at h2
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          exact Or.inr ⟨v, Finset.mem_insert_self v U, u, hu, rfl⟩
  obtain ⟨S1, hcov1, hS1_mem⟩ := hstep1 r.properDivisors Subset.rfl
  set hi1 := (H - lo) + 240 * q ^ (f + 1) * ∑ v ∈ r.properDivisors, v
  have hW1_base : 105 * (r * q ^ f) ≤ hi1 + 1 - lo + 217 := by
    have : H - lo ≤ hi1 := Nat.le_add_right _ _
    omega
  -- Step 2: add 7 multiples of r * q^(f+1)
  have hc2_pos : 0 < r * q ^ (f + 1) := Nat.mul_pos (by omega) (pow_pos hqpos _)
  have hq_rq : r * q ^ (f + 1) = q * (r * q ^ f) := by rw [pow_succ']; ring
  have hq_rq_le : r * q ^ (f + 1) ≤ 43 * (r * q ^ f) := by
    rw [hq_rq]; exact Nat.mul_le_mul_right _ hq43
  have h2_W1 : r * q ^ (f + 1) ≤ hi1 + 1 - lo := by omega
  have h2_W3 : 3 * (r * q ^ (f + 1)) ≤ hi1 + 1 - lo + r * q ^ (f + 1) := by omega
  have h2_W5 : 5 * (r * q ^ (f + 1)) ≤ hi1 + 1 - lo + 4 * (r * q ^ (f + 1)) := by omega
  have hfresh2 : ∀ u ∈ ([1, 3, 5, 9, 15, 27, 45] : List ℕ), u * (r * q ^ (f + 1)) ∉ S1 := by
    intro u hu hmem
    rcases hS1_mem _ hmem with hm | ⟨w, hw, u', hu', heq⟩
    · exact hnot_qpow _ hm ⟨u * r, by ring⟩
    · have hur : u * r = u' * w := by
        have : (u * r) * q ^ (f + 1) = (u' * w) * q ^ (f + 1) := by linarith
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hqpos _) this
      have hw_dvd : w ∣ r := (Nat.mem_properDivisors.mp hw).1
      have hw_lt : w < r := (Nat.mem_properDivisors.mp hw).2
      have hcop_u'r : Nat.Coprime u' r := hcop135.coprime_dvd_left (h135_dvd u' hu')
      have hrw : r ∣ w := hcop_u'r.symm.dvd_of_dvd_mul_left ⟨u, by rw [← hur, mul_comm]⟩
      have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw_dvd (by omega)
      have := Nat.le_of_dvd hw_pos hrw
      omega
  have hcov2 := add_seven_divs hc2_pos hcov1 h2_W1 h2_W3 h2_W5 hfresh2
  set S2 := S1 ∪ (([1, 3, 5, 9, 15, 27, 45] : List ℕ).map (· * (r * q ^ (f + 1)))).toFinset
  -- Step 3: add m = 135 * r * q^f
  have hm_fresh : m ∉ S2 := by
    intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · rcases hS1_mem m h1 with hm | ⟨w, _, u', _, heq⟩
      · exact (lt_irrefl m) (Nat.mem_properDivisors.mp hm).2
      · have hqd : q ^ (f + 1) ∣ m := ⟨u' * w, by linarith⟩
        rw [show m = 135 * r * q ^ f from rfl, pow_succ', mul_comm q, mul_comm (135 * r)] at hqd
        have hq135r : q ∣ 135 * r :=
          (Nat.mul_dvd_mul_iff_left (pow_pos hqpos f)).mp hqd
        have := Nat.dvd_one.mp (hcopq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq135r)
        have := hq.two_le
        omega
    · rw [List.mem_toFinset] at h2
      obtain ⟨u, _, heq⟩ := List.mem_map.mp h2
      have hqd : q ^ (f + 1) ∣ m := ⟨u * r, by linarith⟩
      rw [show m = 135 * r * q ^ f from rfl, pow_succ', mul_comm q, mul_comm (135 * r)] at hqd
      have hq135r : q ∣ 135 * r :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hqpos f)).mp hqd
      have := Nat.dvd_one.mp (hcopq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq135r)
      have := hq.two_le
      omega
  have hm_ov : lo + m ≤ hi1 + 105 * (r * q ^ (f + 1)) + 1 := by
    have hm_eq : m = 135 * (r * q ^ f) := by dsimp [m]; ring
    have h2q : 2 * (r * q ^ f) ≤ r * q ^ (f + 1) := by
      rw [hq_rq]; exact Nat.mul_le_mul_right _ hq.two_le
    omega
  have hcov3 := coversAll_insert hcov2 hm_fresh hm_ov
  -- Verify upper bound equals sigma 1 m' - m' - lo and S3 ⊆ m'.properDivisors
  have hhi_eq : hi1 + 105 * (r * q ^ (f + 1)) + m = sigma 1 m' - m' - lo := by
    have hrsum : ∑ v ∈ r.properDivisors, v + r = sigma 1 r := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hlo_le_H : lo ≤ H := by omega
    have hm_le : m ≤ sigma 1 m := by
      have hm_eq : m = 135 * (r * q ^ f) := by dsimp [m]; ring
      omega
    have hm'_le : m' ≤ sigma 1 m' := by
      have h1 : r * q ^ (f + 1) ≤ sigma 1 r * q ^ (f + 1) := Nat.mul_le_mul_right _ hsig_r_ge
      have h2 : 240 * sigma 1 r * q ^ (f + 1) ≤ sigma 1 m' := by
        rw [hsig_m', powSum_succ, mul_add]; omega
      have h3 : m' = 135 * (r * q ^ (f + 1)) := by dsimp [m']; ring
      have h4 : 240 * (r * q ^ (f + 1)) ≤ 240 * sigma 1 r * q ^ (f + 1) := by
        have := Nat.mul_le_mul_left 240 h1
        simpa only [mul_assoc] using this
      omega
    have hsig_diff : sigma 1 m' = sigma 1 m + 240 * sigma 1 r * q ^ (f + 1) := by
      rw [hsig_m', hsig_m, powSum_succ]; ring
    have hsplit_sig : 240 * sigma 1 r * q ^ (f + 1) =
        240 * q ^ (f + 1) * ∑ v ∈ r.properDivisors, v + 240 * (r * q ^ (f + 1)) := by
      rw [← hrsum]; ring
    have hm'_eq : m' = 135 * (r * q ^ (f + 1)) := by dsimp [m']; ring
    have hdiff_H : sigma 1 m' - m' = H + 240 * q ^ (f + 1) * ∑ v ∈ r.properDivisors, v +
        105 * (r * q ^ (f + 1)) + m := by
      dsimp [H]; omega
    dsimp [hi1]
    omega
  rw [hhi_eq] at hcov3
  apply coversAll_mono hcov3
  intro d hd
  rw [Finset.mem_insert] at hd
  rw [Nat.mem_properDivisors]
  rcases hd with rfl | hd
  · exact ⟨⟨q, by dsimp [m', m]; rw [pow_succ]; ring⟩,
      by
        have hq2 : 2 ≤ q := hq.two_le
        have hm_pos : 0 < m := by omega
        have heq : m' = m * q := by dsimp [m', m]; rw [pow_succ]; ring
        rw [heq]; nlinarith only [hq2, hm_pos]⟩
  · rw [Finset.mem_union] at hd
    rcases hd with h1 | h2
    · rcases hS1_mem d h1 with hm | ⟨w, hw, u, hu, rfl⟩
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm
        exact ⟨hdvd.trans ⟨q, by dsimp [m', m]; rw [pow_succ]; ring⟩,
          lt_of_lt_of_le hlt (by
            have hq1 : 1 ≤ q := hq.pos
            have heq : m' = m * q := by dsimp [m', m]; rw [pow_succ]; ring
            rw [heq]; nlinarith only [hq1])⟩
      · have hw_dvd : w ∣ r := (Nat.mem_properDivisors.mp hw).1
        have hw_lt : w < r := (Nat.mem_properDivisors.mp hw).2
        have hu_dvd : u ∣ 135 := h135_dvd u hu
        have hu_le : u ≤ 135 := Nat.le_of_dvd (by decide) hu_dvd
        refine ⟨?_, ?_⟩
        · obtain ⟨a, ha⟩ := hu_dvd
          obtain ⟨b, hb⟩ := hw_dvd
          exact ⟨a * b, by dsimp [m']; rw [ha, hb]; ring⟩
        · dsimp [m']
          have hlt1 : u * w < 135 * r := by nlinarith only [hu_le, hw_lt]
          have hqpow : 0 < q ^ (f + 1) := pow_pos hqpos _
          calc u * (w * q ^ (f + 1)) = (u * w) * q ^ (f + 1) := by ring
            _ < (135 * r) * q ^ (f + 1) := Nat.mul_lt_mul_of_pos_right hlt1 hqpow
    · rw [List.mem_toFinset] at h2
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hu_dvd : u ∣ 135 := h135_dvd u (List.mem_append_left [135] hu)
      have hu_lt : u < 135 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := hu_dvd
        exact ⟨a, by dsimp [m']; rw [ha]; ring⟩
      · dsimp [m']
        calc u * (r * q ^ (f + 1)) < 135 * (r * q ^ (f + 1)) :=
              Nat.mul_lt_mul_of_pos_right hu_lt hc2_pos
          _ = 135 * r * q ^ (f + 1) := by ring

/- The 5 concrete base all-integer certificates -/

private lemma check_seed_cert (m lo hi cap : ℕ) (seed tail : List ℕ)
    (hlo : lo ≤ hi)
    (hseed_nd : seed.Nodup) (htail_nd : tail.Nodup)
    (hdisj : (seed.all fun x => decide (x ∉ tail)) = true)
    (hsub : ((seed ++ tail).all fun d => decide (d ∣ m ∧ d < m)) = true)
    (hseed_cov : maskCoversRange (subsetMask seed) lo (hi + 1 - lo) = true)
    (hext : extendable (hi + 1 - lo) tail = true)
    (hcap : hi + tail.sum = cap) :
    CoversAll m.properDivisors lo cap := by
  have hcov0 : CoversAll seed.toFinset lo hi := by
    intro x h1 h2
    have hbit := testBit_of_maskCoversRange hseed_cov (i := x - lo) (by omega)
    have heq : lo + (x - lo) = x := by omega
    rw [heq] at hbit
    exact testBit_subsetMask_spec hseed_nd hbit
  have hdisj' : ∀ d ∈ tail, d ∉ seed.toFinset := by
    intro d hd hmem
    have hds := List.mem_toFinset.mp hmem
    have h1 := List.all_eq_true.mp hdisj d hds
    simp only [decide_eq_true_eq] at h1
    exact h1 hd
  have hcov1 := coversAll_extend hlo hcov0 htail_nd hdisj' hext
  rw [hcap] at hcov1
  apply coversAll_mono hcov1
  intro d hd
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
  have hmem : d ∈ seed ++ tail := List.mem_append.mpr hd
  have h1 := List.all_eq_true.mp hsub d hmem
  simp only [decide_eq_true_eq] at h1
  exact Nat.mem_properDivisors.mpr h1

private lemma sigma_135 : sigma 1 135 = 240 := by decide

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma sigma_135_mul_prime {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 135 p) :
    sigma 1 (135 * 1 * p ^ 1) = 240 * (p + 1) := by
  rw [mul_one, pow_one, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
    sigma_135, sigma_one_prime hp]

private lemma coversAll_3105 : CoversAll (135 * 1 * 23 ^ 1).properDivisors 35
    (sigma 1 (135 * 1 * 23 ^ 1) - 135 * 1 * 23 ^ 1 - 35) := by
  have hcap : sigma 1 (135 * 1 * 23 ^ 1) - 135 * 1 * 23 ^ 1 - 35 = 2620 := by
    rw [sigma_135_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (135 * 1 * 23 ^ 1) 35 162 2620
    [1, 3, 5, 9, 15, 23, 27, 45, 69] [115, 135, 207, 345, 621, 1035]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_3915 : CoversAll (135 * 1 * 29 ^ 1).properDivisors 68
    (sigma 1 (135 * 1 * 29 ^ 1) - 135 * 1 * 29 ^ 1 - 68) := by
  have hcap : sigma 1 (135 * 1 * 29 ^ 1) - 135 * 1 * 29 ^ 1 - 68 = 3217 := by
    rw [sigma_135_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (135 * 1 * 29 ^ 1) 68 288 3217
    [1, 3, 5, 9, 15, 27, 29, 45, 87, 135] [145, 261, 435, 783, 1305]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_4185 : CoversAll (135 * 1 * 31 ^ 1).properDivisors 39
    (sigma 1 (135 * 1 * 31 ^ 1) - 135 * 1 * 31 ^ 1 - 39) := by
  have hcap : sigma 1 (135 * 1 * 31 ^ 1) - 135 * 1 * 31 ^ 1 - 39 = 3456 := by
    rw [sigma_135_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (135 * 1 * 31 ^ 1) 39 190 3456
    [1, 3, 5, 9, 15, 27, 31, 45, 93] [135, 155, 279, 465, 837, 1395]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_4995 : CoversAll (135 * 1 * 37 ^ 1).properDivisors 109
    (sigma 1 (135 * 1 * 37 ^ 1) - 135 * 1 * 37 ^ 1 - 109) := by
  have hcap : sigma 1 (135 * 1 * 37 ^ 1) - 135 * 1 * 37 ^ 1 - 109 = 4016 := by
    rw [sigma_135_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (135 * 1 * 37 ^ 1) 109 464 4016
    [1, 3, 5, 9, 15, 27, 37, 45, 111, 135, 185] [333, 555, 999, 1665]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_238005 : CoversAll (135 * 43 * 41 ^ 1).properDivisors 39
    (sigma 1 (135 * 43 * 41 ^ 1) - 135 * 43 * 41 ^ 1 - 39) := by
  have hcap : sigma 1 (135 * 43 * 41 ^ 1) - 135 * 43 * 41 ^ 1 - 39 = 205476 := by
    have h1 : sigma 1 (135 * 43 * 41 ^ 1) = 443520 := by
      rw [pow_one]
      have hm1 := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide : Nat.Coprime (135 * 43) 41)
      have hm2 := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide : Nat.Coprime 135 43)
      have h43 : sigma 1 43 = 44 := sigma_one_prime (by decide : Nat.Prime 43)
      have h41 : sigma 1 41 = 42 := sigma_one_prime (by decide : Nat.Prime 41)
      rw [hm1, hm2, sigma_135, h43, h41]
      norm_num
    rw [h1]
    norm_num
  rw [hcap]
  exact check_seed_cert (135 * 43 * 41 ^ 1) 39 273 205476
    [1, 3, 5, 9, 15, 27, 41, 43, 45, 123]
    [129, 135, 205, 215, 369, 387, 615, 645, 1107, 1161, 1763, 1845, 1935,
     5289, 5535, 5805, 8815, 15867, 26445, 47601, 79335]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma covers5_135_p_pow {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37) :
    ∀ e : ℕ, 1 ≤ e →
      Covers5 (135 * p ^ e).properDivisors (sigma 1 (135 * p ^ e) - 135 * p ^ e) := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  clear he
  have hp_prime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hp_le43 : p ≤ 43 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hcop : Nat.Coprime p (135 * 1) := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hbase : ∃ lo ≤ 109, CoversAll (135 * 1 * p ^ 1).properDivisors lo
      (sigma 1 (135 * 1 * p ^ 1) - 135 * 1 * p ^ 1 - lo) := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨35, by omega, coversAll_3105⟩
    · exact ⟨68, by omega, coversAll_3915⟩
    · exact ⟨39, by omega, coversAll_4185⟩
    · exact ⟨109, by omega, coversAll_4995⟩
  obtain ⟨lo, hlo, hcov1⟩ := hbase
  have hlift : CoversAll (135 * 1 * p ^ (k + 1)).properDivisors lo
      (sigma 1 (135 * 1 * p ^ (k + 1)) - 135 * 1 * p ^ (k + 1) - lo) := by
    induction k with
    | zero => exact hcov1
    | succ j ih =>
      have hge3105 : 3105 ≤ 135 * 1 * p ^ (j + 1) := by
        have hp23 : 23 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> decide
        have : 23 ≤ p ^ (j + 1) := hp23.trans (Nat.le_self_pow (by omega) p)
        omega
      exact allInt_lift_prime (by decide) hp_prime hp_le43 (by decide) hcop
        (fun v hv => by simp at hv) hlo (j + 1) (by omega) hge3105 ih
  have h5sig : 5 ∣ sigma 1 (135 * p ^ (k + 1)) := by
    have hc : Nat.Coprime 135 (p ^ (k + 1)) := by
      have : Nat.Coprime 135 p := by simpa using hcop.symm
      exact this.pow_right (k + 1)
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, (by decide : sigma 1 135 = 240)]
    exact dvd_mul_of_dvd_left (by decide : 5 ∣ 240) _
  simp only [mul_one] at hlift
  exact covers5_of_coversAll_and_135 (Nat.mul_pos (by decide) (pow_pos hp_prime.pos _))
    (dvd_mul_right 135 _) h5sig hlo hlift

private lemma covers5_135_41_43 {e3 e4 : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    Covers5 (135 * 41 ^ e3 * 43 ^ e4).properDivisors
      (sigma 1 (135 * 41 ^ e3 * 43 ^ e4) - 135 * 41 ^ e3 * 43 ^ e4) := by
  obtain ⟨k3, rfl⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
  obtain ⟨k4, rfl⟩ : ∃ k, e4 = k + 1 := ⟨e4 - 1, by omega⟩
  clear he3 he4
  have h1 : CoversAll (135 * 43 * 41 ^ (k3 + 1)).properDivisors 39
      (sigma 1 (135 * 43 * 41 ^ (k3 + 1)) - 135 * 43 * 41 ^ (k3 + 1) - 39) := by
    induction k3 with
    | zero => rw [Nat.zero_add]; exact coversAll_238005
    | succ j ih =>
      have hge : 3105 ≤ 135 * 43 * 41 ^ (j + 1) := by
        have : 41 ≤ 41 ^ (j + 1) := Nat.le_self_pow (by omega) 41
        omega
      have hrp : ∀ v ∈ (43 : ℕ).properDivisors, 41 * v ≤ 43 := by
        intro v hv
        have hd : v ∣ 43 := (Nat.mem_properDivisors.mp hv).1
        have hlt : v < 43 := (Nat.mem_properDivisors.mp hv).2
        rcases (by decide : Nat.Prime 43).eq_one_or_self_of_dvd v hd with rfl | rfl <;> omega
      exact allInt_lift_prime (by decide) (by decide : Nat.Prime 41) (by decide)
        (by decide) (by decide) hrp (by omega) (j + 1) (by omega) hge ih
  have h2 : CoversAll (135 * 41 ^ (k3 + 1) * 43 ^ (k4 + 1)).properDivisors 39
      (sigma 1 (135 * 41 ^ (k3 + 1) * 43 ^ (k4 + 1)) - 135 * 41 ^ (k3 + 1) * 43 ^ (k4 + 1) - 39) := by
    induction k4 with
    | zero =>
      have heq : 135 * 41 ^ (k3 + 1) * 43 ^ 1 = 135 * 43 * 41 ^ (k3 + 1) := by ring
      simpa only [heq] using h1
    | succ j ih =>
      have hge : 3105 ≤ 135 * 41 ^ (k3 + 1) * 43 ^ (j + 1) := by
        have h41 : 41 ≤ 41 ^ (k3 + 1) := Nat.le_self_pow (by omega) 41
        have h43 : 43 ≤ 43 ^ (j + 1) := Nat.le_self_pow (by omega) 43
        nlinarith only [h41, h43]
      have hcop135 : Nat.Coprime 135 (41 ^ (k3 + 1)) :=
        (by decide : Nat.Coprime 135 41).pow_right _
      have hcop43 : Nat.Coprime 43 (135 * 41 ^ (k3 + 1)) :=
        Nat.Coprime.mul_right (by decide) ((by decide : Nat.Coprime 43 41).pow_right _)
      have hrp : ∀ v ∈ (41 ^ (k3 + 1)).properDivisors, 41 * v ≤ 41 ^ (k3 + 1) := by
        intro v hv
        have hd : v ∣ 41 ^ (k3 + 1) := (Nat.mem_properDivisors.mp hv).1
        have hlt : v < 41 ^ (k3 + 1) := (Nat.mem_properDivisors.mp hv).2
        obtain ⟨t, ht_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 41)).mp hd
        have ht_lt : t < k3 + 1 := by
          by_contra! hge'
          have : t = k3 + 1 := by omega
          subst this; omega
        calc 41 * 41 ^ t = 41 ^ (t + 1) := (pow_succ' 41 t).symm
          _ ≤ 41 ^ (k3 + 1) := Nat.pow_le_pow_right (by decide) ht_lt
      exact allInt_lift_prime (pow_pos (by decide : 0 < 41) _) (by decide : Nat.Prime 43) (by decide)
        hcop135 hcop43 hrp (by omega) (j + 1) (by omega) hge ih
  have h5sig : 5 ∣ sigma 1 (135 * 41 ^ (k3 + 1) * 43 ^ (k4 + 1)) := by
    have hcop1 : Nat.Coprime (135 * 41 ^ (k3 + 1)) (43 ^ (k4 + 1)) :=
      (Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 41 43).pow_left _)).pow_right _
    have hcop2 : Nat.Coprime 135 (41 ^ (k3 + 1)) :=
      (by decide : Nat.Coprime 135 41).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1,
      isMultiplicative_sigma.map_mul_of_coprime hcop2,
      (by decide : sigma 1 135 = 240)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 240) _) _
  have h135 : 135 ∣ 135 * 41 ^ (k3 + 1) * 43 ^ (k4 + 1) := by
    rw [mul_assoc]; exact dvd_mul_right 135 _
  exact covers5_of_coversAll_and_135 (by positivity) h135 h5sig (by omega) h2

/- Part 3: Prime-power multiple-of-5 lifting -/

private lemma covers5_mul_add {S T : Finset ℕ} {M1 M2 q : ℕ}
    (h5M2 : 5 ∣ M2) (hq : 1 ≤ q)
    (hS : Covers5 S M1) (hT : Covers5 T M2)
    (hstep : 5 * q ≤ M1 + 5)
    (hdisj : Disjoint S (T.image (· * q))) :
    Covers5 (S ∪ T.image (· * q)) (M1 + M2 * q) := by
  intro x hhi h5x
  obtain ⟨m, rfl⟩ := h5x
  obtain ⟨K, rfl⟩ := h5M2
  set t := min (m / q) K
  have ht_le_K : t ≤ K := min_le_right _ _
  have ht_le_div : t ≤ m / q := min_le_left _ _
  have h5t_le : 5 * t ≤ 5 * K := by omega
  have h5tq_le : 5 * t * q ≤ 5 * m := by
    have h1 : t * q ≤ m := (Nat.mul_le_mul_right q ht_le_div).trans (Nat.div_mul_le_self m q)
    have h2 : 5 * t * q = 5 * (t * q) := by ring
    omega
  have hr_le : 5 * m - 5 * t * q ≤ M1 := by
    by_cases hcmp : m / q ≤ K
    · have ht_eq : t = m / q := min_eq_left hcmp
      rw [ht_eq]
      have hrem : m - m / q * q < q := by
        have h1 := Nat.div_add_mod m q
        have h2 := Nat.mod_lt m (by omega : 0 < q)
        have h3 : m / q * q = q * (m / q) := mul_comm _ _
        omega
      have hmul : 5 * (m / q) * q = 5 * (m / q * q) := by ring
      have hle : m / q * q ≤ m := Nat.div_mul_le_self m q
      omega
    · have ht_eq : t = K := min_eq_right (by omega)
      rw [ht_eq]
      omega
  have hr5 : 5 ∣ 5 * m - 5 * t * q := ⟨m - t * q, by
    have h1 : t * q ≤ m := (Nat.mul_le_mul_right q ht_le_div).trans (Nat.div_mul_le_self m q)
    have h2 : 5 * t * q = 5 * (t * q) := by ring
    omega⟩
  obtain ⟨s1, hs1, hsum1⟩ := hS (5 * m - 5 * t * q) hr_le hr5
  obtain ⟨s2, hs2, hsum2⟩ := hT (5 * t) h5t_le ⟨t, rfl⟩
  have hdisj12 : Disjoint s1 (s2.image (· * q)) :=
    Disjoint.mono hs1 (Finset.image_subset_image hs2) hdisj
  refine ⟨s1 ∪ s2.image (· * q), Finset.union_subset_union hs1 (Finset.image_subset_image hs2), ?_⟩
  rw [Finset.sum_union hdisj12, hsum1,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h),
    ← Finset.sum_mul, hsum2]
  omega

private lemma covers5_mul_prime_pow {A q M e : ℕ} {S : Finset ℕ}
    (_hA : 0 < A) (hq : q.Prime) (hcop : Nat.Coprime A q) (h5M : 5 ∣ M)
    (hsub : S ⊆ A.properDivisors) (hcov : Covers5 S M) (hstep : 5 * q ≤ M + 5) :
    ∃ S' ⊆ (A * q ^ e).properDivisors, Covers5 S' (M * powSum q e) := by
  have hstep_pow : ∀ k : ℕ, 5 * q ^ (k + 1) ≤ M * powSum q k + 5 := by
    intro k
    induction k with
    | zero => simpa [powSum_zero] using hstep
    | succ k ih =>
      have h1 : 5 * q ^ (k + 1 + 1) = (5 * q ^ (k + 1)) * q := by rw [pow_succ]; ring
      have h2 : powSum q (k + 1) = 1 + q * powSum q k := by
        clear ih h1
        induction k with
        | zero => simp [powSum_zero, powSum_one]
        | succ j ihj =>
          calc powSum q (j + 2)
              = powSum q (j + 1) + q ^ (j + 2) := powSum_succ q (j + 1)
            _ = (1 + q * powSum q j) + q * q ^ (j + 1) := by rw [ihj, pow_succ']
            _ = 1 + q * (powSum q j + q ^ (j + 1)) := by ring
            _ = 1 + q * powSum q (j + 1) := by rw [powSum_succ q j]
      rw [h1, h2]
      have hmul : (5 * q ^ (k + 1)) * q ≤ (M * powSum q k + 5) * q :=
        Nat.mul_le_mul_right q ih
      nlinarith
  induction e with
  | zero =>
    exact ⟨S, by simpa using hsub, by simpa [powSum_zero] using hcov⟩
  | succ k ih =>
    obtain ⟨Sk, hSk_sub, hSk_cov⟩ := ih
    have hdisj : Disjoint Sk (S.image (· * q ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨a, _, rfl⟩ := hd2
      have hdvd : a * q ^ (k + 1) ∣ A * q ^ k := (Nat.mem_properDivisors.mp (hSk_sub hd1)).1
      have hq1 : q ^ (k + 1) ∣ A * q ^ k := (dvd_mul_left _ a).trans hdvd
      rw [pow_succ', mul_comm q, mul_comm A] at hq1
      have hqA : q ∣ A := (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k)).mp hq1
      have h1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hqA dvd_rfl
      have := Nat.dvd_one.mp h1
      have := hq.two_le
      omega
    have hcov' := covers5_mul_add h5M (pow_pos hq.pos (k + 1)) hSk_cov hcov (hstep_pow k) hdisj
    refine ⟨Sk ∪ S.image (· * q ^ (k + 1)), ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h1 | h2
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hSk_sub h1)
        exact ⟨hdvd.trans ⟨q, by rw [pow_succ]; ring⟩,
          lt_of_lt_of_le hlt (by rw [pow_succ]; have : 1 ≤ q := hq.pos; nlinarith)⟩
      · rw [Finset.mem_image] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hsub ha)
        exact ⟨mul_dvd_mul_right hdvd _,
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos (k + 1))⟩
    · have heq : M * powSum q k + M * q ^ (k + 1) = M * powSum q (k + 1) := by
        rw [powSum_succ, mul_add]
      rwa [heq] at hcov'

/- Part 4: 56-node kernel-checked elimination of premature jumps at j in {4, 5, 6, 7} -/

private def primesSmall : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def hasFactorFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasFactorFrom n (d + 1) fuel

private lemma not_prime_of_hasFactorFrom {n d fuel : ℕ} (hd : 2 ≤ d)
    (h : hasFactorFrom n d fuel = true) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasFactorFrom] at h
  | succ fuel ih =>
    unfold hasFactorFrom at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · by_cases hmod : n % d = 0
      · intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · nlinarith
      · simp [hlt, hmod] at h
        exact ih (by omega) h

private def allComposite (k : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => hasFactorFrom k 2 k && allComposite (k + 1) len

private lemma not_prime_of_allComposite {k len q : ℕ}
    (h : allComposite k len = true) (hlo : k ≤ q) (hhi : q < k + len) : ¬ q.Prime := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    unfold allComposite at h
    rw [Bool.and_eq_true] at h
    by_cases hq : q = k
    · subst hq
      exact not_prime_of_hasFactorFrom (by omega) h.1
    · exact ih h.2 (by omega) (by omega)

private def primesComplete : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (a < b) && allComposite (a + 1) (b - a - 1) && primesComplete (b :: rest)

private lemma primesComplete_tail {a : ℕ} {rest : List ℕ}
    (h : primesComplete (a :: rest) = true) : primesComplete rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [primesComplete, Bool.and_eq_true] at h
    exact h.2

private lemma next_prime_ge {a b q : ℕ} {tl : List ℕ}
    (hc : primesComplete (a :: b :: tl) = true) (hq : q.Prime) (hgt : a < q) : b ≤ q := by
  unfold primesComplete at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  by_contra! hlt
  exact not_prime_of_allComposite hc.1.2 (by omega) (by omega) hq

private lemma tail_bound_of_complete :
    ∀ {ps qs : List ℕ},
      primesComplete ps = true →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime) →
      (∀ a ∈ ps.head?, ∀ b ∈ qs.head?, a ≤ b) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | p :: ps', q :: qs', hc, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons (hhead p rfl q rfl) ?_
    cases qs' with
    | nil => simp
    | cons q' qs'' =>
      cases ps' with
      | nil => simp at hlen
      | cons p' ps'' =>
        have hlt : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
        have hpq' : p < q' := lt_of_le_of_lt (hhead p rfl q rfl) hlt
        have hq'p : q'.Prime := hpr q' (by simp)
        have hp'q' : p' ≤ q' := next_prime_ge hc hq'p hpq'
        exact tail_bound_of_complete (primesComplete_tail hc)
          (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
          (fun a ha b hb => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
            subst ha; subst hb; exact hp'q')
          (by simpa using hlen)

private lemma primesSmall_complete : primesComplete primesSmall = true := by
  decide +kernel

private def minProdAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => minProdAcc k rest (acc * p)

private lemma minProdAcc_eq :
    ∀ (k : ℕ) (ps : List ℕ) (acc : ℕ),
      k ≤ ps.length → minProdAcc k ps acc = acc * (ps.take k).prod
  | 0, _, acc, _ => by simp [minProdAcc]
  | k + 1, [], acc, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [minProdAcc, List.take_succ_cons, List.prod_cons]
    rw [minProdAcc_eq k rest (acc * p) (by simpa using h)]
    ring

private lemma minProdAcc_zero_of_lt :
    ∀ (k : ℕ) (ps : List ℕ) (acc : ℕ),
      ps.length < k → minProdAcc k ps acc = 0
  | 0, _, _, h => by omega
  | _ + 1, [], _, _ => rfl
  | k + 1, _ :: rest, acc, h => minProdAcc_zero_of_lt k rest _ (by simpa using h)

private def checkPrefixLeaf (r P sigP : ℕ) : Bool :=
  let pj := (7 * sigP) / 80 + 1
  if 10 ^ 21 ≤ P * pj ^ r then true
  else decide (sigP * pj ^ r ≤ 2 * P * (pj - 1) ^ r)

private def checkPrefixPow (nextCheck : ℕ → ℕ → Bool) (pMax p P sigP remMin pe spe : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let newP := P * pe
    if pMax < newP * remMin then true
    else
      let newSig := sigP * spe
      if 2 * newP ≤ newSig then true
      else
        nextCheck newP newSig &&
        let pe' := pe * p
        checkPrefixPow nextCheck pMax p P sigP remMin pe' (spe + pe') fuel

private def checkPrefixList (pMax rem : ℕ) (nextStep : List ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, P, sigP =>
    let mp := minProdAcc rem (p :: rest) P
    if mp != 0 && decide (pMax < mp) then true
    else
      let remMin := minProdAcc (rem - 1) rest 1
      if remMin == 0 then false
      else
        checkPrefixPow (nextStep rest) pMax p P sigP remMin p (1 + p) 10 &&
        checkPrefixList pMax rem nextStep rest P sigP

private def checkPrefixSearch (pMax r : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, P, sigP => checkPrefixLeaf r P sigP
  | k + 1, ps, P, sigP => checkPrefixList pMax (k + 1) (checkPrefixSearch pMax r k) ps P sigP

private def checkPrefixFivePow (pMax r k b5 sb5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let A := 27 * b5
    let sigA := 40 * sb5
    let mp := minProdAcc k primesSmall A
    if mp != 0 && decide (pMax < mp) then true
    else
      checkPrefixSearch pMax r k primesSmall A sigA &&
      checkPrefixFivePow pMax r k (b5 * 5) (sb5 + b5 * 5) fuel

private lemma checkPrefix_j4 : checkPrefixFivePow 14908 5 1 5 6 8 = true := by decide +kernel
private lemma checkPrefix_j5 : checkPrefixFivePow 70224 4 2 5 6 8 = true := by decide +kernel
private lemma checkPrefix_j6 : checkPrefixFivePow 717936 3 3 5 6 8 = true := by decide +kernel
private lemma checkPrefix_j7 : checkPrefixFivePow 34573470 2 4 5 6 8 = true := by decide +kernel

private def prodVal (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

private def sigVal (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => powSum x.1 x.2).prod

private lemma prodVal_cons (x : ℕ × ℕ) (fs : List (ℕ × ℕ)) :
    prodVal (x :: fs) = x.1 ^ x.2 * prodVal fs := by simp [prodVal]

private lemma sigVal_cons (x : ℕ × ℕ) (fs : List (ℕ × ℕ)) :
    sigVal (x :: fs) = powSum x.1 x.2 * sigVal fs := by simp [sigVal]

private lemma prod_le_prodVal {rs : List ℕ} {fs : List (ℕ × ℕ)}
    (h : List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst))
    (he : ∀ x ∈ fs, 1 ≤ x.2) :
    rs.prod ≤ prodVal fs := by
  induction rs generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [prodVal]
    | cons _ _ => simp at h
  | cons r rs' ih =>
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.prod_cons, prodVal_cons]
      have hx1 : r ≤ x.1 ^ x.2 :=
        h.1.trans (Nat.le_self_pow (by have := he x (by simp); omega) x.1)
      exact Nat.mul_le_mul hx1 (ih h.2 fun y hy => he y (by simp [hy]))

private lemma checkPrefixPow_extract {nextCheck : ℕ → ℕ → Bool} {pMax p P sigP remMin : ℕ}
    (hp : 1 ≤ p) (hP : 1 ≤ P) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      checkPrefixPow nextCheck pMax p P sigP remMin (p ^ e0) (powSum p e0) fuel = true →
      ∀ k : ℕ,
        P * p ^ (e0 + k) * remMin ≤ pMax →
        sigP * powSum p (e0 + k) < 2 * (P * p ^ (e0 + k)) →
        nextCheck (P * p ^ (e0 + k)) (sigP * powSum p (e0 + k)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkPrefixPow] at h
  | succ fuel ihf =>
    intro e0 he0 h k hhi hdef
    unfold checkPrefixPow at h
    dsimp only at h
    by_cases h1 : pMax < P * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ (e0 + k) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 k)
      have := Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left P hpow)
      omega
    · by_cases h2 : 2 * (P * p ^ e0) ≤ sigP * powSum p e0
      · have hmono : powSum p e0 * p ^ (e0 + k) ≤ powSum p (e0 + k) * p ^ e0 := by
          rw [pow_add]
          have hsub : ∀ t : ℕ, powSum p e0 * p ^ t ≤ powSum p (e0 + t) := by
            intro t
            induction t with
            | zero => simp
            | succ k' ihk =>
              have hek : e0 + (k' + 1) = (e0 + k') + 1 := by omega
              rw [hek, pow_succ, ← mul_assoc, powSum_succ]
              have hrec : ∀ m, powSum p m * p + 1 = powSum p (m + 1) := by
                intro m
                induction m with
                | zero => simp [powSum_zero, powSum_one]; ring
                | succ m ihm =>
                  rw [powSum_succ, add_mul, powSum_succ, ← pow_succ]; omega
              have hmul := hrec (e0 + k')
              rw [powSum_succ] at hmul
              exact (Nat.mul_le_mul_right p ihk).trans (by omega)
          calc powSum p e0 * (p ^ e0 * p ^ k) = (powSum p e0 * p ^ k) * p ^ e0 := by ring
            _ ≤ powSum p (e0 + k) * p ^ e0 := Nat.mul_le_mul_right _ (hsub k)
        have hpos : 0 < P * p ^ (e0 + k) := Nat.mul_pos hP (pow_pos hp _)
        have h1' : 2 * (P * p ^ e0) * (P * p ^ (e0 + k)) ≤
            sigP * powSum p e0 * (P * p ^ (e0 + k)) := Nat.mul_le_mul_right _ h2
        have h2' : sigP * powSum p e0 * (P * p ^ (e0 + k)) ≤
            sigP * powSum p (e0 + k) * (P * p ^ e0) := by
          have := Nat.mul_le_mul_left (sigP * P) hmono
          nlinarith
        have h3' : sigP * powSum p (e0 + k) * (P * p ^ e0) <
            2 * (P * p ^ (e0 + k)) * (P * p ^ e0) :=
          Nat.mul_lt_mul_of_pos_right hdef (Nat.mul_pos hP (pow_pos hp _))
        nlinarith
      · rw [if_neg h1, if_neg h2, Bool.and_eq_true] at h
        cases k with
        | zero => simpa using h.1
        | succ k' =>
          have hpow1 : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
          rw [hpow1, ← powSum_succ] at h
          have hek : e0 + (k' + 1) = (e0 + 1) + k' := by omega
          rw [hek] at hhi hdef ⊢
          exact ihf (e0 + 1) (by omega) h.2 k' hhi hdef

private lemma checkPrefixSearch_sound {pMax r : ℕ} :
    ∀ (k : ℕ) (ps : List ℕ) (P sigP : ℕ) (fs : List (ℕ × ℕ)),
      1 ≤ P →
      primesComplete ps = true →
      checkPrefixSearch pMax r k ps P sigP = true →
      fs.length = k →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2) →
      (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
      P * prodVal fs ≤ pMax →
      (∀ pref suf, fs = pref ++ suf → sigP * sigVal pref < 2 * (P * prodVal pref)) →
      checkPrefixLeaf r (P * prodVal fs) (sigP * sigVal fs) = true := by
  intro k
  induction k with
  | zero =>
    intro ps P sigP fs _ _ hchk hlen _ _ _ _ _
    cases fs with
    | nil => simpa [prodVal, sigVal, checkPrefixSearch] using hchk
    | cons _ _ => simp at hlen
  | succ k ihk =>
    intro ps P sigP fs hP hcomp hchk hlen hpw hfac hhead hhi hdef_pref
    unfold checkPrefixSearch at hchk
    induction ps with
    | nil => simp [checkPrefixList] at hchk
    | cons p rest ih =>
      unfold checkPrefixList at hchk
      dsimp only at hchk
      by_cases hpr : (minProdAcc (k + 1) (p :: rest) P != 0 &&
          decide (pMax < minProdAcc (k + 1) (p :: rest) P)) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
        have hpslen : k + 1 ≤ (p :: rest).length := by
          by_contra! hlt
          exact hpr.1 (minProdAcc_zero_of_lt (k + 1) (p :: rest) P hlt)
        rw [minProdAcc_eq (k + 1) (p :: rest) P hpslen] at hpr
        have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
        have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
        have hfa := tail_bound_of_complete hcomp hpw' hpr' hhead
          (by simp only [List.length_map, hlen]; exact hpslen)
        rw [List.length_map, hlen] at hfa
        have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2)
        have := Nat.mul_le_mul_left P hprod
        omega
      · rw [if_neg hpr] at hchk
        have hsubk : k + 1 - 1 = k := by omega
        rw [hsubk] at hchk
        have hrm_ne : minProdAcc k rest 1 ≠ 0 := by
          intro h0; simp [h0] at hchk
        rw [if_neg (by simp [hrm_ne]), Bool.and_eq_true] at hchk
        cases fs with
        | nil => simp at hlen
        | cons x tail =>
          have htail_len : tail.length = k := by simpa using hlen
          have hx_ge : p ≤ x.1 := hhead p rfl x.1 rfl
          by_cases hx_eq : x.1 = p
          · have hrest_len : k ≤ rest.length := by
              by_contra! hlt
              exact hrm_ne (minProdAcc_zero_of_lt k rest 1 hlt)
            have htail_head : ∀ a ∈ rest.head?, ∀ b ∈ (tail.map Prod.fst).head?, a ≤ b := by
              intro a ha b hb
              cases rest with
              | nil => simp at ha
              | cons p' rest' =>
                cases tail with
                | nil => simp at hb
                | cons y tail' =>
                  simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                  subst ha; subst hb
                  have hlt : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
                  rw [hx_eq] at hlt
                  exact next_prime_ge hcomp (hfac y (by simp)).1 hlt
            have hremMin_le : minProdAcc k rest 1 ≤ prodVal tail := by
              rw [minProdAcc_eq k rest 1 hrest_len, one_mul]
              have hpw' : (tail.map Prod.fst).Pairwise (· < ·) := by
                rw [List.pairwise_map]; exact (List.pairwise_cons.mp hpw).2
              have hpr' : ∀ q ∈ tail.map Prod.fst, q.Prime := by
                intro q hq; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                exact (hfac y (by simp [hy])).1
              have hfa := tail_bound_of_complete (primesComplete_tail hcomp) hpw' hpr' htail_head
                (by simp only [List.length_map, htail_len]; exact hrest_len)
              rw [List.length_map, htail_len] at hfa
              exact prod_le_prodVal hfa (fun y hy => (hfac y (by simp [hy])).2)
            have hxe : 1 ≤ x.2 := (hfac x (by simp)).2
            have hp_pos : 1 ≤ p := (hx_eq ▸ (hfac x (by simp)).1).pos
            have hPpe_hi : P * p ^ (1 + (x.2 - 1)) * minProdAcc k rest 1 ≤ pMax := by
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e, ← hx_eq]
              have h1 : P * x.1 ^ x.2 * minProdAcc k rest 1 ≤ P * x.1 ^ x.2 * prodVal tail :=
                Nat.mul_le_mul_left _ hremMin_le
              have h2 : P * x.1 ^ x.2 * prodVal tail = P * prodVal (x :: tail) := by
                rw [prodVal_cons]; ring
              exact (h1.trans_eq h2).trans hhi
            have hPpe_def : sigP * powSum p (1 + (x.2 - 1)) < 2 * (P * p ^ (1 + (x.2 - 1))) := by
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e, ← hx_eq]
              simpa [sigVal, prodVal] using hdef_pref [x] tail rfl
            have hcp : checkPrefixPow (checkPrefixSearch pMax r k rest) pMax p P sigP
                (minProdAcc k rest 1) (p ^ 1) (powSum p 1) 10 = true := by
              simpa only [pow_one, powSum_one] using hchk.1
            have hnxt := checkPrefixPow_extract hp_pos hP 10 1 (by omega) hcp (x.2 - 1)
              hPpe_hi hPpe_def
            have h1e : 1 + (x.2 - 1) = x.2 := by omega
            rw [h1e] at hnxt
            have hres := ihk rest (P * p ^ x.2) (sigP * powSum p x.2) tail
              (Nat.mul_pos hP (pow_pos hp_pos _))
              (primesComplete_tail hcomp) hnxt htail_len (List.pairwise_cons.mp hpw).2
              (fun y hy => hfac y (by simp [hy])) htail_head
              (by rw [mul_assoc, ← hx_eq, ← prodVal_cons]; exact hhi)
              (fun pref suf hts => by
                have h := hdef_pref (x :: pref) suf (by rw [List.cons_append, hts])
                rw [sigVal_cons, prodVal_cons, hx_eq] at h
                simpa only [mul_assoc] using h)
            rw [mul_assoc, mul_assoc, ← hx_eq] at hres
            simpa only [prodVal_cons, sigVal_cons] using hres
          · have hlt : p < x.1 := lt_of_le_of_ne hx_ge (Ne.symm hx_eq)
            cases rest with
            | nil => simp [checkPrefixList] at hchk
            | cons p' rest' =>
              have hp'le : p' ≤ x.1 := next_prime_ge hcomp (hfac x (by simp)).1 hlt
              exact ih (primesComplete_tail hcomp)
                (fun a ha b hb => by
                  simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                  subst ha; subst hb; exact hp'le) hchk.2

private lemma checkPrefixFivePow_sound {pMax r k : ℕ} :
    ∀ (fuel b0 : ℕ), 1 ≤ b0 →
      checkPrefixFivePow pMax r k (5 ^ b0) (powSum 5 b0) fuel = true →
      ∀ (t : ℕ) (fs : List (ℕ × ℕ)),
        fs.length = k →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2) →
        27 * 5 ^ (b0 + t) * prodVal fs ≤ pMax →
        (∀ pref suf, fs = pref ++ suf →
          40 * powSum 5 (b0 + t) * sigVal pref < 2 * (27 * 5 ^ (b0 + t) * prodVal pref)) →
        checkPrefixLeaf r (27 * 5 ^ (b0 + t) * prodVal fs)
          (40 * powSum 5 (b0 + t) * sigVal fs) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkPrefixFivePow] at h
  | succ fuel ih =>
    intro b0 hb0 h t fs hlen hpw hfac hhi hdef
    unfold checkPrefixFivePow at h
    dsimp only at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      have ha11 : a = 11 := by simp [primesSmall] at ha; exact ha.symm
      subst ha11
      cases fs with
      | nil => simp at hb
      | cons x tl =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact (hfac x (by simp)).2.1
    by_cases hpr : (minProdAcc k primesSmall (27 * 5 ^ b0) != 0 &&
        decide (pMax < minProdAcc k primesSmall (27 * 5 ^ b0))) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
      have hpslen : k ≤ primesSmall.length := by
        by_contra! hlt
        exact hpr.1 (minProdAcc_zero_of_lt k primesSmall (27 * 5 ^ b0) hlt)
      rw [minProdAcc_eq k primesSmall (27 * 5 ^ b0) hpslen] at hpr
      have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
      have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
        intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
      have hfa := tail_bound_of_complete primesSmall_complete hpw' hpr' hhead (by simp [hlen, hpslen])
      rw [List.length_map, hlen] at hfa
      have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2)
      have hpow : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
      have h1 : 27 * 5 ^ b0 * (primesSmall.take k).prod ≤ 27 * 5 ^ (b0 + t) * prodVal fs :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 27 hpow) hprod
      omega
    · rw [if_neg hpr, Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hhi hdef ⊢
        exact checkPrefixSearch_sound k primesSmall (27 * 5 ^ b0) (40 * powSum 5 b0) fs
          (Nat.mul_pos (by decide) (pow_pos (by decide) _)) primesSmall_complete h.1 hlen hpw
          (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2⟩) hhead hhi hdef
      | succ t' =>
        have hstep : 5 ^ b0 * 5 = 5 ^ (b0 + 1) := (pow_succ 5 b0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have hbt : b0 + (t' + 1) = (b0 + 1) + t' := by omega
        rw [hbt] at hhi hdef ⊢
        exact ih (b0 + 1) (by omega) h2 t' fs hlen hpw hfac hhi hdef

/- Part 5: Helper lemmas for prime factorization and abundancy ceilings -/

private lemma sigVal_eq_sigma_prodVal :
    ∀ {pref : List (ℕ × ℕ)},
      pref.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ pref, x.1.Prime) →
      sigVal pref = sigma 1 (prodVal pref)
  | [], _, _ => by simp [sigVal, prodVal]
  | x :: tl, hpw, hpr => by
    rw [sigVal_cons, prodVal_cons]
    have hxp : x.1.Prime := hpr x (by simp)
    have hcop_tl : Nat.Coprime (x.1 ^ x.2) (prodVal tl) := by
      apply Nat.Coprime.pow_left
      have hlt_all := (List.pairwise_cons.mp hpw).1
      have hpr_tl : ∀ y ∈ tl, y.1.Prime := fun y hy => hpr y (by simp [hy])
      clear hpw hpr
      induction tl with
      | nil => simp [prodVal]
      | cons y tl' iht =>
        rw [prodVal_cons]
        apply Nat.Coprime.mul_right
        · apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes hxp (hpr_tl y (by simp))).mpr (ne_of_lt (hlt_all y (by simp)))
        · exact iht (fun z hz => hlt_all z (by simp [hz]))
            (fun z hz => hpr_tl z (by simp [hz]))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_tl,
      sigma_one_apply_prime_pow hxp,
      sigVal_eq_sigma_prodVal (List.pairwise_cons.mp hpw).2 (fun y hy => hpr y (by simp [hy]))]
    rfl

private lemma ceiling_list_lt :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      rs ≠ [] →
      (∀ r ∈ rs, 2 ≤ r) →
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (rs.map (· - 1)).prod * sigVal fs < rs.prod * prodVal fs
  | [], _, hne, _, _ => absurd rfl hne
  | r :: rs', fs, _, hr, h => by
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.map_cons, List.prod_cons, sigVal_cons, prodVal_cons]
      have hstep : (r - 1) * powSum x.1 x.2 < r * x.1 ^ x.2 :=
        powSum_ceiling (hr r (by simp)) h.1
      cases rs' with
      | nil =>
        cases fs' with
        | nil => simpa [sigVal, prodVal] using hstep
        | cons _ _ => simp at h
      | cons r' rs'' =>
        have hih := ceiling_list_lt (by simp) (fun y hy => hr y (by simp [hy])) h.2
        calc ((r - 1) * ((r' :: rs'').map (· - 1)).prod) * (powSum x.1 x.2 * sigVal fs')
            = ((r - 1) * powSum x.1 x.2) * (((r' :: rs'').map (· - 1)).prod * sigVal fs') := by ring
          _ < (r * x.1 ^ x.2) * ((r' :: rs'').prod * prodVal fs') :=
            Nat.mul_lt_mul_of_lt_of_lt hstep hih
          _ = (r * (r' :: rs'').prod) * (x.1 ^ x.2 * prodVal fs') := by ring

private lemma coprime_of_lt_primes {A : ℕ} {fs : List (ℕ × ℕ)}
    (hcop : ∀ x ∈ fs, Nat.Coprime A x.1) :
    Nat.Coprime A (prodVal fs) := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.Coprime.mul_right ((hcop x (by simp)).pow_right x.2)
      (ih fun y hy => hcop y (by simp [hy]))

private lemma prodVal_pos {fs : List (ℕ × ℕ)} (h : ∀ x ∈ fs, 1 ≤ x.1) : 0 < prodVal fs := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)) _) (ih fun y hy => h y (by simp [hy]))

private lemma prodVal_le_sigVal : ∀ fs : List (ℕ × ℕ), prodVal fs ≤ sigVal fs
  | [] => by simp [prodVal, sigVal]
  | x :: tl => by
    rw [prodVal_cons, sigVal_cons]
    have hx : x.1 ^ x.2 ≤ powSum x.1 x.2 := by
      cases x.2 with
      | zero => simp [powSum_zero]
      | succ e => rw [powSum_succ]; omega
    exact Nat.mul_le_mul hx (prodVal_le_sigVal tl)

private lemma sigVal_pos : ∀ fs : List (ℕ × ℕ), 0 < sigVal fs
  | [] => by simp [sigVal]
  | x :: tl => by
    rw [sigVal_cons]
    exact Nat.mul_pos (powSum_pos x.1 x.2) (sigVal_pos tl)

private lemma dvd_prodVal_of_mem {y : ℕ × ℕ} : ∀ {l : List (ℕ × ℕ)}, y ∈ l → y.1 ^ y.2 ∣ prodVal l
  | [], hy => by simp at hy
  | z :: tl, hy => by
    rw [prodVal_cons]
    rcases List.mem_cons.mp hy with rfl | ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_prodVal_of_mem ht) _

private lemma no_bad_prefix_step {n b P sigP pj : ℕ} {fs rem : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hb : 1 ≤ b)
    (hP_eq : P = 27 * 5 ^ b * prodVal fs)
    (hsigP_eq : sigP = 40 * powSum 5 b * sigVal fs)
    (hn_eq : n = P * prodVal rem)
    (hcop_Prem : Nat.Coprime P (prodVal rem))
    (hrem_ne : rem ≠ [])
    (hrem_pw : rem.Pairwise (fun x y => x.1 < y.1))
    (hrem_fac : ∀ x ∈ rem, x.1.Prime ∧ 1 ≤ x.2)
    (hpj_le : ∀ x ∈ rem, pj ≤ x.1)
    (hpj_gt : 7 * sigP < 80 * pj)
    (hfs_pw : fs.Pairwise (fun x y => x.1 < y.1))
    (hfs_fac : ∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hkr : (fs.length = 1 ∧ rem.length = 5) ∨
           (fs.length = 2 ∧ rem.length = 4) ∨
           (fs.length = 3 ∧ rem.length = 3) ∨
           (fs.length = 4 ∧ rem.length = 2)) : False := by
  set r := rem.length
  set k := fs.length
  have h16P : 16 * P ≤ 9 * sigP := by
    rw [hP_eq, hsigP_eq]
    have h5 : 6 * 5 ^ b ≤ 5 * powSum 5 b := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have : 5 ^ (b' + 1) + 5 ^ b' ≤ powSum 5 (b' + 1) := by
        rw [powSum_succ]
        cases b' with
        | zero => simp [powSum_zero]
        | succ j => rw [powSum_succ]; omega
      rw [pow_succ'] at this ⊢; omega
    have hfs_le : prodVal fs ≤ sigVal fs := prodVal_le_sigVal fs
    have h1 : 16 * (27 * 5 ^ b) ≤ 9 * (40 * powSum 5 b) := by omega
    calc 16 * (27 * 5 ^ b * prodVal fs) = 16 * (27 * 5 ^ b) * prodVal fs := by ring
      _ ≤ 9 * (40 * powSum 5 b) * sigVal fs := Nat.mul_le_mul h1 hfs_le
      _ = 9 * (40 * powSum 5 b * sigVal fs) := by ring
  have hpj_lo : (7 * sigP) / 80 + 1 ≤ pj := by omega
  set pjMin := (7 * sigP) / 80 + 1
  have hpj_ge2 : 2 ≤ pjMin := by
    have hPpos : 135 ≤ P := by
      rw [hP_eq]
      have h5 : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
      have hp : 1 ≤ prodVal fs := prodVal_pos (fun x hx => (hfs_fac x hx).1.pos)
      nlinarith
    omega
  -- Prove P * pjMin^r < 10^21
  have hrem_pow : pjMin ^ r ≤ prodVal rem := by
    have h1 : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, pjMin ≤ x.1 ∧ 1 ≤ x.2) → pjMin ^ l.length ≤ prodVal l := by
      intro l hl
      induction l with
      | nil => simp [prodVal]
      | cons x tl ih =>
        simp only [List.length_cons, pow_succ', prodVal_cons]
        have hx := hl x (by simp)
        have hle1 : pjMin ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
        exact Nat.mul_le_mul hle1 (ih fun y hy => hl y (by simp [hy]))
    exact h1 rem (fun x hx => ⟨hpj_lo.trans (hpj_le x hx), (hrem_fac x hx).2⟩)
  have hP_pj_lt : P * pjMin ^ r < 10 ^ 21 := by
    have h1 : P * pjMin ^ r ≤ P * prodVal rem := Nat.mul_le_mul_left P hrem_pow
    omega
  -- Prove sigP * pjMin^r > 2 * P * (pjMin - 1)^r
  have hceil : (pjMin - 1) ^ r * sigVal rem < pjMin ^ r * prodVal rem := by
    have hfa : List.Forall₂ (· ≤ ·) (List.replicate r pjMin) (rem.map Prod.fst) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [r], fun i h1 h2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_replicate, List.getElem_map]
      exact hpj_lo.trans (hpj_le _ (List.getElem_mem _))
    have hne : List.replicate r pjMin ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [r] at this
      exact hrem_ne this
    have hlt := ceiling_list_lt hne (fun y hy => by
      rw [List.mem_replicate] at hy; omega) hfa
    simpa [List.map_replicate, List.prod_replicate] using hlt
  have hsig_n : sigma 1 n = sigP * sigVal rem := by
    have hcop_A : Nat.Coprime (27 * 5 ^ b) (prodVal fs) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxp := (hfs_fac x hx).1
      have hx11 := (hfs_fac x hx).2.1
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes (by decide : Nat.Prime 3) hxp).mpr (by omega)).pow_left 3
      · exact ((Nat.coprime_primes (by decide : Nat.Prime 5) hxp).mpr (by omega)).pow_left b
    have hsigP_actual : sigma 1 P = sigP := by
      rw [hP_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_A,
        sigma_27_five_pow b, ← sigVal_eq_sigma_prodVal hfs_pw (fun x hx => (hfs_fac x hx).1),
        hsigP_eq]
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_Prem, hsigP_actual,
      sigVal_eq_sigma_prodVal hrem_pw (fun x hx => (hrem_fac x hx).1)]
  have hab_n : 2 * (P * prodVal rem) < sigP * sigVal rem := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsig_n, hn_eq] at h
    exact h
  have hAb_pj : 2 * P * (pjMin - 1) ^ r < sigP * pjMin ^ r := by
    have h1 : 2 * (P * prodVal rem) * (pjMin - 1) ^ r < (sigP * sigVal rem) * (pjMin - 1) ^ r :=
      Nat.mul_lt_mul_of_pos_right hab_n (pow_pos (by omega) r)
    have h2 : sigP * ((pjMin - 1) ^ r * sigVal rem) < sigP * (pjMin ^ r * prodVal rem) := by
      have hsigP_pos : 0 < sigP := by
        rw [hsigP_eq]
        exact Nat.mul_pos (Nat.mul_pos (by decide) (powSum_pos 5 b)) (sigVal_pos fs)
      exact Nat.mul_lt_mul_of_pos_left hceil hsigP_pos
    have h3 : (2 * P * (pjMin - 1) ^ r) * prodVal rem < (sigP * pjMin ^ r) * prodVal rem := by
      calc (2 * P * (pjMin - 1) ^ r) * prodVal rem
          = 2 * (P * prodVal rem) * (pjMin - 1) ^ r := by ring
        _ < (sigP * sigVal rem) * (pjMin - 1) ^ r := h1
        _ = sigP * ((pjMin - 1) ^ r * sigVal rem) := by ring
        _ < sigP * (pjMin ^ r * prodVal rem) := h2
        _ = (sigP * pjMin ^ r) * prodVal rem := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  -- Prefix deficiency: for every pref ++ suf = fs, 27 * 5^b * prodVal pref is a proper divisor of n
  have hdef_pref : ∀ pref suf, fs = pref ++ suf →
      40 * powSum 5 b * sigVal pref < 2 * (27 * 5 ^ b * prodVal pref) := by
    intro pref suf hsplit
    set d := 27 * 5 ^ b * prodVal pref
    have hd_dvd : d ∣ n := by
      have h1 : prodVal fs = prodVal pref * prodVal suf := by
        rw [hsplit]; simp [prodVal, List.map_append, List.prod_append]
      exact ⟨prodVal suf * prodVal rem, by rw [hn_eq, hP_eq, h1]; dsimp [d]; ring⟩
    have hrem_gt1 : 1 < prodVal rem := by
      obtain ⟨y, tl, hy⟩ := List.exists_cons_of_ne_nil hrem_ne
      rw [hy, prodVal_cons]
      have hyf := hrem_fac y (by rw [hy]; simp)
      have h2 : 2 ≤ y.1 ^ y.2 := le_trans hyf.1.two_le (Nat.le_self_pow (by omega) y.1)
      have htl : 1 ≤ prodVal tl := prodVal_pos (fun z hz => (hrem_fac z (by rw [hy]; simp [hz])).1.pos)
      nlinarith
    have hd_pos : 0 < d := by
      have : 0 < prodVal pref := prodVal_pos (fun z hz => (hfs_fac z (by rw [hsplit]; simp [hz])).1.pos)
      dsimp [d]; positivity
    have hsuf_pos : 0 < prodVal suf :=
      prodVal_pos (fun z hz => (hfs_fac z (by rw [hsplit]; simp [hz])).1.pos)
    have hd_lt : d < n := by
      have h1 : prodVal fs = prodVal pref * prodVal suf := by
        rw [hsplit]; simp [prodVal, List.map_append, List.prod_append]
      have hn_d : n = d * (prodVal suf * prodVal rem) := by rw [hn_eq, hP_eq, h1]; dsimp [d]; ring
      have hmul : 1 < prodVal suf * prodVal rem := by nlinarith only [hsuf_pos, hrem_gt1]
      rw [hn_d]
      nlinarith only [hd_pos, hmul]
    have hdef_d := deficient_sigma hd_pos.ne' (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
    have hcop_d : Nat.Coprime (27 * 5 ^ b) (prodVal pref) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := hfs_fac x (by rw [hsplit]; simp [hx])
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes (by decide : Nat.Prime 3) hxf.1).mpr (by omega)).pow_left 3
      · exact ((Nat.coprime_primes (by decide : Nat.Prime 5) hxf.1).mpr (by omega)).pow_left b
    have hpw_pref : pref.Pairwise (fun x y => x.1 < y.1) := by
      rw [hsplit, List.pairwise_append] at hfs_pw; exact hfs_pw.1
    have hpr_pref : ∀ x ∈ pref, x.1.Prime := fun x hx => (hfs_fac x (by rw [hsplit]; simp [hx])).1
    rw [show d = 27 * 5 ^ b * prodVal pref from rfl,
      isMultiplicative_sigma.map_mul_of_coprime hcop_d,
      sigma_27_five_pow b, ← sigVal_eq_sigma_prodVal hpw_pref hpr_pref] at hdef_d
    exact hdef_d
  -- Bound P using 7*P < 45*pjMin and P * pjMin^r < 10^21
  have h7P : 7 * P ≤ 45 * pjMin := by
    have : 7 * (16 * P) ≤ 7 * (9 * sigP) := Nat.mul_le_mul_left 7 h16P
    have : 7 * sigP < 80 * pjMin := by omega
    nlinarith
  have hpow_P : 7 ^ r * P ^ (r + 1) < 45 ^ r * 10 ^ 21 := by
    have h1 : (7 * P) ^ r ≤ (45 * pjMin) ^ r := Nat.pow_le_pow_left h7P r
    rw [mul_pow, mul_pow] at h1
    have h2 : P * (7 ^ r * P ^ r) ≤ P * (45 ^ r * pjMin ^ r) := Nat.mul_le_mul_left P h1
    have h3 : 45 ^ r * (P * pjMin ^ r) < 45 ^ r * 10 ^ 21 :=
      Nat.mul_lt_mul_of_pos_left hP_pj_lt (by positivity)
    calc 7 ^ r * P ^ (r + 1) = P * (7 ^ r * P ^ r) := by rw [pow_succ']; ring
      _ ≤ P * (45 ^ r * pjMin ^ r) := h2
      _ = 45 ^ r * (P * pjMin ^ r) := by ring
      _ < 45 ^ r * 10 ^ 21 := h3
  -- Dispatch to the 4 kernel-verified cases
  have hleaf : checkPrefixLeaf r P sigP = true := by
    have hb_split : b = 1 + (b - 1) := by omega
    rw [hP_eq, hsigP_eq, hb_split]
    rw [hb_split] at hdef_pref
    rcases hkr with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
    · have hP_le : P ≤ 14908 := by
        by_contra! hgt
        have h1 : 14909 ≤ P := by omega
        have h2 : 14909 ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left h1 6
        rw [hr] at hpow_P
        norm_num at hpow_P h2
        omega
      rw [hr]
      exact checkPrefixFivePow_sound 8 1 (by omega) checkPrefix_j4 (b - 1) fs hk hfs_pw hfs_fac
        (by rw [← hb_split, ← hP_eq]; exact hP_le) hdef_pref
    · have hP_le : P ≤ 70224 := by
        by_contra! hgt
        have h1 : 70225 ≤ P := by omega
        have h2 : 70225 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left h1 5
        rw [hr] at hpow_P
        norm_num at hpow_P h2
        omega
      rw [hr]
      exact checkPrefixFivePow_sound 8 1 (by omega) checkPrefix_j5 (b - 1) fs hk hfs_pw hfs_fac
        (by rw [← hb_split, ← hP_eq]; exact hP_le) hdef_pref
    · have hP_le : P ≤ 717936 := by
        by_contra! hgt
        have h1 : 717937 ≤ P := by omega
        have h2 : 717937 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left h1 4
        rw [hr] at hpow_P
        norm_num at hpow_P h2
        omega
      rw [hr]
      exact checkPrefixFivePow_sound 8 1 (by omega) checkPrefix_j6 (b - 1) fs hk hfs_pw hfs_fac
        (by rw [← hb_split, ← hP_eq]; exact hP_le) hdef_pref
    · have hP_le : P ≤ 34573470 := by
        by_contra! hgt
        have h1 : 34573471 ≤ P := by omega
        have h2 : 34573471 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left h1 3
        rw [hr] at hpow_P
        norm_num at hpow_P h2
        omega
      rw [hr]
      exact checkPrefixFivePow_sound 8 1 (by omega) checkPrefix_j7 (b - 1) fs hk hfs_pw hfs_fac
        (by rw [← hb_split, ← hP_eq]; exact hP_le) hdef_pref
  unfold checkPrefixLeaf at hleaf
  dsimp only at hleaf
  dsimp only [pjMin] at hP_pj_lt hAb_pj
  rw [if_neg (not_le_of_gt hP_pj_lt)] at hleaf
  simp only [decide_eq_true_eq] at hleaf
  omega

/- Part 6: Final assembly -/

private lemma close_with_base {n b A : ℕ} {Bfs : List (ℕ × ℕ)} {p8 e8 : ℕ}
    (hbound : n < 10 ^ 21) (_ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hb : 1 ≤ b)
    (h135A : 135 ∣ A) (h5sigA : 5 ∣ sigma 1 A) (h16A : 16 * A ≤ 9 * sigma 1 A)
    (hcovA : Covers5 A.properDivisors (sigma 1 A - A))
    (hA_form : ∃ Afs : List (ℕ × ℕ),
      A = 27 * 5 ^ b * prodVal Afs ∧
      sigma 1 A = 40 * powSum 5 b * sigVal Afs ∧
      (Afs ++ Bfs).length = 5 ∧
      (Afs ++ Bfs).Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ Afs ++ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2))
    (hp8 : p8.Prime) (he8 : 1 ≤ e8)
    (hp8_gt : ∀ x ∈ Bfs, x.1 < p8)
    (hcop_Ap8 : Nat.Coprime A p8)
    (hcop_AB : Nat.Coprime A (prodVal Bfs))
    (hn_eq : n = A * prodVal Bfs * p8 ^ e8)
    (hfirst : ∀ x tl, Bfs = x :: tl →
      (∃ Afs : List (ℕ × ℕ), A = 27 * 5 ^ b * prodVal Afs ∧ Afs = []) →
      5 * x.1 ≤ (sigma 1 A - A) + 5) :
    n.Pseudoperfect := by
  obtain ⟨Afs, hA_prod, hA_sig, hAB_len, hAB_pw, hAB_fac⟩ := hA_form
  have hA_pos : 0 < A := by
    rw [hA_prod]
    have hAp := prodVal_pos (fs := Afs) (fun x hx => (hAB_fac x (List.mem_append_left _ hx)).1.pos)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) hAp
  have h5L : 5 ∣ sigma 1 A - A := by
    obtain ⟨u, hu⟩ := h5sigA
    obtain ⟨v, hv⟩ : 5 ∣ A := (by decide : 5 ∣ 135).trans h135A
    exact ⟨u - v, by omega⟩
  set L := sigma 1 A - A
  have h7sigA : 7 * sigma 1 A ≤ 16 * L := by
    have : A ≤ sigma 1 A := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hA_pos.ne'⟩)
    dsimp [L]; omega
  -- Lift Covers5 across all of Bfs using no_bad_prefix_step whenever pref is nonempty
  have hB_pw : Bfs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hAB_pw).2.1
  have hB_fac : ∀ x ∈ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 :=
    fun x hx => hAB_fac x (by simp [hx])
  have hlift_B : ∀ (pre suf : List (ℕ × ℕ)), Bfs = pre ++ suf →
      ∃ S ⊆ (A * prodVal pre).properDivisors, Covers5 S (L * sigVal pre) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨A.properDivisors, by simp [prodVal], by simpa [sigVal] using hcovA⟩
    | append_singleton pre x ih =>
      intro suf hsplit
      have hsplit' : Bfs = pre ++ (x :: suf) := by simpa [List.append_assoc] using hsplit
      obtain ⟨S, hS_sub, hS_cov⟩ := ih (x :: suf) hsplit'
      have hx_mem : x ∈ Bfs := by rw [hsplit']; simp
      have hxf := hB_fac x hx_mem
      have hcop_pre_x : Nat.Coprime (A * prodVal pre) x.1 := by
        apply Nat.Coprime.mul_left
        · have hdvd : x.1 ∣ prodVal Bfs := by
            rw [hsplit']; simp only [prodVal, List.map_append, List.map_cons,
              List.prod_append, List.prod_cons]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self x.1 (by omega)) _) _
          exact hcop_AB.coprime_dvd_right hdvd
        · apply Nat.Coprime.symm
          apply coprime_of_lt_primes
          intro y hy
          have hy_lt : y.1 < x.1 := by
            rw [hsplit', List.pairwise_append] at hB_pw
            exact hB_pw.2.2 y hy x (by simp)
          exact (Nat.coprime_primes hxf.1 (hB_fac y (by rw [hsplit']; simp [hy])).1).mpr
            (ne_of_gt hy_lt)
      -- Prove 5 * x.1 ≤ L * sigVal pre + 5
      have hstep_x : 5 * x.1 ≤ L * sigVal pre + 5 := by
        by_cases hpre0 : (Afs ++ pre).length = 0
        · have hAfs0 : Afs = [] := by
            rw [List.length_append] at hpre0
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hpre_nil : pre = [] := by
            rw [List.length_append] at hpre0
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hpre_nil
          simp only [List.nil_append] at hsplit'
          simpa [sigVal] using hfirst x suf hsplit' ⟨Afs, hA_prod, hAfs0⟩
        · by_contra! hgt
          set P := A * prodVal pre
          set sigP := sigma 1 A * sigVal pre
          have hP_eq : P = 27 * 5 ^ b * prodVal (Afs ++ pre) := by
            dsimp [P]; rw [hA_prod]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hsigP_eq : sigP = 40 * powSum 5 b * sigVal (Afs ++ pre) := by
            dsimp [sigP]; rw [hA_sig]; simp [sigVal, List.map_append, List.prod_append, mul_assoc]
          have h7sigP : 7 * sigP < 80 * x.1 := by
            have : 7 * sigP ≤ 16 * (L * sigVal pre) := by
              dsimp [sigP]
              calc 7 * (sigma 1 A * sigVal pre) = (7 * sigma 1 A) * sigVal pre := by ring
                _ ≤ (16 * L) * sigVal pre := Nat.mul_le_mul_right _ h7sigA
                _ = 16 * (L * sigVal pre) := by ring
            omega
          set rem := (x :: suf) ++ [(p8, e8)]
          have hrem_def : rem = (x :: suf) ++ [(p8, e8)] := rfl
          have hn_rem : n = P * prodVal rem := by
            rw [hn_eq, hsplit', hrem_def]
            dsimp [P]
            simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hAp_pw : (Afs ++ pre).Pairwise (fun u v => u.1 < v.1) := by
            have h := hAB_pw
            rw [hsplit', ← List.append_assoc, List.pairwise_append] at h
            exact h.1
          have hrem_pw : rem.Pairwise (fun u v => u.1 < v.1) := by
            rw [hrem_def, List.pairwise_append]
            refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
            · rw [hsplit', List.pairwise_append] at hB_pw; exact hB_pw.2.1
            · intro y hy z hz
              simp only [List.mem_singleton] at hz; subst hz
              exact hp8_gt y (by rw [hsplit']; exact List.mem_append_right _ hy)
          have hrem_fac : ∀ y ∈ rem, y.1.Prime ∧ 1 ≤ y.2 := by
            intro y hy
            rw [hrem_def, List.mem_append, List.mem_singleton] at hy
            rcases hy with h1 | rfl
            · have hf := hB_fac y (by rw [hsplit']; exact List.mem_append_right _ h1); exact ⟨hf.1, hf.2.2⟩
            · exact ⟨hp8, he8⟩
          have hx_le : ∀ y ∈ rem, x.1 ≤ y.1 := by
            intro y hy
            rw [hrem_def, List.mem_append, List.mem_cons, List.mem_singleton] at hy
            rcases hy with (rfl | h1) | rfl
            · exact le_rfl
            · rw [hsplit', List.pairwise_append] at hB_pw
              exact le_of_lt ((List.pairwise_cons.mp hB_pw.2.1).1 y h1)
            · exact le_of_lt (hp8_gt x hx_mem)
          have hcop_Prem : Nat.Coprime P (prodVal rem) := by
            apply coprime_of_lt_primes
            intro y hy
            apply Nat.Coprime.mul_left
            · have hy' := hy
              rw [hrem_def, List.mem_append, List.mem_singleton] at hy'
              rcases hy' with h1 | rfl
              · have hdvd : y.1 ∣ prodVal Bfs := by
                  rw [hsplit']; simp only [prodVal, List.map_append, List.prod_append]
                  have hdiv : y.1 ^ y.2 ∣ prodVal (x :: suf) := dvd_prodVal_of_mem h1
                  exact dvd_mul_of_dvd_right ((dvd_pow_self y.1 (by have := (hB_fac y (by rw [hsplit']; exact List.mem_append_right _ h1)).2.2; omega)).trans hdiv) _
                exact hcop_AB.coprime_dvd_right hdvd
              · exact hcop_Ap8
            · apply Nat.Coprime.symm
              apply coprime_of_lt_primes
              intro z hz
              have hlt : z.1 < y.1 := by
                have hy' := hy
                rw [hrem_def, List.mem_append, List.mem_singleton] at hy'
                rcases hy' with h1 | rfl
                · rw [hsplit', List.pairwise_append] at hB_pw
                  exact hB_pw.2.2 z hz y h1
                · exact hp8_gt z (by rw [hsplit']; exact List.mem_append_left _ hz)
              exact (Nat.coprime_primes (hrem_fac y hy).1 (hB_fac z (by rw [hsplit']; exact List.mem_append_left _ hz)).1).mpr
                (ne_of_gt hlt)
          have hlen_sum : (Afs ++ pre).length + rem.length = 6 := by
            have h1 : (Afs ++ Bfs).length = (Afs ++ pre).length + (x :: suf).length := by
              rw [hsplit', ← List.append_assoc, List.length_append]
            rw [hrem_def]
            simp only [List.length_append, List.length_cons, List.length_nil] at h1 hAB_len ⊢
            omega
          have hrem_len : 2 ≤ rem.length := by
            rw [hrem_def, List.length_append, List.length_cons, List.length_singleton]
            omega
          have hkr : ((Afs ++ pre).length = 1 ∧ rem.length = 5) ∨
              ((Afs ++ pre).length = 2 ∧ rem.length = 4) ∨
              ((Afs ++ pre).length = 3 ∧ rem.length = 3) ∨
              ((Afs ++ pre).length = 4 ∧ rem.length = 2) := by omega
          exact no_bad_prefix_step hbound ha hprim hb hP_eq hsigP_eq hn_rem hcop_Prem
            (by rw [hrem_def]; simp) hrem_pw hrem_fac hx_le h7sigP hAp_pw
            (fun y hy => hAB_fac y (by rw [hsplit', ← List.append_assoc]; exact List.mem_append_left _ hy)) hkr
      have hApre_pos : 0 < A * prodVal pre :=
        Nat.mul_pos hA_pos (prodVal_pos fun y hy => (hB_fac y (by rw [hsplit']; simp [hy])).1.pos)
      obtain ⟨S', hS'_sub, hS'_cov⟩ := covers5_mul_prime_pow hApre_pos hxf.1 hcop_pre_x
        (dvd_mul_of_dvd_left h5L _) hS_sub hS_cov hstep_x
      refine ⟨S', ?_, ?_⟩
      · simpa [prodVal, List.map_append, List.prod_append, mul_assoc] using hS'_sub
      · simpa [sigVal, List.map_append, List.prod_append, mul_assoc] using hS'_cov
  -- Now we have Covers5 S_P (L * sigVal Bfs) on P = A * prodVal Bfs!
  obtain ⟨SP, hSP_sub, hSP_cov⟩ := hlift_B Bfs [] (by simp)
  set P := A * prodVal Bfs
  have hP_pos : 0 < P :=
    Nat.mul_pos hA_pos (prodVal_pos fun x hx => (hB_fac x hx).1.pos)
  have hcop_Pp8 : Nat.Coprime P p8 := by
    apply Nat.Coprime.mul_left hcop_Ap8
    apply Nat.Coprime.symm
    apply coprime_of_lt_primes
    intro y hy
    exact (Nat.coprime_primes hp8 (hB_fac y hy).1).mpr (ne_of_gt (hp8_gt y hy))
  have hsig_P : sigma 1 P = sigma 1 A * sigVal Bfs := by
    rw [show P = A * prodVal Bfs from rfl,
      isMultiplicative_sigma.map_mul_of_coprime hcop_AB,
      sigVal_eq_sigma_prodVal hB_pw (fun x hx => (hB_fac x hx).1)]
  have hsig_n : sigma 1 n = sigma 1 P * powSum p8 e8 := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime (hcop_Pp8.pow_right e8),
      sigma_one_apply_prime_pow hp8]
    rfl
  have h5_D : 5 ∣ sigma 1 n - 2 * n := by
    have h5n : 5 ∣ n := ((by decide : 5 ∣ 135).trans h135A).trans
      ⟨prodVal Bfs * p8 ^ e8, by rw [hn_eq]; ring⟩
    have h5sig : 5 ∣ sigma 1 n := by
      rw [hsig_n, hsig_P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5sigA _) _
    obtain ⟨u, hu⟩ := h5sig
    obtain ⟨v, hv⟩ := h5n
    exact ⟨u - 2 * v, by omega⟩
  have hAb_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  -- Split on whether 5 * p8 ≤ L * sigVal Bfs + 5
  by_cases hstep8 : 5 * p8 ≤ L * sigVal Bfs + 5
  · obtain ⟨Sn, hSn_sub, hSn_cov⟩ := covers5_mul_prime_pow hP_pos hp8 hcop_Pp8
      (dvd_mul_of_dvd_left h5L _) hSP_sub hSP_cov hstep8
    rw [← hn_eq] at hSn_sub
    -- Show sigma 1 n - 2 * n ≤ L * sigVal Bfs * powSum p8 e8
    set Bfull := prodVal Bfs * p8 ^ e8
    have hBfull_pos : 0 < Bfull :=
      Nat.mul_pos (prodVal_pos fun x hx => (hB_fac x hx).1.pos) (pow_pos hp8.pos _)
    have hBfull_mem : Bfull ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨A, by rw [hn_eq]; dsimp [Bfull]; ring⟩, ?_⟩
      have hA_gt1 : 1 < A := by
        have := Nat.le_of_dvd hA_pos h135A; omega
      have hnAB : n = A * Bfull := by rw [hn_eq]; dsimp [Bfull]; ring
      rw [hnAB]; nlinarith only [hA_gt1, hBfull_pos]
    have hBfull_def : sigma 1 Bfull < 2 * Bfull :=
      deficient_sigma hBfull_pos.ne' (hprim Bfull hBfull_mem)
    have hcop_Bp8 : Nat.Coprime (prodVal Bfs) (p8 ^ e8) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply coprime_of_lt_primes
      intro y hy
      exact (Nat.coprime_primes hp8 (hB_fac y hy).1).mpr (ne_of_gt (hp8_gt y hy))
    have hsig_Bfull : sigma 1 Bfull = sigVal Bfs * powSum p8 e8 := by
      rw [show Bfull = prodVal Bfs * p8 ^ e8 from rfl,
        isMultiplicative_sigma.map_mul_of_coprime hcop_Bp8,
        sigVal_eq_sigma_prodVal hB_pw (fun x hx => (hB_fac x hx).1),
        sigma_one_apply_prime_pow hp8]
      rfl
    have hD_le : sigma 1 n - 2 * n ≤ L * sigVal Bfs * powSum p8 e8 := by
      have h1 : A * sigma 1 Bfull < 2 * (A * Bfull) := by nlinarith only [hBfull_def, hA_pos]
      have hnAB : n = A * Bfull := by rw [hn_eq]; dsimp [Bfull]; ring
      have hsn : sigma 1 n = sigma 1 A * sigma 1 Bfull := by
        rw [hsig_n, hsig_P, hsig_Bfull]; ring
      have hA_le : A ≤ sigma 1 A := by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hA_pos.ne'⟩)
      have hL_eq : L * sigVal Bfs * powSum p8 e8 = sigma 1 A * sigma 1 Bfull - A * sigma 1 Bfull := by
        rw [mul_assoc, ← hsig_Bfull]
        calc L * sigma 1 Bfull = (sigma 1 A - A) * sigma 1 Bfull := rfl
          _ = sigma 1 A * sigma 1 Bfull - A * sigma 1 Bfull := Nat.sub_mul _ _ _
      rw [hL_eq, hsn, hnAB]
      omega
    obtain ⟨s, hs, hsum⟩ := hSn_cov (sigma 1 n - 2 * n) hD_le h5_D
    exact pseudo_of_excess ha.pos (hs.trans hSn_sub) (by omega)
  · -- Case 5 * p8 > L * sigVal Bfs + 5: analytical close!
    push Not at hstep8
    have hP_mem : P ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      have hp8_gt1 : 1 < p8 ^ e8 := lt_of_lt_of_le hp8.one_lt (Nat.le_self_pow (by omega) p8)
      exact ⟨⟨p8 ^ e8, by rw [hn_eq]⟩, by rw [hn_eq]; nlinarith only [hP_pos, hp8_gt1]⟩
    have hP_def : sigma 1 P < 2 * P := deficient_sigma hP_pos.ne' (hprim P hP_mem)
    set g := 2 * P - sigma 1 P
    have hg_pos : 1 ≤ g := by omega
    have h10g : 10 ∣ g := by
      have h2g : 2 ∣ g := by
        have h2sigP : 2 ∣ sigma 1 P := by
          rw [hsig_P, hA_sig]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 40) _) _) _
        obtain ⟨u, hu⟩ := h2sigP
        exact ⟨P - u, by omega⟩
      have h5g : 5 ∣ g := by
        have h5P : 5 ∣ P := ((by decide : 5 ∣ 135).trans h135A).trans ⟨prodVal Bfs, rfl⟩
        have h5sigP : 5 ∣ sigma 1 P := by
          rw [hsig_P]; exact dvd_mul_of_dvd_left h5sigA _
        obtain ⟨u, hu⟩ := h5P
        obtain ⟨v, hv⟩ := h5sigP
        exact ⟨2 * u - v, by omega⟩
      exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2g h5g
    have h7sigP : 7 * sigma 1 P < 80 * p8 := by
      have : 7 * sigma 1 P ≤ 16 * (L * sigVal Bfs) := by
        rw [hsig_P]
        calc 7 * (sigma 1 A * sigVal Bfs) = (7 * sigma 1 A) * sigVal Bfs := by ring
          _ ≤ (16 * L) * sigVal Bfs := Nat.mul_le_mul_right _ h7sigA
          _ = 16 * (L * sigVal Bfs) := by ring
      omega
    have h16P : 16 * P ≤ 9 * sigma 1 P := by
      rw [hsig_P, show P = A * prodVal Bfs from rfl]
      have hB_le : prodVal Bfs ≤ sigVal Bfs := prodVal_le_sigVal Bfs
      calc 16 * (A * prodVal Bfs) = 16 * A * prodVal Bfs := by ring
        _ ≤ 9 * sigma 1 A * sigVal Bfs := Nat.mul_le_mul h16A hB_le
        _ = 9 * (sigma 1 A * sigVal Bfs) := by ring
    have hgp8 : g * p8 < 2 * P := by
      have hceil := powSum_ceiling hp8.two_le (le_refl p8) (e := e8)
      have h1 : 2 * (P * p8 ^ e8) * (p8 - 1) < sigma 1 P * (powSum p8 e8 * (p8 - 1)) := by
        rw [hsig_n, hn_eq] at hAb_n
        have := Nat.mul_lt_mul_of_pos_right hAb_n (by have := hp8.two_le; omega : 0 < p8 - 1)
        linarith
      have h2 : sigma 1 P * ((p8 - 1) * powSum p8 e8) < sigma 1 P * (p8 * p8 ^ e8) :=
        Nat.mul_lt_mul_of_pos_left hceil (by omega)
      have h3 : (2 * P * (p8 - 1)) * p8 ^ e8 < (sigma 1 P * p8) * p8 ^ e8 := by
        calc (2 * P * (p8 - 1)) * p8 ^ e8 = 2 * (P * p8 ^ e8) * (p8 - 1) := by ring
          _ < sigma 1 P * (powSum p8 e8 * (p8 - 1)) := h1
          _ = sigma 1 P * ((p8 - 1) * powSum p8 e8) := by ring
          _ < sigma 1 P * (p8 * p8 ^ e8) := h2
          _ = (sigma 1 P * p8) * p8 ^ e8 := by ring
      have h4 : 2 * P * (p8 - 1) < sigma 1 P * p8 := Nat.lt_of_mul_lt_mul_right h3
      have h5 : 2 * P * (p8 - 1) + 2 * P = 2 * P * p8 := by
        have hp1 : p8 - 1 + 1 = p8 := by have := hp8.two_le; omega
        calc 2 * P * (p8 - 1) + 2 * P = 2 * P * (p8 - 1 + 1) := by ring
          _ = 2 * P * p8 := by rw [hp1]
      have h6 : g * p8 + sigma 1 P * p8 = 2 * P * p8 := by
        rw [← add_mul, Nat.sub_add_cancel hP_def.le]
      omega
    have hg10 : g = 10 := by
      obtain ⟨t, ht⟩ := h10g
      have ht_pos : 1 ≤ t := by omega
      have ht_lt : t < 2 := by
        by_contra! ht2
        have hg20 : 20 ≤ g := by omega
        have h1 : 20 * p8 < 2 * P := lt_of_le_of_lt (Nat.mul_le_mul_right p8 hg20) hgp8
        omega
      omega
    have he8_eq1 : e8 = 1 := by
      by_contra hne
      have he2 : 2 ≤ e8 := by omega
      -- P has 5 distinct prime factors >= 11, so prodVal (Afs ++ Bfs) >= 11*13*17*19*23 = 1062347
      have h5min : 1062347 ≤ prodVal (Afs ++ Bfs) := by
        have hfa : List.Forall₂ (· ≤ ·) [11, 13, 17, 19, 23] ((Afs ++ Bfs).map Prod.fst) := by
          have hcomp5 : primesComplete [11, 13, 17, 19, 23] = true := by decide +kernel
          have hpw' : ((Afs ++ Bfs).map Prod.fst).Pairwise (· < ·) := by
            rw [List.pairwise_map]; exact hAB_pw
          have hpr' : ∀ q ∈ (Afs ++ Bfs).map Prod.fst, q.Prime := by
            intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hAB_fac x hx).1
          have hhd : ∀ a ∈ ([11, 13, 17, 19, 23] : List ℕ).head?,
              ∀ c ∈ ((Afs ++ Bfs).map Prod.fst).head?, a ≤ c := by
            intro a ha c hc
            have ha11 : a = 11 := by simp at ha; exact ha.symm
            subst ha11
            cases hAB : Afs ++ Bfs with
            | nil => simp [hAB] at hc
            | cons x tl =>
              rw [hAB] at hc
              simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
              subst hc
              exact (hAB_fac x (by rw [hAB]; simp)).2.1
          have h := tail_bound_of_complete hcomp5 hpw' hpr' hhd
            (by rw [List.length_map, hAB_len]; decide)
          have htake : ([11, 13, 17, 19, 23] : List ℕ).take ((Afs ++ Bfs).map Prod.fst).length =
              [11, 13, 17, 19, 23] := by
            rw [List.length_map, hAB_len]; rfl
          rw [htake] at h
          exact h
        have h := prod_le_prodVal hfa (fun x hx => (hAB_fac x hx).2.2)
        norm_num at h
        exact h
      have hP_ge : 143416845 ≤ P := by
        have hP_full : P = 27 * 5 ^ b * prodVal (Afs ++ Bfs) := by
          dsimp [P]; rw [hA_prod]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
        rw [hP_full]
        have h5 : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
        nlinarith only [h5, h5min]
      have hp8_ge : 20000000 ≤ p8 := by omega
      have hsq : 400000000000000 ≤ p8 ^ e8 := by
        have h1 : 20000000 ^ 2 ≤ p8 ^ 2 := Nat.pow_le_pow_left hp8_ge 2
        have h2 : p8 ^ 2 ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he2
        norm_num at h1; omega
      have hn_ge : 143416845 * 400000000000000 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul hP_ge hsq
      norm_num at hn_ge hbound
      omega
    -- Now g = 10 and e8 = 1! Show D = sigma 1 n - 2 * n ≤ L * sigVal Bfs!
    have hD_le : sigma 1 n - 2 * n ≤ L * sigVal Bfs := by
      rw [hsig_n, hn_eq, he8_eq1, powSum_one, pow_one]
      have hsigP_eq : sigma 1 P = 2 * P - 10 := by omega
      have hD_eq : sigma 1 P * (1 + p8) - 2 * (P * p8) = 2 * P - 10 * p8 - 10 := by
        rw [hsigP_eq]
        have h2P : 10 ≤ 2 * P := by omega
        have hmul : (2 * P - 10) * (1 + p8) + 10 * (1 + p8) = 2 * P * (1 + p8) := by
          rw [← add_mul, Nat.sub_add_cancel h2P]
        have hexp1 : 2 * P * (1 + p8) = 2 * P + 2 * (P * p8) := by ring
        have hexp2 : 10 * (1 + p8) = 10 + 10 * p8 := by ring
        omega
      rw [hD_eq]
      have h7L : 7 * sigma 1 P ≤ 16 * (L * sigVal Bfs) := by
        rw [hsig_P]
        calc 7 * (sigma 1 A * sigVal Bfs) = (7 * sigma 1 A) * sigVal Bfs := by ring
          _ ≤ (16 * L) * sigVal Bfs := Nat.mul_le_mul_right _ h7sigA
          _ = 16 * (L * sigVal Bfs) := by ring
      omega
    obtain ⟨s, hs, hsum⟩ := hSP_cov (sigma 1 n - 2 * n) hD_le h5_D
    have hSP_n : SP ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hSP_sub hd)
      exact Nat.mem_properDivisors.mpr ⟨hdvd.trans ⟨p8 ^ e8, by rw [hn_eq]⟩,
        lt_of_lt_of_le hlt (by rw [hn_eq]; exact Nat.le_mul_of_pos_right P (pow_pos hp8.pos _))⟩
    exact pseudo_of_excess ha.pos (hs.trans hSP_n) (by omega)

private lemma prime_in_20_40 {p : ℕ} (hp : p.Prime) (h1 : 20 ≤ p) (h2 : p ≤ 40) :
    p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
  interval_cases p <;> first | decide | (norm_num at hp)

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 8) (h5 : 5 ∣ n)
    (he3 : n.factorization 3 = 3) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h27 : 27 ∣ n := (hp3.pow_dvd_iff_le_factorization (k := 3) hn0).mpr (by omega)
  have hnot7 : ¬ 7 ∣ n := by
    intro h7
    have h945 : 945 ∣ n :=
      (by decide : Nat.Coprime 27 35).mul_dvd_of_dvd_of_dvd h27
        ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7)
    have hne : 945 ≠ n := fun h => by
      have h945_pf : (945 : ℕ).primeFactors = {3, 5, 7} := by
        have h1 : (945 : ℕ) = 3 ^ 3 * (5 * 7) := by norm_num
        rw [h1, Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_pow 3 (by decide),
          hp3.primeFactors, hp5.primeFactors, (by decide : Nat.Prime 7).primeFactors]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have : (945 : ℕ).primeFactors.card = 3 := by rw [h945_pf]; decide
      rw [h] at this; omega
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos h945) hne
    have hdef := hprim 945 (Nat.mem_properDivisors.mpr ⟨h945, hlt⟩)
    have hab945 : (945 : ℕ).Abundant := by decide +kernel
    exact ((Nat.deficient_iff_not_abundant_and_not_perfect (by decide)).mp hdef).1 hab945
  -- Decompose sorted prime factors as [3, 5, p3, p4, p5, p6, p7, p8]
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 8 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 7 := by
    intro p hp
    have hmem := (Finset.mem_sort _).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)
    · rintro rfl; exact hnot7 hdvd
  rcases hps_eq : ps with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hps_eq] at hps_len
  rw [hps_eq] at hps_pw hps_mem
  have h3_in : 3 ∈ [q1, q2, p3, p4, p5, p6, p7, p8] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩)
  have h5_in : 5 ∈ [q1, q2, p3, p4, p5, p6, p7, p8] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩)
  have hq1_eq : q1 = 3 := by
    have hq1p := hps_mem q1 (by simp)
    have hq1_ge3 : 3 ≤ q1 := by
      have := hq1p.1.two_le; omega
    have hq1_le3 : q1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | htl
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 htl)
    omega
  subst hq1_eq
  have hpw2 := (List.pairwise_cons.mp hps_pw).2
  have hq2_eq : q2 = 5 := by
    have h3_lt_q2 : 3 < q2 := (List.pairwise_cons.mp hps_pw).1 q2 (by simp)
    have hq2p := hps_mem q2 (by simp)
    have hq2_ge5 : 5 ≤ q2 := by
      by_contra! hlt; interval_cases q2 <;> norm_num at hq2p
    have hq2_le5 : q2 ≤ 5 := by
      rcases List.mem_cons.mp h5_in with h | htl
      · omega
      · rcases List.mem_cons.mp htl with rfl | htl2
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 5 htl2)
    omega
  subst hq2_eq
  have hpw3 := (List.pairwise_cons.mp hpw2).2
  have hp3_ge11 : 11 ≤ p3 := by
    have h5_lt : 5 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
    have hp3p := hps_mem p3 (by simp)
    by_contra! hlt
    interval_cases p3 <;> first | omega | (have := hp3p.1; norm_num at this)
  -- Express n and sigma 1 n via the 8 prime powers
  set b := n.factorization 5
  have hb : 1 ≤ b := hp5.factorization_pos_of_dvd hn0 h5
  set tail6 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8)]
  have htail5_pw : ([(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
      (p6, n.factorization p6), (p7, n.factorization p7)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    have h6 : ([p3, p4, p5, p6, p7, p8] : List ℕ).Pairwise (· < ·) := hpw3
    have h5' : ([p3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·) := by
      have : [p3, p4, p5, p6, p7, p8] = [p3, p4, p5, p6, p7] ++ [p8] := rfl
      rw [this, List.pairwise_append] at h6
      exact h6.1
    simpa [List.pairwise_map] using h5'
  have htail6_pw : tail6.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail6, List.pairwise_map] using hpw3
  have htail6_fac : ∀ x ∈ tail6, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    have hpw_u := hpw3
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw_u
    have hcheck : ∀ q, q ∈ [p3, p4, p5, p6, p7, p8] → 11 ≤ q →
        q.Prime ∧ 11 ≤ q ∧ 1 ≤ n.factorization q := by
      intro q hq h11
      have hm := hps_mem q (by simp [hq])
      exact ⟨hm.1, h11, hm.1.factorization_pos_of_dvd hn0 hm.2.1⟩
    intro x hx
    simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck p3 (by simp) (by omega)
    · exact hcheck p4 (by simp) (by omega)
    · exact hcheck p5 (by simp) (by omega)
    · exact hcheck p6 (by simp) (by omega)
    · exact hcheck p7 (by simp) (by omega)
    · exact hcheck p8 (by simp) (by omega)
  have hn_full : n = 27 * 5 ^ b * prodVal tail6 := by
    have hprod := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have h1 : (ps.map fun p => p ^ n.factorization p).prod = n := by
      rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
      exact hprod
    rw [hps_eq] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, he3, mul_one] at h1
    have : 3 ^ 3 = 27 := by norm_num
    rw [this] at h1
    dsimp [tail6, prodVal, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  have hcop_27_5_tail6 : Nat.Coprime (27 * 5 ^ b) (prodVal tail6) := by
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail6_fac x hx
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 3
    · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
  have hsig_full : sigma 1 n = 40 * powSum 5 b * sigVal tail6 := by
    rw [hn_full, isMultiplicative_sigma.map_mul_of_coprime hcop_27_5_tail6,
      sigma_27_five_pow b, sigVal_eq_sigma_prodVal htail6_pw (fun x hx => (htail6_fac x hx).1)]
  -- Abundancy ceiling helper for tail6
  have hceil_contradict : ∀ (rs : List ℕ), rs.length = 6 →
      primesComplete rs = true →
      (∀ r ∈ rs, 2 ≤ r) →
      (∀ a ∈ rs.head?, a ≤ p3) →
      (40 * powSum 5 b) * rs.prod ≤ (2 * (27 * 5 ^ b)) * (rs.map (· - 1)).prod → False := by
    intro rs hlen hcomp hge2 hhd hle
    have hfa : List.Forall₂ (· ≤ ·) rs (tail6.map Prod.fst) := by
      have h := tail_bound_of_complete hcomp hpw3
        (fun q hq => (hps_mem q (by simp [hq])).1)
        (fun a ha c hc => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc; exact hhd a ha)
        (by simp [hlen])
      have htake : rs.take ([p3, p4, p5, p6, p7, p8] : List ℕ).length = rs := by
        rw [List.take_of_length_le (by simp [hlen])]
      rw [htake] at h
      exact h
    have hlt := ceiling_list_lt (by intro h0; simp [h0] at hlen) hge2 hfa
    have hAb : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_full, hn_full] at hAb
    have h1 : (40 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail6) <
        (40 * powSum 5 b) * (rs.prod * prodVal tail6) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (by decide) (powSum_pos 5 b))
    have h2 : (40 * powSum 5 b * rs.prod) * prodVal tail6 ≤
        (2 * (27 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail6 :=
      Nat.mul_le_mul_right _ hle
    have h3 : (40 * powSum 5 b * sigVal tail6) * (rs.map (· - 1)).prod <
        (2 * (27 * 5 ^ b * prodVal tail6)) * (rs.map (· - 1)).prod := by
      calc (40 * powSum 5 b * sigVal tail6) * (rs.map (· - 1)).prod
          = (40 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail6) := by ring
        _ < (40 * powSum 5 b) * (rs.prod * prodVal tail6) := h1
        _ = (40 * powSum 5 b * rs.prod) * prodVal tail6 := by ring
        _ ≤ (2 * (27 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail6 := h2
        _ = (2 * (27 * 5 ^ b * prodVal tail6)) * (rs.map (· - 1)).prod := by ring
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  set tail5 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7)]
  have htail5_sub : ∀ x ∈ tail5, x ∈ tail6 := fun x hx => List.mem_append_left _ hx
  have hp8_f := htail6_fac (p8, n.factorization p8) (by simp [tail6])
  have hp8_gt5 : ∀ x ∈ tail5, x.1 < p8 := by
    intro x hx
    have h := htail6_pw
    have : tail6 = tail5 ++ [(p8, n.factorization p8)] := rfl
    rw [this, List.pairwise_append] at h
    exact h.2.2 x hx (p8, n.factorization p8) (by simp)
  have hprod6_split : prodVal tail6 = prodVal tail5 * p8 ^ n.factorization p8 := by
    have : tail6 = tail5 ++ [(p8, n.factorization p8)] := rfl
    rw [this]; simp [prodVal, List.map_append, List.prod_append]
  -- Case split on b = 1 vs 2 ≤ b
  by_cases hb2 : 2 ≤ b
  · -- Case 1: b ≥ 2, base A = 27 * 5^b
    have hp3_le67 : p3 ≤ 67 := by
      by_contra! hgt
      have hp3_71 : 71 ≤ p3 := by
        have hpr := (htail6_fac (p3, n.factorization p3) (by simp [tail6])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have h5b : 4 * powSum 5 b < 5 * 5 ^ b := by
        have h := powSum_mul_sub_one 5 b (by decide)
        rw [pow_succ'] at h; omega
      have hconst : (40 * 5) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod ≤
          (2 * 27 * 4) * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod := by decide +kernel
      have hle : (40 * powSum 5 b) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod ≤
          (2 * (27 * 5 ^ b)) * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod := by
        have h1 : 4 * (40 * powSum 5 b) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod ≤
            (40 * 5) * 5 ^ b * ([71, 73, 79, 83, 89, 97] : List ℕ).prod :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (40 * 5) * 5 ^ b * ([71, 73, 79, 83, 89, 97] : List ℕ).prod ≤
            (2 * 27 * 4) * 5 ^ b * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod := by
          have hc := Nat.mul_le_mul_left (5 ^ b) hconst
          calc (40 * 5) * 5 ^ b * ([71, 73, 79, 83, 89, 97] : List ℕ).prod
              = 5 ^ b * ((40 * 5) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod) := by ring
            _ ≤ 5 ^ b * ((2 * 27 * 4) * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod) := hc
            _ = (2 * 27 * 4) * 5 ^ b * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod := by ring
        have h3 : 4 * ((40 * powSum 5 b) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod) ≤
            4 * ((2 * (27 * 5 ^ b)) * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod) := by
          calc 4 * ((40 * powSum 5 b) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod)
              = 4 * (40 * powSum 5 b) * ([71, 73, 79, 83, 89, 97] : List ℕ).prod := by ring
            _ ≤ (2 * 27 * 4) * 5 ^ b * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod := h1.trans h2
            _ = 4 * ((2 * (27 * 5 ^ b)) * (([71, 73, 79, 83, 89, 97] : List ℕ).map (· - 1)).prod) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      exact hceil_contradict [71, 73, 79, 83, 89, 97] rfl (by decide +kernel) (by decide)
        (fun a ha => by simp at ha; omega) hle
    have h5sigA : 5 ∣ sigma 1 (27 * 5 ^ b) := by
      rw [sigma_27_five_pow b]; exact dvd_mul_of_dvd_left (by decide : 5 ∣ 40) _
    have h16A : 16 * (27 * 5 ^ b) ≤ 9 * sigma 1 (27 * 5 ^ b) := by
      rw [sigma_27_five_pow b]
      have h5 : 6 * 5 ^ b ≤ 5 * powSum 5 b := by
        obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [hb']
        have : 5 ^ (b' + 1) + 5 ^ b' ≤ powSum 5 (b' + 1) := by
          rw [powSum_succ]
          cases b' with
          | zero => simp [powSum_zero]
          | succ j => rw [powSum_succ]; omega
        rw [pow_succ'] at this ⊢; omega
      omega
    have h135A : 135 ∣ 27 * 5 ^ b := by
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hb']
      exact ⟨5 ^ b', by rw [pow_succ']; ring⟩
    have hL565 : 565 ≤ sigma 1 (27 * 5 ^ b) - 27 * 5 ^ b := by
      rw [sigma_27_five_pow b]
      obtain ⟨k, hk⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
      rw [hk]
      have hps : 31 * 5 ^ k ≤ powSum 5 (k + 2) := by
        rw [powSum_succ, powSum_succ]
        have h0 : 5 ^ k ≤ powSum 5 k := by
          cases k with
          | zero => simp [powSum_zero]
          | succ j => rw [powSum_succ]; omega
        rw [pow_succ', pow_succ']
        omega
      have h5b : 5 ^ (k + 2) = 25 * 5 ^ k := by rw [pow_add]; ring
      rw [h5b]
      have : 1 ≤ 5 ^ k := pow_pos (by decide : 0 < 5) k
      omega
    have hcop_Ap8 : Nat.Coprime (27 * 5 ^ b) p8 := by
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left 3
      · exact ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega)).pow_left b
    have hcop_AB : Nat.Coprime (27 * 5 ^ b) (prodVal tail5) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail6_fac x (htail5_sub x hx)
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 3
      · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
    exact close_with_base (A := 27 * 5 ^ b) (Bfs := tail5) hbound ho ha hprim hb
      h135A h5sigA h16A (covers5_27_five_pow b hb)
      ⟨[], by simp [prodVal], by rw [sigma_27_five_pow b]; simp [sigVal],
        by simp [tail5], by simpa using htail5_pw,
        fun x hx => htail6_fac x (htail5_sub x hx)⟩
      hp8_f.1 hp8_f.2.2 hp8_gt5 hcop_Ap8 hcop_AB
      (by
        calc n = 27 * 5 ^ b * prodVal tail6 := hn_full
          _ = 27 * 5 ^ b * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [hprod6_split]
          _ = 27 * 5 ^ b * prodVal tail5 * p8 ^ n.factorization p8 := by ring)
      (fun x tl hxt _ => by
        have : x.1 = p3 := by
          have := congrArg (fun l => (l.map Prod.fst).head?) hxt
          simpa [tail5] using this.symm
        omega)
  · -- Case 2: b = 1 (135 || n)
    have hb1 : b = 1 := by omega
    rw [hb1, pow_one] at hn_full
    rw [hb1, powSum_one] at hsig_full
    rw [hb1, pow_one, powSum_one] at hceil_contradict
    have h135_eq : 27 * 5 = 135 := by norm_num
    have h240_eq : 40 * (1 + 5) = 240 := by norm_num
    have hp3_le41 : p3 ≤ 41 := by
      by_contra! hgt
      have hp3_43 : 43 ≤ p3 := by
        have hpr := (htail6_fac (p3, n.factorization p3) (by simp [tail6])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have hle : (40 * (1 + 5)) * ([43, 47, 53, 59, 61, 67] : List ℕ).prod ≤
          (2 * (27 * 5)) * (([43, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod := by
        decide +kernel
      exact hceil_contradict [43, 47, 53, 59, 61, 67] rfl (by decide +kernel) (by decide)
        (fun a ha => by simp at ha; omega) hle
    by_cases hp3_19 : p3 ≤ 19
    · -- Subcase 2a: b = 1, p3 ≤ 19, base A = 135
      have hcop_Ap8 : Nat.Coprime 135 p8 := by
        have : 135 = 3 ^ 3 * 5 := by norm_num
        rw [this]
        exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left 3)
          ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega))
      have hcop_AB : Nat.Coprime 135 (prodVal tail5) := by
        apply coprime_of_lt_primes
        intro x hx
        have hxf := htail6_fac x (htail5_sub x hx)
        have : 135 = 3 ^ 3 * 5 := by norm_num
        rw [this]
        exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 3)
          ((Nat.coprime_primes hp5 hxf.1).mpr (by omega))
      exact close_with_base (A := 135) (Bfs := tail5) hbound ho ha hprim hb
        dvd_rfl (by decide) (by decide) (by
          have : sigma 1 135 - 135 = 105 := by decide
          simpa [this] using covers5_135)
        ⟨[], by rw [hb1]; simp [prodVal], by rw [hb1, powSum_one]; simp [sigVal]; decide,
          by simp [tail5], by simpa using htail5_pw,
          fun x hx => htail6_fac x (htail5_sub x hx)⟩
        hp8_f.1 hp8_f.2.2 hp8_gt5 hcop_Ap8 hcop_AB
        (by
          calc n = 27 * 5 * prodVal tail6 := hn_full
            _ = 135 * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [h135_eq, hprod6_split]
            _ = 135 * prodVal tail5 * p8 ^ n.factorization p8 := by ring)
        (fun x tl hxt _ => by
          have : x.1 = p3 := by
            have := congrArg (fun l => (l.map Prod.fst).head?) hxt
            simpa [tail5] using this.symm
          have : sigma 1 135 - 135 = 105 := by decide
          omega)
    · by_cases hp3_41 : p3 = 41
      · -- Subcase 2c: b = 1, p3 = 41 -> p4 = 43, base A = 135 * 41^e3 * 43^e4
        have hp4_eq43 : p4 = 43 := by
          have hlt34 : p3 < p4 := (List.pairwise_cons.mp hpw3).1 p4 (by simp)
          by_contra hne43
          have hp4_47 : 47 ≤ p4 := by
            have hpr := (htail6_fac (p4, n.factorization p4) (by simp [tail6])).1
            by_contra! hlt
            interval_cases p4 <;> norm_num at hpr <;> omega
          have hfa : List.Forall₂ (· ≤ ·) [41, 47, 53, 59, 61, 67] (tail6.map Prod.fst) := by
            have hcomp5 : primesComplete [47, 53, 59, 61, 67] = true := by decide +kernel
            have hpw4 := (List.pairwise_cons.mp hpw3).2
            have h5 := tail_bound_of_complete hcomp5 hpw4
              (fun q hq => (hps_mem q (by simp [hq])).1)
              (fun a ha c hc => by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hc
                subst ha; subst hc; exact hp4_47)
              (by simp)
            simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero] at h5
            exact List.Forall₂.cons (by omega) h5
          have hlt := ceiling_list_lt (by simp) (by decide) hfa
          have hle : (40 * (1 + 5)) * ([41, 47, 53, 59, 61, 67] : List ℕ).prod ≤
              (2 * (27 * 5)) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod := by
            decide +kernel
          have hAb : 2 * n < sigma 1 n := by
            rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
          rw [hsig_full, hn_full] at hAb
          have h1 := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 40 * (1 + 5))
          have h2 := Nat.mul_le_mul_right (prodVal tail6) hle
          have h3 : (40 * (1 + 5) * sigVal tail6) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod <
              (2 * (27 * 5 * prodVal tail6)) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod := by
            calc (40 * (1 + 5) * sigVal tail6) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod
                = (40 * (1 + 5)) * ((([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod * sigVal tail6) := by ring
              _ < (40 * (1 + 5)) * (([41, 47, 53, 59, 61, 67] : List ℕ).prod * prodVal tail6) := h1
              _ = ((40 * (1 + 5)) * ([41, 47, 53, 59, 61, 67] : List ℕ).prod) * prodVal tail6 := by ring
              _ ≤ ((2 * (27 * 5)) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod) * prodVal tail6 := h2
              _ = (2 * (27 * 5 * prodVal tail6)) * (([41, 47, 53, 59, 61, 67] : List ℕ).map (· - 1)).prod := by ring
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        set e3 := n.factorization p3
        set e4 := n.factorization p4
        have he3_pos : 1 ≤ e3 := (htail6_fac (p3, e3) (by simp [tail6, e3])).2.2
        have he4_pos : 1 ≤ e4 := (htail6_fac (p4, e4) (by simp [tail6, e4])).2.2
        set A := 135 * 41 ^ e3 * 43 ^ e4
        set Bfs := [(p5, n.factorization p5), (p6, n.factorization p6), (p7, n.factorization p7)]
        have hBfs_sub5 : ∀ x ∈ Bfs, x ∈ tail5 := fun x hx => List.mem_append_right [(p3, e3), (p4, e4)] hx
        have hcop135_41 : Nat.Coprime 135 (41 ^ e3) := (by decide : Nat.Coprime 135 41).pow_right _
        have hcop_43 : Nat.Coprime (135 * 41 ^ e3) (43 ^ e4) :=
          (Nat.Coprime.mul_left (by decide) ((by decide : Nat.Coprime 41 43).pow_left _)).pow_right _
        have hsigA : sigma 1 A = 240 * powSum 41 e3 * powSum 43 e4 := by
          dsimp [A]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_43,
            isMultiplicative_sigma.map_mul_of_coprime hcop135_41,
            (by decide : sigma 1 135 = 240),
            sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
            sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
          rfl
        have h16A : 16 * A ≤ 9 * sigma 1 A := by
          rw [hsigA]; dsimp [A]
          have h1 : 41 ^ e3 ≤ powSum 41 e3 := by
            obtain ⟨k, hk⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
            rw [hk, powSum_succ]; omega
          have h2 : 43 ^ e4 ≤ powSum 43 e4 := by
            obtain ⟨k, hk⟩ : ∃ k, e4 = k + 1 := ⟨e4 - 1, by omega⟩
            rw [hk, powSum_succ]; omega
          have h3 := Nat.mul_le_mul h1 h2
          nlinarith only [h3]
        have hcop_Ap8 : Nat.Coprime A p8 := by
          have hp8_gt43 : 43 < p8 := by
            have := hp8_gt5 (p4, e4) (by simp [tail5, e4]); omega
          dsimp [A]
          have h135 : 135 = 3 ^ 3 * 5 := by norm_num
          rw [h135]
          refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
          · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left 3)
              ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega))
          · exact ((Nat.coprime_primes (by decide : Nat.Prime 41) hp8_f.1).mpr (by omega)).pow_left _
          · exact ((Nat.coprime_primes (by decide : Nat.Prime 43) hp8_f.1).mpr (by omega)).pow_left _
        have hcop_AB : Nat.Coprime A (prodVal Bfs) := by
          apply coprime_of_lt_primes
          intro x hx
          have hxf := htail6_fac x (htail5_sub x (hBfs_sub5 x hx))
          have hx_gt43 : 43 < x.1 := by
            have h := htail5_pw
            have : tail5 = [(p3, e3), (p4, e4)] ++ Bfs := rfl
            rw [this, List.pairwise_append] at h
            have := h.2.2 (p4, e4) (by simp) x hx
            omega
          dsimp [A]
          have h135 : 135 = 3 ^ 3 * 5 := by norm_num
          rw [h135]
          refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
          · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 3)
              ((Nat.coprime_primes hp5 hxf.1).mpr (by omega))
          · exact ((Nat.coprime_primes (by decide : Nat.Prime 41) hxf.1).mpr (by omega)).pow_left _
          · exact ((Nat.coprime_primes (by decide : Nat.Prime 43) hxf.1).mpr (by omega)).pow_left _
        exact close_with_base (A := A) (Bfs := Bfs) hbound ho ha hprim hb
          (by dsimp [A]; rw [mul_assoc]; exact dvd_mul_right 135 _)
          (by rw [hsigA]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 240) _) _)
          h16A (covers5_135_41_43 he3_pos he4_pos)
          ⟨[(p3, e3), (p4, e4)],
            by
              rw [hb1, hp3_41, hp4_eq43]; dsimp [A]
              simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              ring,
            by
              rw [hb1, hp3_41, hp4_eq43, hsigA, powSum_one]
              simp only [sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              ring,
            by simp [Bfs],
            by exact htail5_pw,
            fun x hx => htail6_fac x (htail5_sub x hx)⟩
          hp8_f.1 hp8_f.2.2 (fun x hx => hp8_gt5 x (hBfs_sub5 x hx))
          hcop_Ap8 hcop_AB
          (by
            calc n = 27 * 5 * prodVal tail6 := hn_full
              _ = 135 * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [h135_eq, hprod6_split]
              _ = A * prodVal Bfs * p8 ^ n.factorization p8 := by
                dsimp [A, tail5, Bfs, prodVal, e3, e4]
                rw [hp3_41, hp4_eq43]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                ring)
          (fun _ _ _ ⟨Afs, hAeq, hA0⟩ => by
            subst hA0
            simp only [prodVal, List.map_nil, List.prod_nil, mul_one, hb1, pow_one] at hAeq
            dsimp [A] at hAeq
            have h41 : 41 ≤ 41 ^ e3 := Nat.le_self_pow (by omega) 41
            have h43 : 43 ≤ 43 ^ e4 := Nat.le_self_pow (by omega) 43
            nlinarith only [hAeq, h41, h43])
      · -- Subcase 2b: b = 1, p3 ∈ {23, 29, 31, 37}, base A = 135 * p3^e3
        have hp3_cases : p3 = 23 ∨ p3 = 29 ∨ p3 = 31 ∨ p3 = 37 := by
          have hpr := (htail6_fac (p3, n.factorization p3) (by simp [tail6])).1
          exact prime_in_20_40 hpr (by omega) (by omega)
        set e3 := n.factorization p3
        have he3_pos : 1 ≤ e3 := (htail6_fac (p3, e3) (by simp [tail6, e3])).2.2
        have hp3_pr : p3.Prime := (htail6_fac (p3, e3) (by simp [tail6, e3])).1
        set A := 135 * p3 ^ e3
        set Bfs := [(p4, n.factorization p4), (p5, n.factorization p5),
          (p6, n.factorization p6), (p7, n.factorization p7)]
        have hBfs_sub5 : ∀ x ∈ Bfs, x ∈ tail5 := fun x hx => List.mem_cons_of_mem (p3, e3) hx
        have hcop135 : Nat.Coprime 135 (p3 ^ e3) := by
          have : Nat.Coprime 135 p3 := by rcases hp3_cases with h | h | h | h <;> rw [h] <;> decide
          exact this.pow_right _
        have hsigA : sigma 1 A = 240 * powSum p3 e3 := by
          dsimp [A]
          rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop135,
            sigma_135, sigma_one_apply_prime_pow hp3_pr]
          rfl
        have h16A : 16 * A ≤ 9 * sigma 1 A := by
          rw [hsigA]; dsimp [A]
          have h1 : p3 ^ e3 ≤ powSum p3 e3 := by
            obtain ⟨k, hk⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
            rw [hk, powSum_succ]; omega
          nlinarith only [h1]
        have hcop_Ap8 : Nat.Coprime A p8 := by
          have hp8_gt3 : p3 < p8 := hp8_gt5 (p3, e3) (by simp [tail5, e3])
          dsimp [A]
          have h135 : 135 = 3 ^ 3 * 5 := by norm_num
          rw [h135]
          refine Nat.Coprime.mul_left ?_ ?_
          · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left 3)
              ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega))
          · exact ((Nat.coprime_primes hp3_pr hp8_f.1).mpr (by omega)).pow_left _
        have hcop_AB : Nat.Coprime A (prodVal Bfs) := by
          apply coprime_of_lt_primes
          intro x hx
          have hxf := htail6_fac x (htail5_sub x (hBfs_sub5 x hx))
          have hx_gt3 : p3 < x.1 := by
            have h := htail5_pw
            have : tail5 = (p3, e3) :: Bfs := rfl
            rw [this] at h
            exact (List.pairwise_cons.mp h).1 x hx
          dsimp [A]
          have h135 : 135 = 3 ^ 3 * 5 := by norm_num
          rw [h135]
          refine Nat.Coprime.mul_left ?_ ?_
          · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 3)
              ((Nat.coprime_primes hp5 hxf.1).mpr (by omega))
          · exact ((Nat.coprime_primes hp3_pr hxf.1).mpr (by omega)).pow_left _
        exact close_with_base (A := A) (Bfs := Bfs) hbound ho ha hprim hb
          (dvd_mul_right 135 _)
          (by rw [hsigA]; exact dvd_mul_of_dvd_left (by decide : 5 ∣ 240) _)
          h16A (covers5_135_p_pow hp3_cases e3 he3_pos)
          ⟨[(p3, e3)],
            by
              rw [hb1]; dsimp [A]
              simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
            by
              rw [hb1, hsigA, powSum_one]
              simp only [sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
            by simp [Bfs],
            by exact htail5_pw,
            fun x hx => htail6_fac x (htail5_sub x hx)⟩
          hp8_f.1 hp8_f.2.2 (fun x hx => hp8_gt5 x (hBfs_sub5 x hx))
          hcop_Ap8 hcop_AB
          (by
            calc n = 27 * 5 * prodVal tail6 := hn_full
              _ = 135 * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [h135_eq, hprod6_split]
              _ = A * prodVal Bfs * p8 ^ n.factorization p8 := by
                dsimp [A, tail5, Bfs, prodVal, e3]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                ring)
          (fun _ _ _ ⟨Afs, hAeq, hA0⟩ => by
            subst hA0
            simp only [prodVal, List.map_nil, List.prod_nil, mul_one, hb1, pow_one] at hAeq
            dsimp [A] at hAeq
            have h23 : 23 ≤ p3 ^ e3 :=
              (by omega : 23 ≤ p3).trans (Nat.le_self_pow (by omega) p3)
            nlinarith only [hAeq, h23])

end Erdos470Card8V3Eq3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1.H1 := by
  intro n hbound ho ha hprim h3 hcard h5 he3
  exact Erdos470Card8V3Eq3.main_solution n hbound ho ha hprim h3 hcard h5 he3
