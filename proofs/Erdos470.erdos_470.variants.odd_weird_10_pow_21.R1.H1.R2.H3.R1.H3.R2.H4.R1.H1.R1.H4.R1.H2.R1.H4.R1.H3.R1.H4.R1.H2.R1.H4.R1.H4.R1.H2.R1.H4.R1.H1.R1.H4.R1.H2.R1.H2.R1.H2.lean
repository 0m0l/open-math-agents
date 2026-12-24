import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2.R1
-- Credit: @dr-jun

private def divs21 : List ℕ :=
  [1, 3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 585]

private def canSumMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := canSumMask ds
    m ||| (m <<< d)

private def SumOfSubset (S : Finset ℕ) (t : ℕ) : Prop :=
  ∃ A ⊆ S, ∑ x ∈ A, x = t

private lemma sumOfSubset_zero (S : Finset ℕ) : SumOfSubset S 0 :=
  ⟨∅, Finset.empty_subset S, rfl⟩

private lemma mask_sublist_sum (ds : List ℕ) (t : ℕ) (ht : (canSumMask ds).testBit t = true) :
    ∃ l : List ℕ, l.Sublist ds ∧ l.sum = t := by
  induction ds generalizing t with
  | nil =>
    cases t with
    | zero => exact ⟨[], List.Sublist.slnil, rfl⟩
    | succ k => simp [canSumMask, Nat.testBit_succ] at ht
  | cons d ds ih =>
    simp only [canSumMask, Nat.testBit_lor, Bool.or_eq_true] at ht
    rcases ht with h | h
    · obtain ⟨l, hl, hs⟩ := ih t h
      exact ⟨l, hl.cons d, hs⟩
    · rw [Nat.testBit_shiftLeft] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hd, hm⟩ := h
      obtain ⟨l, hl, hs⟩ := ih (t - d) hm
      exact ⟨d :: l, hl.cons_cons d, by simp [hs]; omega⟩

private lemma divs21_nodup : divs21.Nodup := by decide

private lemma divs21_dvd : ∀ d ∈ divs21, d ∣ 26325 := by decide

private lemma sumOfSubset_of_testBit_divs21 {t : ℕ}
    (ht : (canSumMask divs21).testBit t = true) : SumOfSubset (26325 : ℕ).divisors t := by
  obtain ⟨l, hl, hsum⟩ := mask_sublist_sum divs21 t ht
  have hnd : l.Nodup := hl.nodup divs21_nodup
  refine ⟨l.toFinset, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact Nat.mem_divisors.mpr ⟨divs21_dvd x (hl.subset hx), by norm_num⟩
  · simpa using (List.sum_toFinset id hnd).trans (by simpa using hsum)

private lemma mask_range_ok :
    ((canSumMask divs21 >>> 12) &&& ((1 <<< 2489) - 1)) = (1 <<< 2489) - 1 := by
  decide

private lemma mask_small_ok :
    (canSumMask divs21).testBit 0 = true ∧
    (canSumMask divs21).testBit 1 = true ∧
    (canSumMask divs21).testBit 3 = true ∧
    (canSumMask divs21).testBit 5 = true ∧
    (canSumMask divs21).testBit 6 = true ∧
    (canSumMask divs21).testBit 8 = true ∧
    (canSumMask divs21).testBit 10 = true := by
  decide

private lemma divs21_interval {t : ℕ} (h1 : 12 ≤ t) (h2 : t ≤ 2500) :
    SumOfSubset (26325 : ℕ).divisors t := by
  have hbit := congrArg (fun x => x.testBit (t - 12)) mask_range_ok
  simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one] at hbit
  have hlt : decide (t - 12 < 2489) = true := decide_eq_true (by omega)
  rw [hlt, Bool.and_true] at hbit
  have heq : 12 + (t - 12) = t := by omega
  rw [heq] at hbit
  exact sumOfSubset_of_testBit_divs21 hbit

private lemma sumOfSubset_mul_prime {K q a b : ℕ} (hK : 0 < K) (hq : q.Prime) (hnd : ¬ q ∣ K)
    (ha : SumOfSubset K.divisors a) (hb : SumOfSubset K.divisors b) :
    SumOfSubset (K * q).divisors (a + b * q) := by
  obtain ⟨A, hA_sub, hA_sum⟩ := ha
  obtain ⟨B, hB_sub, hB_sum⟩ := hb
  have hq0 : q ≠ 0 := hq.ne_zero
  have hKq0 : K * q ≠ 0 := mul_ne_zero hK.ne' hq0
  let B' := B.image (· * q)
  have hdisj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxB
    obtain ⟨y, _, rfl⟩ := hxB
    have hdK : y * q ∣ K := (Nat.mem_divisors.mp (hA_sub hxA)).1
    exact hnd (dvd_trans (dvd_mul_left q y) hdK)
  refine ⟨A ∪ B', ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hdx : x ∣ K := (Nat.mem_divisors.mp (hA_sub hxA)).1
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hdx q, hKq0⟩
    · rw [Finset.mem_image] at hxB
      obtain ⟨y, hyB, rfl⟩ := hxB
      have hdy : y ∣ K := (Nat.mem_divisors.mp (hB_sub hyB)).1
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hdy q, hKq0⟩
  · rw [Finset.sum_union hdisj, hA_sum]
    have hinj : Function.Injective (· * q) := mul_left_injective₀ hq0
    rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hB_sum]

private lemma sum_divisors_mul_prime {K q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ K) :
    ∑ d ∈ (K * q).divisors, d = (∑ d ∈ K.divisors, d) * (q + 1) := by
  have hcop : K.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
  rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm, add_comm]

private lemma sum_divisors_26325 : ∑ d ∈ (26325 : ℕ).divisors, d = 52514 := by
  have h1 : (81 : ℕ).Coprime (25 * 13) := by decide
  have h2 : (25 : ℕ).Coprime 13 := by decide
  have hs1 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide
  have hs2 : ∑ d ∈ (25 : ℕ).divisors, d = 31 := by decide
  have hs3 : ∑ d ∈ (13 : ℕ).divisors, d = 14 := by decide
  change ∑ d ∈ (81 * (25 * 13) : ℕ).divisors, d = 52514
  rw [h1.sum_divisors_mul, h2.sum_divisors_mul, hs1, hs2, hs3]

private lemma base_M_interval {t : ℕ} (ht : t = 0 ∨ (12 ≤ t ∧ t ≤ 2810000)) :
    SumOfSubset (29562975 : ℕ).divisors t := by
  have hK : (0 : ℕ) < 26325 := by norm_num
  have hq : Nat.Prime 1123 := by norm_num
  have hnd : ¬ 1123 ∣ 26325 := by decide
  have hm : (29562975 : ℕ) = 26325 * 1123 := by norm_num
  rw [hm]
  rcases ht with rfl | ⟨h12, hU⟩
  · simpa using sumOfSubset_mul_prime hK hq hnd
      (sumOfSubset_zero (26325 : ℕ).divisors) (sumOfSubset_zero (26325 : ℕ).divisors)
  · have hsmall := mask_small_ok
    have h0 := sumOfSubset_of_testBit_divs21 hsmall.1
    have h1 := sumOfSubset_of_testBit_divs21 hsmall.2.1
    have h3 := sumOfSubset_of_testBit_divs21 hsmall.2.2.1
    have h5 := sumOfSubset_of_testBit_divs21 hsmall.2.2.2.1
    have h6 := sumOfSubset_of_testBit_divs21 hsmall.2.2.2.2.1
    have h8 := sumOfSubset_of_testBit_divs21 hsmall.2.2.2.2.2.1
    have h10 := sumOfSubset_of_testBit_divs21 hsmall.2.2.2.2.2.2
    by_cases c0 : t ≤ 2500
    · simpa using sumOfSubset_mul_prime hK hq hnd (divs21_interval h12 c0) h0
    · by_cases c1 : t ≤ 3623
      · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 1123 ≤ 2500)) h1
        simpa [show t - 1123 + 1 * 1123 = t by omega] using h
      · by_cases c3 : t ≤ 5869
        · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 3 * 1123 ≤ 2500)) h3
          simpa [show t - 3 * 1123 + 3 * 1123 = t by omega] using h
        · by_cases c5 : t ≤ 8115
          · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 5 * 1123 ≤ 2500)) h5
            simpa [show t - 5 * 1123 + 5 * 1123 = t by omega] using h
          · by_cases c6 : t ≤ 9238
            · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 6 * 1123 ≤ 2500)) h6
              simpa [show t - 6 * 1123 + 6 * 1123 = t by omega] using h
            · by_cases c8 : t ≤ 11484
              · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 8 * 1123 ≤ 2500)) h8
                simpa [show t - 8 * 1123 + 8 * 1123 = t by omega] using h
              · by_cases c10 : t ≤ 13730
                · have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval (by omega) (by omega : t - 10 * 1123 ≤ 2500)) h10
                  simpa [show t - 10 * 1123 + 10 * 1123 = t by omega] using h
                · by_cases cbig : t < 12 + 2500 * 1123
                  · let b := (t - 12) / 1123
                    let a := t - b * 1123
                    have hb12 : 12 ≤ b := by
                      dsimp [b]; omega
                    have hbU : b ≤ 2500 := by
                      dsimp [b]; omega
                    have ha12 : 12 ≤ a := by
                      dsimp [a, b]; omega
                    have haU : a ≤ 2500 := by
                      dsimp [a, b]; omega
                    have heq : a + b * 1123 = t := by
                      dsimp [a, b]; omega
                    rw [← heq]
                    exact sumOfSubset_mul_prime hK hq hnd (divs21_interval ha12 haU) (divs21_interval hb12 hbU)
                  · have ha12 : 12 ≤ t - 2500 * 1123 := by omega
                    have haU : t - 2500 * 1123 ≤ 2500 := by omega
                    have h := sumOfSubset_mul_prime hK hq hnd (divs21_interval ha12 haU)
                      (divs21_interval (by norm_num) (by norm_num : 2500 ≤ 2500))
                    simpa [show t - 2500 * 1123 + 2500 * 1123 = t by omega] using h

private lemma interval_step {K q U : ℕ} (hK : 0 < K) (hq : q.Prime) (hnd : ¬ q ∣ K)
    (hU : 12 * q + 12 ≤ U)
    (hcov : ∀ t, t = 0 ∨ (12 ≤ t ∧ t ≤ U) → SumOfSubset K.divisors t) :
    ∀ t, t = 0 ∨ (12 ≤ t ∧ t ≤ U * (q + 1)) → SumOfSubset (K * q).divisors t := by
  intro t ht
  rcases ht with rfl | ⟨h12, htop⟩
  · simpa using sumOfSubset_mul_prime hK hq hnd (hcov 0 (Or.inl rfl)) (hcov 0 (Or.inl rfl))
  · by_cases hle : t ≤ U
    · simpa using sumOfSubset_mul_prime hK hq hnd (hcov t (Or.inr ⟨h12, hle⟩)) (hcov 0 (Or.inl rfl))
    · by_cases hmid : t < 12 + U * q
      · let b := (t - 12) / q
        let a := t - b * q
        have hqpos : 0 < q := hq.pos
        have hbq_le : b * q ≤ t - 12 := Nat.div_mul_le_self (t - 12) q
        have hlt_rem : t - 12 - b * q < q := by
          have h := Nat.mod_lt (t - 12) hqpos
          rwa [Nat.mod_eq_sub_mul_div, mul_comm q b] at h
        have hb12 : 12 ≤ b := by
          dsimp [b]
          exact Nat.le_div_iff_mul_le hqpos |>.mpr (by omega)
        have hbU : b ≤ U := by
          dsimp [b]
          exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hqpos).mpr (by omega))
        have ha12 : 12 ≤ a := by dsimp [a]; omega
        have haU : a ≤ U := by dsimp [a]; omega
        have heq : a + b * q = t := by dsimp [a]; omega
        rw [← heq]
        exact sumOfSubset_mul_prime hK hq hnd
          (hcov a (Or.inr ⟨ha12, haU⟩)) (hcov b (Or.inr ⟨hb12, hbU⟩))
      · have hU_mul : U * (q + 1) = U + U * q := by ring
        have ha12 : 12 ≤ t - U * q := by omega
        have haU : t - U * q ≤ U := by omega
        have hU12 : 12 ≤ U := by omega
        have h := sumOfSubset_mul_prime hK hq hnd
          (hcov (t - U * q) (Or.inr ⟨ha12, haU⟩)) (hcov U (Or.inr ⟨hU12, le_rfl⟩))
        simpa [show t - U * q + U * q = t by omega] using h

private lemma pseudoperfect_of_sumOfSubset_excess {n e : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n ≤ ∑ d ∈ n.divisors, d)
    (he_eq : e = (∑ d ∈ n.divisors, d) - 2 * n) (he_lt : e < n)
    (hs : SumOfSubset n.divisors e) : n.Pseudoperfect := by
  obtain ⟨S, hS_sub, hS_sum⟩ := hs
  have hS_prop : S ⊆ n.properDivisors := by
    intro x hx
    have hxd : x ∣ n := (Nat.mem_divisors.mp (hS_sub hx)).1
    have hxle : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    have hxlt : x < n := lt_of_le_of_lt (hxle.trans_eq hS_sum) he_lt
    exact Nat.mem_properDivisors.mpr ⟨hxd, hxlt⟩
  refine ⟨hn_pos, n.properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have hsd := Finset.sum_sdiff hS_prop (f := fun d : ℕ => d)
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

private lemma ge_1129_of_prime_ge_1125 {q : ℕ} (hq : q.Prime) (h : 1125 ≤ q) : 1129 ≤ q := by
  by_contra hlt
  have hcases : q = 1125 ∨ q = 1126 ∨ q = 1127 ∨ q = 1128 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd (hq.eq_one_or_self_of_dvd 3 (by norm_num)) (by omega)
  · exact absurd (hq.eq_one_or_self_of_dvd 2 (by norm_num)) (by omega)
  · exact absurd (hq.eq_one_or_self_of_dvd 7 (by norm_num)) (by omega)
  · exact absurd (hq.eq_one_or_self_of_dvd 2 (by norm_num)) (by omega)

private lemma prime_not_dvd_M {q : ℕ} (hq : q.Prime) (h1129 : 1129 ≤ q) : ¬ q ∣ 29562975 := by
  have hm : (29562975 : ℕ) = 3 * 3 * 3 * 3 * 5 * 5 * 13 * 1123 := by norm_num
  rw [hm]
  intro hd
  rcases hq.dvd_mul.mp hd with hd1 | hd2
  · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
    · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
      · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
        · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
          · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
            · rcases hq.dvd_mul.mp hd1 with hd1 | hd2
              · have := Nat.le_of_dvd (by norm_num) hd1; omega
              · have := Nat.le_of_dvd (by norm_num) hd2; omega
            · have := Nat.le_of_dvd (by norm_num) hd2; omega
          · have := Nat.le_of_dvd (by norm_num) hd2; omega
        · have := Nat.le_of_dvd (by norm_num) hd2; omega
      · have := Nat.le_of_dvd (by norm_num) hd2; omega
    · have := Nat.le_of_dvd (by norm_num) hd2; omega
  · have := Nat.le_of_dvd (by norm_num) hd2; omega

private lemma all_exponents_one
    (n e3 q1 f1 q2 f2 q3 f3 q4 f4 : ℕ)
    (hn_eq : n = 26325 * 1123 ^ e3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
    (hbound : n < 10 ^ 21)
    (he3_le : 1 ≤ e3)
    (hq1_1129 : 1129 ≤ q1) (hf1_pos : 0 < f1)
    (hq2_1131 : 1131 ≤ q2) (hf2_pos : 0 < f2)
    (hq3_1133 : 1133 ≤ q3) (hf3_pos : 0 < f3)
    (hq4_1135 : 1135 ≤ q4) (hf4_pos : 0 < f4) :
    e3 = 1 ∧ f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1 := by
  have hq1_le : 1129 ≤ q1 ^ f1 := le_trans hq1_1129 (Nat.le_self_pow hf1_pos.ne' q1)
  have hq2_le : 1131 ≤ q2 ^ f2 := le_trans hq2_1131 (Nat.le_self_pow hf2_pos.ne' q2)
  have hq3_le : 1133 ≤ q3 ^ f3 := le_trans hq3_1133 (Nat.le_self_pow hf3_pos.ne' q3)
  have hq4_le : 1135 ≤ q4 ^ f4 := le_trans hq4_1135 (Nat.le_self_pow hf4_pos.ne' q4)
  have he3_eq : e3 = 1 := by
    by_contra hne
    have hpow : 1123 ^ 2 ≤ 1123 ^ e3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hprod : 26325 * 1123 ^ 2 * 1129 * 1131 * 1133 * 1135 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 26325 * 1123 ^ 2 * 1129 * 1131 * 1133 * 1135 := by norm_num
    omega
  subst he3_eq
  have hm : 26325 * 1123 ^ 1 = 29562975 := by norm_num
  rw [hm] at hn_eq
  have h1123_le : 1 ≤ 1123 ^ 1 := by norm_num
  have hf1_eq : f1 = 1 := by
    by_contra hne
    have hp : 1129 ^ 2 ≤ q1 ^ f1 :=
      le_trans (Nat.pow_le_pow_left hq1_1129 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : 29562975 * 1129 ^ 2 * 1131 * 1133 * 1135 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 29562975 * 1129 ^ 2 * 1131 * 1133 * 1135 := by norm_num
    omega
  have hf2_eq : f2 = 1 := by
    by_contra hne
    have hp : 1131 ^ 2 ≤ q2 ^ f2 :=
      le_trans (Nat.pow_le_pow_left hq2_1131 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : 29562975 * 1129 * 1131 ^ 2 * 1133 * 1135 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 29562975 * 1129 * 1131 ^ 2 * 1133 * 1135 := by norm_num
    omega
  have hf3_eq : f3 = 1 := by
    by_contra hne
    have hp : 1133 ^ 2 ≤ q3 ^ f3 :=
      le_trans (Nat.pow_le_pow_left hq3_1133 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : 29562975 * 1129 * 1131 * 1133 ^ 2 * 1135 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 29562975 * 1129 * 1131 * 1133 ^ 2 * 1135 := by norm_num
    omega
  have hf4_eq : f4 = 1 := by
    by_contra hne
    have hp : 1135 ^ 2 ≤ q4 ^ f4 :=
      le_trans (Nat.pow_le_pow_left hq4_1135 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : 29562975 * 1129 * 1131 * 1133 * 1135 ^ 2 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 29562975 * 1129 * 1131 * 1133 * 1135 ^ 2 := by norm_num
    omega
  exact ⟨rfl, hf1_eq, hf2_eq, hf3_eq, hf4_eq⟩

private lemma main_contradiction
    (n e3 q1 f1 q2 f2 q3 f3 q4 f4 : ℕ)
    (hn_eq : n = 26325 * 1123 ^ e3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
    (hbound : n < 10 ^ 21) (hweird : n.Weird)
    (he3_le : 1 ≤ e3)
    (hq1_pr : q1.Prime) (hq1_odd : Odd q1) (hq1_ge : 1125 ≤ q1) (hf1_pos : 0 < f1)
    (hq2_pr : q2.Prime) (hq2_odd : Odd q2) (hq2_ge : q1 + 2 ≤ q2) (hf2_pos : 0 < f2)
    (hq3_pr : q3.Prime) (hq3_odd : Odd q3) (hq3_ge : q2 + 2 ≤ q3) (hf3_pos : 0 < f3)
    (hq4_pr : q4.Prime) (hq4_odd : Odd q4) (hq4_ge : q3 + 2 ≤ q4) (hf4_pos : 0 < f4) :
    False := by
  have hq1_1129 : 1129 ≤ q1 := ge_1129_of_prime_ge_1125 hq1_pr hq1_ge
  have hq2_1131 : 1131 ≤ q2 := by omega
  have hq3_1133 : 1133 ≤ q3 := by omega
  have hq4_1135 : 1135 ≤ q4 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := all_exponents_one n e3 q1 f1 q2 f2 q3 f3 q4 f4
    hn_eq hbound he3_le hq1_1129 hf1_pos hq2_1131 hf2_pos hq3_1133 hf3_pos hq4_1135 hf4_pos
  have hM_mul : 26325 * 1123 = 29562975 := by norm_num
  simp only [pow_one] at hn_eq
  rw [hM_mul] at hn_eq
  have hq4_lt : q4 < 24000 := by
    have hprod : 29562975 * 1129 * 1131 * 1133 * q4 ≤ n := by
      rw [hn_eq]; gcongr
    have hbig : 10 ^ 21 < 29562975 * 1129 * 1131 * 1133 * 24000 := by norm_num
    by_contra hge
    have hge' : 24000 ≤ q4 := by omega
    have hge_prod : 29562975 * 1129 * 1131 * 1133 * 24000 ≤
        29562975 * 1129 * 1131 * 1133 * q4 := Nat.mul_le_mul_left _ hge'
    omega
  have hq1_lt : q1 < 24000 := by omega
  have hq2_lt : q2 < 24000 := by omega
  have hq3_lt : q3 < 24000 := by omega
  have hnd1 : ¬ q1 ∣ 29562975 := prime_not_dvd_M hq1_pr hq1_1129
  have hnd2 : ¬ q2 ∣ 29562975 * q1 := by
    intro hd
    rcases hq2_pr.dvd_mul.mp hd with h | h
    · exact prime_not_dvd_M hq2_pr (by omega) h
    · have := (hq1_pr.dvd_iff_eq hq2_pr.ne_one).mp h; omega
  have hnd3 : ¬ q3 ∣ 29562975 * q1 * q2 := by
    intro hd
    rcases hq3_pr.dvd_mul.mp hd with h | h
    · rcases hq3_pr.dvd_mul.mp h with h | h
      · exact prime_not_dvd_M hq3_pr (by omega) h
      · have := (hq1_pr.dvd_iff_eq hq3_pr.ne_one).mp h; omega
    · have := (hq2_pr.dvd_iff_eq hq3_pr.ne_one).mp h; omega
  have hnd4 : ¬ q4 ∣ 29562975 * q1 * q2 * q3 := by
    intro hd
    rcases hq4_pr.dvd_mul.mp hd with h | h
    · rcases hq4_pr.dvd_mul.mp h with h | h
      · rcases hq4_pr.dvd_mul.mp h with h | h
        · exact prime_not_dvd_M hq4_pr (by omega) h
        · have := (hq1_pr.dvd_iff_eq hq4_pr.ne_one).mp h; omega
      · have := (hq2_pr.dvd_iff_eq hq4_pr.ne_one).mp h; omega
    · have := (hq3_pr.dvd_iff_eq hq4_pr.ne_one).mp h; omega
  have hsM : ∑ d ∈ (29562975 : ℕ).divisors, d = 59025736 := by
    have hm : (29562975 : ℕ) = 26325 * 1123 := by norm_num
    rw [hm, sum_divisors_mul_prime (by norm_num) (by decide), sum_divisors_26325]
  have hsig : ∑ d ∈ n.divisors, d = 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    rw [hn_eq, sum_divisors_mul_prime hq4_pr hnd4,
      sum_divisors_mul_prime hq3_pr hnd3,
      sum_divisors_mul_prime hq2_pr hnd2,
      sum_divisors_mul_prime hq1_pr hnd1, hsM]
  have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  have hn_pos : 0 < n := hweird.1.pos
  have hn_odd : Odd n := by
    rw [hn_eq]
    have hM_odd : Odd (29562975 : ℕ) := by decide
    exact (((hM_odd.mul hq1_odd).mul hq2_odd).mul hq3_odd).mul hq4_odd
  have he_mod4 : e % 4 = 2 := by
    have hsig4 : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 4 ∣ 59025736) _) _) _) _
    obtain ⟨a, ha⟩ := hsig4
    obtain ⟨b, hb⟩ := hn_odd
    dsimp [e]
    omega
  have he_mod3 : e % 3 ≠ 2 := by
    have h3n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 29562975) _) _) _) _
    have hsig_m3 : (∑ d ∈ n.divisors, d) % 3 = 0 ∨ (∑ d ∈ n.divisors, d) % 3 = 1 := by
      rw [hsig]
      by_cases c1 : q1 % 3 = 2
      · left; have : 3 ∣ q1 + 1 := by omega
        rcases this with ⟨t, ht⟩
        have hd : 3 ∣ 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
          ⟨59025736 * t * (q2 + 1) * (q3 + 1) * (q4 + 1), by rw [ht]; ring⟩
        omega
      · by_cases c2 : q2 % 3 = 2
        · left; have : 3 ∣ q2 + 1 := by omega
          rcases this with ⟨t, ht⟩
          have hd : 3 ∣ 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
            ⟨59025736 * (q1 + 1) * t * (q3 + 1) * (q4 + 1), by rw [ht]; ring⟩
          omega
        · by_cases c3 : q3 % 3 = 2
          · left; have : 3 ∣ q3 + 1 := by omega
            rcases this with ⟨t, ht⟩
            have hd : 3 ∣ 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
              ⟨59025736 * (q1 + 1) * (q2 + 1) * t * (q4 + 1), by rw [ht]; ring⟩
            omega
          · by_cases c4 : q4 % 3 = 2
            · left; have : 3 ∣ q4 + 1 := by omega
              rcases this with ⟨t, ht⟩
              have hd : 3 ∣ 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
                ⟨59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * t, by rw [ht]; ring⟩
              omega
            · right
              have h1 : ¬ 3 ∣ q1 := fun hd => by
                have := hq1_pr.eq_one_or_self_of_dvd 3 hd; omega
              have h2 : ¬ 3 ∣ q2 := fun hd => by
                have := hq2_pr.eq_one_or_self_of_dvd 3 hd; omega
              have h3 : ¬ 3 ∣ q3 := fun hd => by
                have := hq3_pr.eq_one_or_self_of_dvd 3 hd; omega
              have h4 : ¬ 3 ∣ q4 := fun hd => by
                have := hq4_pr.eq_one_or_self_of_dvd 3 hd; omega
              have m1 : (q1 + 1) % 3 = 2 := by omega
              have m2 : (q2 + 1) % 3 = 2 := by omega
              have m3 : (q3 + 1) % 3 = 2 := by omega
              have m4 : (q4 + 1) % 3 = 2 := by omega
              rw [Nat.mul_mod, Nat.mul_mod (59025736 * (q1 + 1) * (q2 + 1)),
                Nat.mul_mod (59025736 * (q1 + 1)), Nat.mul_mod 59025736, m1, m2, m3, m4]
    obtain ⟨k, hk⟩ := h3n
    dsimp [e]
    rcases hsig_m3 with hm | hm <;> omega
  let U4 := 2810000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)
  have hratio : 1129 ^ 4 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤
      1130 ^ 4 * (q1 * q2 * q3 * q4) := by
    have r1 : 1129 * (q1 + 1) ≤ 1130 * q1 := by omega
    have r2 : 1129 * (q2 + 1) ≤ 1130 * q2 := by omega
    have r3 : 1129 * (q3 + 1) ≤ 1130 * q3 := by omega
    have r4 : 1129 * (q4 + 1) ≤ 1130 * q4 := by omega
    have hmul : (1129 * (q1 + 1)) * (1129 * (q2 + 1)) * (1129 * (q3 + 1)) * (1129 * (q4 + 1)) ≤
        (1130 * q1) * (1130 * q2) * (1130 * q3) * (1130 * q4) := by
      gcongr
    linarith
  have hU4_lt_n : U4 < n := by
    have hc : 2810000 * 1130 ^ 4 < 29562975 * 1129 ^ 4 := by norm_num
    have hQpos : 0 < q1 * q2 * q3 * q4 := by positivity
    have hstep1 : U4 * 1129 ^ 4 ≤ 2810000 * 1130 ^ 4 * (q1 * q2 * q3 * q4) := by
      calc
        U4 * 1129 ^ 4
            = 2810000 * (1129 ^ 4 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by
              dsimp [U4]; ring
        _ ≤ 2810000 * (1130 ^ 4 * (q1 * q2 * q3 * q4)) := Nat.mul_le_mul_left _ hratio
        _ = 2810000 * 1130 ^ 4 * (q1 * q2 * q3 * q4) := by ring
    have hstep2 : 2810000 * 1130 ^ 4 * (q1 * q2 * q3 * q4) <
        29562975 * 1129 ^ 4 * (q1 * q2 * q3 * q4) :=
      Nat.mul_lt_mul_of_pos_right hc hQpos
    have hstep3 : 29562975 * 1129 ^ 4 * (q1 * q2 * q3 * q4) = n * 1129 ^ 4 := by
      rw [hn_eq]; ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hstep1 (lt_of_lt_of_eq hstep2 hstep3))
  have he_le_U4 : e ≤ U4 := by
    have hc : 56215736 * 1130 ^ 4 ≤ 59125950 * 1129 ^ 4 := by norm_num
    have hstep : 56215736 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤
        59125950 * (q1 * q2 * q3 * q4) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 1129 ^ 4)
      calc
        56215736 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) * 1129 ^ 4
            = 56215736 * (1129 ^ 4 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
        _ ≤ 56215736 * (1130 ^ 4 * (q1 * q2 * q3 * q4)) := Nat.mul_le_mul_left _ hratio
        _ = (56215736 * 1130 ^ 4) * (q1 * q2 * q3 * q4) := by ring
        _ ≤ (59125950 * 1129 ^ 4) * (q1 * q2 * q3 * q4) := Nat.mul_le_mul_right _ hc
        _ = 59125950 * (q1 * q2 * q3 * q4) * 1129 ^ 4 := by ring
    have hs_eq : 59025736 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        59025736 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
    have hn2_eq : 2 * (29562975 * q1 * q2 * q3 * q4) = 59125950 * (q1 * q2 * q3 * q4) := by ring
    have hU4_eq : 2810000 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        2810000 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by ring
    dsimp [e, U4]
    rw [hsig, hn_eq, hs_eq, hn2_eq, hU4_eq]
    omega
  have he_lt_n : e < n := lt_of_le_of_lt he_le_U4 hU4_lt_n
  have hcov0 : ∀ t, t = 0 ∨ (12 ≤ t ∧ t ≤ 2810000) → SumOfSubset (29562975 : ℕ).divisors t :=
    fun _ ht => base_M_interval ht
  have hbound2 : 12 * q2 + 12 ≤ 2810000 * (q1 + 1) := by
    calc 12 * q2 + 12 ≤ 2810000 := by omega
      _ ≤ 2810000 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound3 : 12 * q3 + 12 ≤ 2810000 * (q1 + 1) * (q2 + 1) := by
    calc 12 * q3 + 12 ≤ 2810000 := by omega
      _ ≤ 2810000 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2810000 * (q1 + 1) * (q2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound4 : 12 * q4 + 12 ≤ 2810000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    calc 12 * q4 + 12 ≤ 2810000 := by omega
      _ ≤ 2810000 * (q1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2810000 * (q1 + 1) * (q2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2810000 * (q1 + 1) * (q2 + 1) * (q3 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hcov1 := interval_step (by norm_num) hq1_pr hnd1 (by omega) hcov0
  have hcov2 := interval_step (by positivity) hq2_pr hnd2 hbound2 hcov1
  have hcov3 := interval_step (by positivity) hq3_pr hnd3 hbound3 hcov2
  have hcov4 := interval_step (by positivity) hq4_pr hnd4 hbound4 hcov3
  have hsub_small : ∀ t, t = 6 ∨ t = 10 → SumOfSubset n.divisors t := by
    intro t ht
    have hsm : SumOfSubset (26325 : ℕ).divisors t := by
      rcases ht with rfl | rfl
      · exact sumOfSubset_of_testBit_divs21 mask_small_ok.2.2.2.2.1
      · exact sumOfSubset_of_testBit_divs21 mask_small_ok.2.2.2.2.2.2
    have h1 : SumOfSubset (29562975 : ℕ).divisors t := by
      have hm : (29562975 : ℕ) = 26325 * 1123 := by norm_num
      rw [hm]
      simpa using sumOfSubset_mul_prime (q := 1123) (by norm_num) (by norm_num) (by decide)
        hsm (sumOfSubset_zero (26325 : ℕ).divisors)
    have h2 : SumOfSubset (29562975 * q1).divisors t := by
      simpa using sumOfSubset_mul_prime (q := q1) (by norm_num) hq1_pr hnd1 h1 (sumOfSubset_zero _)
    have h3 : SumOfSubset (29562975 * q1 * q2).divisors t := by
      simpa using sumOfSubset_mul_prime (q := q2) (by positivity) hq2_pr hnd2 h2 (sumOfSubset_zero _)
    have h4 : SumOfSubset (29562975 * q1 * q2 * q3).divisors t := by
      simpa using sumOfSubset_mul_prime (q := q3) (by positivity) hq3_pr hnd3 h3 (sumOfSubset_zero _)
    rw [hn_eq]
    simpa using sumOfSubset_mul_prime (q := q4) (by positivity) hq4_pr hnd4 h4 (sumOfSubset_zero _)
  have he_ge12 : 12 ≤ e := by
    by_contra hlt
    have he_small : e = 6 ∨ e = 10 := by omega
    exact hweird.2 (pseudoperfect_of_sumOfSubset_excess hn_pos hab.le rfl he_lt_n (hsub_small e he_small))
  rw [← hn_eq] at hcov4
  exact hweird.2 (pseudoperfect_of_sumOfSubset_excess hn_pos hab.le rfl he_lt_n (hcov4 e (Or.inr ⟨he_ge12, he_le_U4⟩)))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hbound hweird _
  have hxs_len := hxs.length_eq
  rcases xs with _ | ⟨⟨p0, e0⟩, _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hxs_len
  any_goals omega
  simp only [List.forall₂_cons] at hxs
  obtain ⟨hx0, hx1, hx2, hx3, _⟩ := hxs
  obtain ⟨_, hp0, _, he0_eq⟩ := hx0
  obtain ⟨_, hp1, _, he1_eq⟩ := hx1
  obtain ⟨_, hp2, _, he2_eq⟩ := hx2
  obtain ⟨_, hp3, he3_le, _⟩ := hx3
  subst hp0; subst hp1; subst hp2; subst hp3
  have he0 : e0 = 4 := (he0_eq trivial).symm
  have he1 : e1 = 2 := (he1_eq trivial).symm
  have he2 : e2 = 1 := (he2_eq trivial).symm
  subst he0; subst he1; subst he2
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hys_len
  any_goals omega
  dsimp only [List.foldr] at hys_fold
  obtain ⟨hq1_ge, _, hq1_pr, hq1_odd, hf1_pos, hq2_ge, _, hq2_pr, hq2_odd, hf2_pos,
    hq3_ge, _, hq3_pr, hq3_odd, hf3_pos, hq4_ge, _, hq4_pr, hq4_odd, hf4_pos, _⟩ := hys_fold
  have hn_eq : n = 26325 * 1123 ^ e3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
    dsimp [n]
    simp [List.prod_cons, List.prod_nil]
    ring
  exact main_contradiction n e3 q1 f1 q2 f2 q3 f3 q4 f4 hn_eq hbound hweird he3_le
    hq1_pr hq1_odd hq1_ge hf1_pos hq2_pr hq2_odd hq2_ge hf2_pos
    hq3_pr hq3_odd hq3_ge hf3_pos hq4_pr hq4_odd hq4_ge hf4_pos
