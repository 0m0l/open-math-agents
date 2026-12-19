import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1

/-!
# Bounded multiple counts in the all-large Erdős 542 case

Disjointness of the classes of multiples lets a weight on the integers up to
the threshold bound the reciprocal sum. A piecewise harmonic weight handles
up to five multiples. The only thresholds that require a separate finite
completion after the existing hypotheses are 23 and 29.

For up to nine multiples, charge extra weight to the sixth band. For each
integer in (n/14,n/12], at least one of its double and triple is uncovered.
These disjoint savings offset the added weight when n is at least 1024.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2

open Finset

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem resolved_bands :
    (∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A →
      (∀ a ∈ A, n < a*a) → (∃ a ∈ A, 4*a ≤ n) →
      (∀ a ∈ A, n < 6*a) →
      (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ)) ∧
    (∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → 1024 ≤ n →
      (∀ a ∈ A, n < 10*a) →
      (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ)) := by


  let weight (n m : ℕ) : ℚ :=
    if n < 2*m then 1 / (m : ℚ)
    else if n < 3*m then 1 / (2 * (m : ℚ))
    else if n < 5*m then 1 / (6 * (m : ℚ))
    else 0

  have weight_nonneg (n m : ℕ) : 0 ≤ weight n m := by
    unfold weight
    split_ifs <;> positivity

  have weight_top {n m : ℕ} (h : n < 2*m) : weight n m = 1/(m : ℚ) := by
    simp [weight, h]

  have weight_second {n m : ℕ} (h₁ : 2*m ≤ n) (h₂ : n < 3*m) :
      weight n m = 1/(2*(m : ℚ)) := by
    simp [weight, not_lt_of_ge h₁, h₂]

  have weight_middle {n m : ℕ} (h₁ : 3*m ≤ n) (h₂ : n < 5*m) :
      weight n m = 1/(6*(m : ℚ)) := by
    have h₃ : 2*m ≤ n := by omega
    simp [weight, not_lt_of_ge h₃, not_lt_of_ge h₁, h₂]

  have weight_bottom {n m : ℕ} (h₁ : 5*m ≤ n) : weight n m = 0 := by
    have h₂ : 2*m ≤ n := by omega
    have h₃ : 3*m ≤ n := by omega
    simp [weight, not_lt_of_ge h₂, not_lt_of_ge h₃, not_lt_of_ge h₁]

  have multiples_weight {n a : ℕ} (ha : 0 < a) (han : a ≤ n) (hband : n < 6*a) :
      (1 : ℚ) / a ≤ ∑ j ∈ range (n/a), weight n ((j+1)*a) := by
    have hlo : 1 ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using han)
    have hhi : n/a < 6 := (Nat.div_lt_iff_lt_mul ha).mpr hband
    have hlow : (n/a) * a ≤ n := Nat.div_mul_le_self n a
    have hhigh : n < (n/a+1) * a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha
    interval_cases hq : n/a
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_top (n := n) (m := a) (by omega)]
      simp [one_div]
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_second (n := n) (m := a) (by omega) (by omega),
        weight_top (n := n) (m := 2*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_middle (n := n) (m := a) (by omega) (by omega),
        weight_top (n := n) (m := 2*a) (by omega),
        weight_top (n := n) (m := 3*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_middle (n := n) (m := a) (by omega) (by omega),
        weight_second (n := n) (m := 2*a) (by omega) (by omega),
        weight_top (n := n) (m := 3*a) (by omega),
        weight_top (n := n) (m := 4*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_bottom (n := n) (m := a) (by omega),
        weight_second (n := n) (m := 2*a) (by omega) (by omega),
        weight_top (n := n) (m := 3*a) (by omega),
        weight_top (n := n) (m := 4*a) (by omega),
        weight_top (n := n) (m := 5*a) (by omega)]
      push_cast
      field_simp
      linarith

  /- Dual weights on disjoint classes of multiples bound the reciprocal sum. -/
  have harmonic_le_weight_total {n : ℕ} {A : Finset ℕ}
      (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hband : ∀ a ∈ A, n < 6*a) :
      (∑ a ∈ A, (1 : ℚ) / a) ≤ ∑ m ∈ Icc 1 n, weight n m := by
    classical
    let M (a : ℕ) := (range (n/a)).image (fun j => (j+1)*a)
    have hm {a : ℕ} (ha : a ∈ A) {m : ℕ} (h : m ∈ M a) :
        0 < m ∧ m ≤ n ∧ a ∣ m := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hj' := mem_range.mp hj
      refine ⟨Nat.mul_pos (Nat.succ_pos j) (hA a ha).1, ?_, dvd_mul_left _ _⟩
      calc
        (j+1)*a ≤ (n/a)*a := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n := Nat.div_mul_le_self n a
    have hd : (↑A : Set ℕ).PairwiseDisjoint M := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro m hma hmb
      obtain ⟨hm0, hmn, hda⟩ := hm ha hma
      obtain ⟨_, _, hdb⟩ := hm hb hmb
      have hl := Nat.le_of_dvd hm0 (Nat.lcm_dvd hda hdb)
      exact (not_lt_of_ge (hl.trans hmn)) (hpair a ha b hb hab)
    calc
      _ ≤ ∑ a ∈ A, ∑ m ∈ M a, weight n m := by
        apply sum_le_sum
        intro a ha
        dsimp [M]
        rw [sum_image (fun j _ k _ he => by
          have h := Nat.eq_of_mul_eq_mul_right (hA a ha).1 he
          omega)]
        exact multiples_weight (hA a ha).1 (hA a ha).2 (hband a ha)
      _ = ∑ m ∈ A.biUnion M, weight n m := (sum_biUnion hd).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hmem
          obtain ⟨a, ha, ham⟩ := mem_biUnion.mp hmem
          obtain ⟨hm0, hmn, _⟩ := hm ha ham
          exact mem_Icc.mpr ⟨hm0, hmn⟩
        · intro m _ _
          exact weight_nonneg n m

  have band_sum (n d : ℕ) (hd : 0 < d) :
      (∑ m ∈ Icc 1 n, if n < d*m then (1 : ℚ)/m else 0) =
        ∑ m ∈ Ioc (n/d) n, (1 : ℚ)/m := by
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    rw [mul_comm d m, ← Nat.div_lt_iff_lt_mul hd]
    constructor
    · rintro ⟨⟨_, hmn⟩, hm⟩
      exact ⟨hm,hmn⟩
    · rintro ⟨hm, hmn⟩
      exact ⟨⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hm),hmn⟩,hm⟩

  have weight_total_decomposition (n : ℕ) :
      (∑ m ∈ Icc 1 n, weight n m) =
        (1/2) * (∑ m ∈ Ioc (n/2) n, (1 : ℚ)/m) +
        (1/3) * (∑ m ∈ Ioc (n/3) n, (1 : ℚ)/m) +
        (1/6) * (∑ m ∈ Ioc (n/5) n, (1 : ℚ)/m) := by
    have h (m : ℕ) (hm : m ∈ Icc 1 n) : weight n m =
        (1/2 : ℚ) * (if n < 2*m then 1 / (m : ℚ) else 0) +
        (1/3 : ℚ) * (if n < 3*m then 1 / (m : ℚ) else 0) +
        (1/6 : ℚ) * (if n < 5*m then 1 / (m : ℚ) else 0) := by
      have hm0 : (0 : ℚ) < m := by exact_mod_cast (mem_Icc.mp hm).1
      unfold weight
      split_ifs <;> (try omega) <;> field_simp <;> ring
    rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib]
    simp_rw [← mul_sum, band_sum n 2 (by decide), band_sum n 3 (by decide), band_sum n 5 (by decide)]

  have harmonic_Ioc_le (h : ℕ) (hh : 1 ≤ h) (n : ℕ) (hn : h ≤ n) :
      ∑ m ∈ Ioc h n, (1 : ℝ) / m ≤ Real.log n - Real.log h := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk]
      have hk1 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h0 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk1.ne' hk2.ne'] at h0
      have e : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith

  have harmonic_floor_band_bound {n d : ℕ} (hn : 128 ≤ n)
      (hd : 0 < d) (hd5 : d ≤ 5) :
      (∑ m ∈ Ioc (n/d) n, (1 : ℝ)/m) ≤ Real.log d + ((d : ℝ)-1)/124 := by
    let q := n/d
    let r := n%d
    have hr : r < d := Nat.mod_lt _ hd
    have hq : 0 < q := Nat.div_pos (by omega) hd

    have hnq : q ≤ n := Nat.div_le_self _ _
    have hsum : r + d*q = n := Nat.mod_add_div n d
    have hden : 124 ≤ d*q := by omega
    have hdenR : (124 : ℝ) ≤ (d : ℝ)*(q : ℝ) := by exact_mod_cast hden
    have hsumR : (r : ℝ) + (d : ℝ)*(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    have hrR : (r : ℝ) ≤ (d : ℝ)-1 := by
      have hh : r + 1 ≤ d := by omega
      have hc : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hh
      linarith only [hc]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hprod : (0 : ℝ) < (d : ℝ)*(q : ℝ) := mul_pos hdR hqR
    have hquot : (n : ℝ)/((d : ℝ)*(q : ℝ)) - 1 = (r : ℝ)/((d : ℝ)*(q : ℝ)) := by
      field_simp
      linarith
    have hlog : Real.log n - Real.log q =
        Real.log d + Real.log ((n : ℝ)/((d : ℝ)*(q : ℝ))) := by
      rw [Real.log_div hnR.ne' hprod.ne', Real.log_mul hdR.ne' hqR.ne']
      ring
    have hrdiv : (r : ℝ)/((d : ℝ)*(q : ℝ)) ≤ ((d : ℝ)-1)/124 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenR).trans
        (div_le_div_of_nonneg_right hrR (by norm_num))
    have hlogbound := Real.log_le_sub_one_of_pos (div_pos hnR hprod)
    have hH := harmonic_Ioc_le q hq n hnq
    change (∑ m ∈ Ioc q n, (1 : ℝ)/m) ≤ _
    linarith only [hlog, hH, hlogbound, hquot, hrdiv]

  have weight_total_le_one_large {n : ℕ} (hn : 128 ≤ n) :
      ∑ m ∈ Icc 1 n, weight n m ≤ 1 := by
    rw [weight_total_decomposition]
    have h2 := harmonic_floor_band_bound hn (show 0 < 2 by decide) (show 2 ≤ 5 by decide)
    have h3 := harmonic_floor_band_bound hn (show 0 < 3 by decide) (show 3 ≤ 5 by decide)
    have h5 := harmonic_floor_band_bound hn (show 0 < 5 by decide) (show 5 ≤ 5 by decide)
    have h2' := Real.log_two_lt_d9
    have h3' := Real.log_three_lt_d9
    have h5' := Real.log_five_lt_d9
    have h : (1/2 : ℝ) * (∑ m ∈ Ioc (n/2) n, (1 : ℝ)/m) +
        (1/3 : ℝ) * (∑ m ∈ Ioc (n/3) n, (1 : ℝ)/m) +
        (1/6 : ℝ) * (∑ m ∈ Ioc (n/5) n, (1 : ℝ)/m) ≤ 1 := by
      push_cast at h2 h3 h5
      linarith only [h2,h3,h5,h2',h3',h5']
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h

  let lowCandidates (n : ℕ) : Finset ℕ :=
    (Icc 1 (n/2)).filter (fun a => n < a*a)

  let highCompletion (n : ℕ) (L : Finset ℕ) : Finset ℕ :=
    (Ioc (n/2) n).filter (fun a => ∀ b ∈ L, ¬ b ∣ a)

  have small_upper_completion {n : ℕ} {A : Finset ℕ}
      (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hlarge : ∀ a ∈ A, n < a*a) (hsmall : ∃ a ∈ A, 4*a ≤ n)
      (hcert : ∀ L ∈ (lowCandidates n).powerset,
        (∀ a ∈ L, ∀ b ∈ L, a ≠ b → n < Nat.lcm a b) →
        (∃ a ∈ L, 4*a ≤ n) →
        (∑ a ∈ L, (1 : ℚ)/a) + (∑ a ∈ highCompletion n L, (1 : ℚ)/a) ≤ 1) :
      (∑ a ∈ A, (1 : ℚ)/a) ≤ 1 := by
    let L := A.filter fun a => a ≤ n/2
    let U := A.filter fun a => ¬a ≤ n/2
    have hL : L ⊆ lowCandidates n := by
      intro a ha
      obtain ⟨haA, ha2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hA a haA).1,ha2⟩, hlarge a haA⟩
    have hu : U ⊆ highCompletion n L := by
      intro a ha
      obtain ⟨haA, ha2⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(hA a haA).2⟩, ?_⟩
      intro b hb hba
      obtain ⟨hbA, hb2⟩ := mem_filter.mp hb
      have hne : b ≠ a := by omega
      have hl := hpair b hbA a haA hne
      rw [Nat.lcm_eq_right hba] at hl
      exact (not_lt_of_ge (hA a haA).2) hl
    have hLp : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → n < Nat.lcm a b :=
      fun a ha b hb hne => hpair a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
    have hLs : ∃ a ∈ L, 4*a ≤ n := by
      obtain ⟨a,ha,h4⟩ := hsmall
      exact ⟨a, mem_filter.mpr ⟨ha, by omega⟩, h4⟩
    calc
      _ = (∑ a ∈ L, (1 : ℚ)/a) + (∑ a ∈ U, (1 : ℚ)/a) :=
        (sum_filter_add_sum_filter_not A (fun a => a ≤ n/2) _).symm
      _ ≤ (∑ a ∈ L, (1 : ℚ)/a) + (∑ a ∈ highCompletion n L, (1 : ℚ)/a) := by
        exact add_le_add_right (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)) _
      _ ≤ 1 := hcert L (mem_powerset.mpr hL) hLp hLs

  have small_completion_23 : ∀ L ∈ (lowCandidates 23).powerset,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → 23 < Nat.lcm a b) →
      (∃ a ∈ L, 4*a ≤ 23) →
      (∑ a ∈ L, (1 : ℚ)/a) + (∑ a ∈ highCompletion 23 L, (1 : ℚ)/a) ≤ 1 := by
    decide +kernel

  have small_completion_29 : ∀ L ∈ (lowCandidates 29).powerset,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → 29 < Nat.lcm a b) →
      (∃ a ∈ L, 4*a ≤ 29) →
      (∑ a ∈ L, (1 : ℚ)/a) + (∑ a ∈ highCompletion 29 L, (1 : ℚ)/a) ≤ 1 := by
    decide +kernel

  have weight_total_twenty_to_finite : ∀ i : Fin 108,
      i.val+20 ≠ 23 → i.val+20 ≠ 29 →
      ∑ m ∈ Icc 1 (i.val+20), weight (i.val+20) m ≤ 1 := by
    decide +kernel

  have harmonic_le_one_five_large_members {n : ℕ} {A : Finset ℕ}
      (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hband : ∀ a ∈ A, n < 6*a) (hlarge : ∀ a ∈ A, n < a*a)
      (hsmall : ∃ a ∈ A, 4*a ≤ n) :
      (∑ a ∈ A, (1 : ℚ)/a) ≤ 1 := by
    have hn : 20 ≤ n := by
      obtain ⟨a,ha,h4⟩ := hsmall
      have hs := hlarge a ha
      have ha' : 5 ≤ a := by
        by_contra! hb
        have he : a*a ≤ 4*a := Nat.mul_le_mul_right a (by omega)
        omega
      omega
    by_cases hn' : 128 ≤ n
    · exact (harmonic_le_weight_total hA hpair hband).trans (weight_total_le_one_large hn')
    by_cases h23 : n = 23
    · subst n
      exact small_upper_completion hA hpair hlarge hsmall small_completion_23
    by_cases h29 : n = 29
    · subst n
      exact small_upper_completion hA hpair hlarge hsmall small_completion_29
    let i : Fin 108 := ⟨n-20, by omega⟩
    have hi : i.val+20 = n := by dsimp [i]; omega
    apply (harmonic_le_weight_total hA hpair hband).trans
    simpa only [hi] using weight_total_twenty_to_finite i (by simpa only [hi] using h23)
      (by simpa only [hi] using h29)

  have loss_le_uncovered_of_harmonic {n U : ℕ} {A : Finset ℕ}
      (hpos : ∀ a ∈ A, 0 < a)
      (hcount : (∑ a ∈ A, n/a) + U = n)
      (hrecip : ∑ a ∈ A, (1 : ℚ)/a ≤ 1) :
      (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ (U : ℚ) := by
    have hterm : ∀ a ∈ A, ((n % a : ℕ) : ℚ) / a =
        (n : ℚ) * ((1 : ℚ) / a) - ((n / a : ℕ) : ℚ) := by
      intro a ha
      have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hpos a ha).ne'
      have hdm : (n : ℚ) = (a : ℚ) * ((n / a : ℕ) : ℚ) + ((n % a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod n a).symm
      field_simp
      linarith
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
    have hc : (∑ a ∈ A, ((n / a : ℕ) : ℚ)) + (U : ℚ) = n := by exact_mod_cast hcount
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    nlinarith

  let weightNine (n m : ℕ) : ℚ :=
    weight n m + if 6*m ≤ n ∧ n < 7*m then 2 / (15*(m : ℚ)) else 0

  have weight_nine_early {n m : ℕ} (h : n < 6*m) : weightNine n m = weight n m := by
    simp [weightNine, not_le_of_gt h]

  have weight_nine_six {n m : ℕ} (h₁ : 6*m ≤ n) (h₂ : n < 7*m) :
      weightNine n m = 2 / (15*(m : ℚ)) := by
    have h₃ : 5*m ≤ n := by omega
    simp [weightNine, weight_bottom h₃, h₁,h₂]

  have weight_nine_zero {n m : ℕ} (h₁ : 7*m ≤ n) : weightNine n m = 0 := by
    have h₂ : 5*m ≤ n := by omega
    simp [weightNine, weight_bottom h₂, not_lt_of_ge h₁]

  have weight_nine_nonneg (n m : ℕ) : 0 ≤ weightNine n m := by
    unfold weightNine
    apply add_nonneg (weight_nonneg n m)
    split_ifs <;> positivity

  have multiples_weight_nine {n a : ℕ} (ha : 0 < a) (han : a ≤ n) (hband : n < 10*a) :
      (1 : ℚ) / a ≤ ∑ j ∈ range (n/a), weightNine n ((j+1)*a) := by
    by_cases h : n < 6*a
    · apply (multiples_weight ha han h).trans
      apply sum_le_sum
      intro j _
      unfold weightNine
      have hs : (0 : ℚ) ≤ if 6*((j+1)*a) ≤ n ∧ n < 7*((j+1)*a)
          then 2 / (15*(((j+1)*a : ℕ) : ℚ)) else 0 := by split_ifs <;> positivity
      linarith only [hs]
    have hlo : 6 ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    have hhi : n/a < 10 := (Nat.div_lt_iff_lt_mul ha).mpr hband
    have hlow : (n/a) * a ≤ n := Nat.div_mul_le_self n a
    have hhigh : n < (n/a+1) * a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha
    interval_cases hq : n/a
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_nine_six (n := n) (m := a) (by omega) (by omega),
        weight_nine_early (n := n) (m := 2*a) (by omega),

        weight_nine_early (n := n) (m := 3*a) (by omega),
        weight_nine_early (n := n) (m := 4*a) (by omega),
        weight_nine_early (n := n) (m := 5*a) (by omega),
        weight_nine_early (n := n) (m := 6*a) (by omega)]
      rw [weight_middle (n := n) (m := 2*a) (by omega) (by omega),
        weight_second (n := n) (m := 3*a) (by omega) (by omega),
        weight_top (n := n) (m := 4*a) (by omega),
        weight_top (n := n) (m := 5*a) (by omega),
        weight_top (n := n) (m := 6*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_nine_zero (n := n) (m := a) (by omega),
        weight_nine_early (n := n) (m := 2*a) (by omega),
        weight_nine_early (n := n) (m := 3*a) (by omega),
        weight_nine_early (n := n) (m := 4*a) (by omega),
        weight_nine_early (n := n) (m := 5*a) (by omega),
        weight_nine_early (n := n) (m := 6*a) (by omega),
        weight_nine_early (n := n) (m := 7*a) (by omega)]
      rw [weight_middle (n := n) (m := 2*a) (by omega) (by omega),
        weight_second (n := n) (m := 3*a) (by omega) (by omega),
        weight_top (n := n) (m := 4*a) (by omega),
        weight_top (n := n) (m := 5*a) (by omega),
        weight_top (n := n) (m := 6*a) (by omega),
        weight_top (n := n) (m := 7*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_nine_zero (n := n) (m := a) (by omega),
        weight_nine_early (n := n) (m := 2*a) (by omega),
        weight_nine_early (n := n) (m := 3*a) (by omega),
        weight_nine_early (n := n) (m := 4*a) (by omega),
        weight_nine_early (n := n) (m := 5*a) (by omega),
        weight_nine_early (n := n) (m := 6*a) (by omega),
        weight_nine_early (n := n) (m := 7*a) (by omega),
        weight_nine_early (n := n) (m := 8*a) (by omega)]
      rw [weight_middle (n := n) (m := 2*a) (by omega) (by omega),
        weight_second (n := n) (m := 3*a) (by omega) (by omega),
        weight_second (n := n) (m := 4*a) (by omega) (by omega),
        weight_top (n := n) (m := 5*a) (by omega),
        weight_top (n := n) (m := 6*a) (by omega),
        weight_top (n := n) (m := 7*a) (by omega),
        weight_top (n := n) (m := 8*a) (by omega)]
      push_cast
      field_simp
      linarith
    · norm_num [Finset.sum_range_succ] at hlow hhigh ⊢
      rw [weight_nine_zero (n := n) (m := a) (by omega),
        weight_nine_early (n := n) (m := 2*a) (by omega),
        weight_nine_early (n := n) (m := 3*a) (by omega),
        weight_nine_early (n := n) (m := 4*a) (by omega),
        weight_nine_early (n := n) (m := 5*a) (by omega),
        weight_nine_early (n := n) (m := 6*a) (by omega),
        weight_nine_early (n := n) (m := 7*a) (by omega),
        weight_nine_early (n := n) (m := 8*a) (by omega),
        weight_nine_early (n := n) (m := 9*a) (by omega)]
      rw [weight_middle (n := n) (m := 2*a) (by omega) (by omega),
        weight_middle (n := n) (m := 3*a) (by omega) (by omega),
        weight_second (n := n) (m := 4*a) (by omega) (by omega),
        weight_top (n := n) (m := 5*a) (by omega),
        weight_top (n := n) (m := 6*a) (by omega),
        weight_top (n := n) (m := 7*a) (by omega),
        weight_top (n := n) (m := 8*a) (by omega),
        weight_top (n := n) (m := 9*a) (by omega)]
      push_cast
      field_simp
      linarith

  have not_both_sources_covered {n t : ℕ} {A : Finset ℕ}
      (ht : 0 < t) (hto : 12*t ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hband : ∀ a ∈ A, n < 10*a) :
      ¬ ((∃ a ∈ A, a ∣ 2*t) ∧ (∃ b ∈ A, b ∣ 3*t)) := by
    rintro ⟨⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩
    by_cases hab : a = b
    · subst b
      have hd := Nat.dvd_sub hdb hda
      rw [show 3*t-2*t=t by omega] at hd
      have ht' := Nat.le_of_dvd ht hd
      have hh := hband a ha
      omega
    · have hd1 : 2*t ∣ 6*t := ⟨3, by ring⟩
      have hd2 : 3*t ∣ 6*t := ⟨2, by ring⟩
      have hd := Nat.lcm_dvd (hda.trans hd1) (hdb.trans hd2)
      have hn := Nat.le_of_dvd (show 0 < 6*t by omega) hd
      have hh := hpair a ha b hb hab
      omega

  have harmonic_plus_forced_penalty {n : ℕ} {A : Finset ℕ}
      (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hband : ∀ a ∈ A, n < 10*a) :
      (∑ a ∈ A, (1 : ℚ) / a) +
        (∑ t ∈ Ioc (n/14) (n/12), (1 : ℚ) / (18*(t : ℚ))) ≤
        ∑ m ∈ Icc 1 n, weightNine n m := by
    classical
    let M (a : ℕ) := (range (n/a)).image (fun j => (j+1)*a)
    let B := A.biUnion M
    let T := Ioc (n/14) (n/12)
    let f (t : ℕ) := if 2*t ∈ B then 3*t else 2*t
    let D := T.image f
    have hm {a : ℕ} (ha : a ∈ A) {m : ℕ} (h : m ∈ M a) :
        0 < m ∧ m ≤ n ∧ a ∣ m := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hj' := mem_range.mp hj
      refine ⟨Nat.mul_pos (Nat.succ_pos j) (hA a ha).1, ?_, dvd_mul_left _ _⟩
      calc
        (j+1)*a ≤ (n/a)*a := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n := Nat.div_mul_le_self n a
    have hB {m : ℕ} (h : m ∈ B) : 0 < m ∧ m ≤ n ∧ ∃ a ∈ A, a ∣ m := by
      obtain ⟨a, ha, ham⟩ := mem_biUnion.mp h
      obtain ⟨h₁,h₂,h₃⟩ := hm ha ham
      exact ⟨h₁,h₂,a,ha,h₃⟩
    have hd : (↑A : Set ℕ).PairwiseDisjoint M := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro m hma hmb
      obtain ⟨hm0, hmn, hda⟩ := hm ha hma
      obtain ⟨_, _, hdb⟩ := hm hb hmb
      have hl := Nat.le_of_dvd hm0 (Nat.lcm_dvd hda hdb)
      exact (not_lt_of_ge (hl.trans hmn)) (hpair a ha b hb hab)
    have H (t : ℕ) (ht : t ∈ T) : 0 < t ∧ 12*t ≤ n ∧ n < 14*t := by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
      have h₃ := (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp h₂
      have h₄ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 14)).mp h₁
      omega
    have hfB (t : ℕ) (ht : t ∈ T) : f t ∉ B := by
      obtain ⟨ht₀,ht₁,_⟩ := H t ht
      by_cases h : 2*t ∈ B
      · simp only [f, if_pos h]
        intro h'
        exact not_both_sources_covered ht₀ ht₁ hpair hband ⟨(hB h).2.2, (hB h').2.2⟩
      · simpa only [f, if_neg h] using h
    have hi : Set.InjOn f ↑T := by
      intro t ht u hu htu
      obtain ⟨_,ht₁,ht₂⟩ := H t ht
      obtain ⟨_,hu₁,hu₂⟩ := H u hu
      unfold f at htu
      split_ifs at htu <;> omega
    have hD : D ⊆ Icc 1 n := by
      intro m hm'
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hm'
      obtain ⟨ht₀,ht₁,_⟩ := H t ht
      apply mem_Icc.mpr
      unfold f
      split_ifs <;> omega
    have hdis : Disjoint B D := by
      apply disjoint_left.mpr
      intro m hmB hmD
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hmD
      exact hfB t ht hmB
    have hcost (t : ℕ) (ht : t ∈ T) : (1 : ℚ) / (18*(t : ℚ)) ≤ weightNine n (f t) := by
      obtain ⟨ht₀,ht₁,ht₂⟩ := H t ht
      have htQ : (0 : ℚ) < t := by exact_mod_cast ht₀
      unfold f
      split_ifs
      · rw [weight_nine_early (by omega),weight_middle (by omega) (by omega)]
        push_cast
        field_simp <;> norm_num
      · rw [weight_nine_six (by omega) (by omega)]
        push_cast
        field_simp
        linarith
    have hcostD : (∑ t ∈ T, (1 : ℚ) / (18*(t : ℚ))) ≤ ∑ m ∈ D, weightNine n m := by
      dsimp only [D]
      rw [sum_image (fun _ ht _ hu h => hi ht hu h)]
      exact sum_le_sum hcost
    have hcover : (∑ a ∈ A, (1 : ℚ) / a) ≤ ∑ m ∈ B, weightNine n m := by
      rw [sum_biUnion hd]
      apply sum_le_sum
      intro a ha
      dsimp [M]
      rw [sum_image (fun j _ k _ he => by
        have h := Nat.eq_of_mul_eq_mul_right (hA a ha).1 he
        omega)]
      exact multiples_weight_nine (hA a ha).1 (hA a ha).2 (hband a ha)
    calc
      _ ≤ (∑ m ∈ B, weightNine n m) + ∑ m ∈ D, weightNine n m := add_le_add hcover hcostD
      _ = ∑ m ∈ B ∪ D, weightNine n m := (sum_union hdis).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm'
          rcases mem_union.mp hm' with hmB | hmD
          · exact mem_Icc.mpr ⟨(hB hmB).1,(hB hmB).2.1⟩
          · exact hD hmD
        · intro m _ _
          exact weight_nine_nonneg n m

  have harmonic_floor_band_1024 {n d : ℕ} (hn : 1024 ≤ n)
      (hd : 0 < d) (hd5 : d ≤ 5) :
      (∑ m ∈ Ioc (n/d) n, (1 : ℝ)/m) ≤ Real.log d + ((d : ℝ)-1)/1020 := by
    let q := n/d
    let r := n%d
    have hr : r < d := Nat.mod_lt _ hd
    have hq : 0 < q := Nat.div_pos (by omega) hd
    have hnq : q ≤ n := Nat.div_le_self _ _
    have hsum : r + d*q = n := Nat.mod_add_div n d

    have hden : 1020 ≤ d*q := by omega
    have hdenR : (1020 : ℝ) ≤ (d : ℝ)*(q : ℝ) := by exact_mod_cast hden
    have hsumR : (r : ℝ) + (d : ℝ)*(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    have hrR : (r : ℝ) ≤ (d : ℝ)-1 := by
      have hh : r + 1 ≤ d := by omega
      have hc : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hh
      linarith only [hc]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hprod : (0 : ℝ) < (d : ℝ)*(q : ℝ) := mul_pos hdR hqR
    have hquot : (n : ℝ)/((d : ℝ)*(q : ℝ)) - 1 = (r : ℝ)/((d : ℝ)*(q : ℝ)) := by
      field_simp
      linarith
    have hlog : Real.log n - Real.log q =
        Real.log d + Real.log ((n : ℝ)/((d : ℝ)*(q : ℝ))) := by
      rw [Real.log_div hnR.ne' hprod.ne', Real.log_mul hdR.ne' hqR.ne']
      ring
    have hrdiv : (r : ℝ)/((d : ℝ)*(q : ℝ)) ≤ ((d : ℝ)-1)/1020 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenR).trans
        (div_le_div_of_nonneg_right hrR (by norm_num))
    have hlogbound := Real.log_le_sub_one_of_pos (div_pos hnR hprod)
    have hH := harmonic_Ioc_le q hq n hnq
    change (∑ m ∈ Ioc q n, (1 : ℝ)/m) ≤ _
    linarith only [hlog, hH, hlogbound, hquot, hrdiv]

  have harmonic_Ioc_ge_log (h n : ℕ) (hn : h ≤ n) :
      Real.log ((n+1 : ℕ) : ℝ) - Real.log ((h+1 : ℕ) : ℝ) ≤
        ∑ m ∈ Ioc h n, (1 : ℝ)/m := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk]
      have h₁ : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
      have h₂ : (0 : ℝ) < ((k+1+1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
      rw [Real.log_div h₂.ne' h₁.ne'] at hlog
      have he : ((k+1+1 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ) - 1 =
          1 / ((k+1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith

  have harmonic_six_extra {n : ℕ} (hn : 1024 ≤ n) :
      (∑ m ∈ Ioc (n/7) (n/6), (1 : ℝ)/m) ≤ Real.log (7/6) + 6/1018 := by
    let a := n/6
    let b := n/7
    have ha6 : a*6 ≤ n := Nat.div_mul_le_self _ _
    have hb7 : b*7 ≤ n := Nat.div_mul_le_self _ _
    have hb0 : 0 < b := Nat.div_pos (by omega) (by decide)
    have hab : b ≤ a := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have ha0 : 0 < a := hb0.trans_le hab
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have H := harmonic_Ioc_le b hb0 a hab
    have hA : (a : ℝ)*6 ≤ n := by exact_mod_cast ha6
    have hrat : (a : ℝ)/b ≤ (7/6 : ℝ) * ((n : ℝ)/(7*(b : ℝ))) := by
      calc
        _ ≤ ((n : ℝ)/6)/b := div_le_div_of_nonneg_right
          ((le_div_iff₀ (by norm_num)).2 hA) hbR.le
        _ = _ := by field_simp <;> ring
    have hlog := Real.log_le_log (div_pos haR hbR) hrat
    have hden : (0 : ℝ) < 7 * (b : ℝ) := by positivity
    have hrat' : (0 : ℝ) < (n : ℝ)/(7*(b : ℝ)) := by positivity
    rw [Real.log_div haR.ne' hbR.ne', Real.log_mul (by norm_num) hrat'.ne'] at hlog
    have hlog' := Real.log_le_sub_one_of_pos hrat'
    let r := n%7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hs : r + 7*b = n := Nat.mod_add_div n 7
    have hbase : 1018 ≤ 7*b := by omega
    have hbaseR : (1018 : ℝ) ≤ 7 * (b : ℝ) := by exact_mod_cast hbase
    have hsR : (r : ℝ) + 7*(b : ℝ) = n := by exact_mod_cast hs
    have hrR : (r : ℝ) ≤ 6 := by exact_mod_cast (show r ≤ 6 by omega)
    have hv : (n : ℝ)/(7*(b : ℝ))-1 = (r : ℝ)/(7*(b : ℝ)) := by
      field_simp
      linarith
    have hu : (r : ℝ)/(7*(b : ℝ)) ≤ 6/1018 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hbaseR).trans
        (div_le_div_of_nonneg_right hrR (by norm_num))
    change (∑ m ∈ Ioc b a, (1 : ℝ)/m) ≤ _
    linarith only [H,hlog,hlog',hv,hu]

  have harmonic_pair_lower {n : ℕ} (hn : 1024 ≤ n) :
      Real.log (7/6) - 14/1024 ≤ (∑ t ∈ Ioc (n/14) (n/12), (1 : ℝ)/t) := by
    let l := n/14
    let u := n/12
    have hl14 : l*14 ≤ n := Nat.div_mul_le_self _ _
    have hlu : l ≤ u := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hu12 : n < (u+1)*12 := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : ((l+1 : ℕ) : ℝ) ≤ (n : ℝ)/14+1 := by
      have hlR : (l : ℝ)*14 ≤ n := by exact_mod_cast hl14
      push_cast
      linarith
    have hU : (n : ℝ)/12 ≤ ((u+1 : ℕ) : ℝ) := by
      have huR : (n : ℝ) < ((u+1 : ℕ) : ℝ)*12 := by exact_mod_cast hu12
      linarith
    have hlR' : (0 : ℝ) < ((l+1 : ℕ) : ℝ) := by positivity
    have huR' : (0 : ℝ) < ((u+1 : ℕ) : ℝ) := by positivity
    have hright : (0 : ℝ) < (n : ℝ)/14+1 := by positivity
    have hleft : (0 : ℝ) < 1 + 14/(n : ℝ) := by positivity
    have hratio :
        (7/6 : ℝ)/(1+14/(n : ℝ)) ≤ ((u+1 : ℕ) : ℝ)/((l+1 : ℕ) : ℝ) := by
      rw [show (7/6 : ℝ)/(1+14/(n : ℝ)) = ((n : ℝ)/12)/((n : ℝ)/14+1) by
        field_simp
        ring]
      apply (div_le_div_iff₀ hright hlR').2
      exact (mul_le_mul_of_nonneg_right hU hlR'.le).trans (mul_le_mul_of_nonneg_left hL huR'.le)
    have hlog := Real.log_le_log (div_pos (by norm_num) hleft) hratio
    rw [Real.log_div (by norm_num) hleft.ne', Real.log_div huR'.ne' hlR'.ne'] at hlog
    have hh := harmonic_Ioc_ge_log l u hlu
    have hlog' := Real.log_le_sub_one_of_pos hleft
    have hnR' : (1024 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : (14 : ℝ)/n ≤ 14/1024 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR'
    change _ ≤ ∑ t ∈ Ioc l u, (1 : ℝ)/t
    linarith only [hlog,hlog',hh,hd]

  have weight_nine_total (n : ℕ) :
      (∑ m ∈ Icc 1 n, weightNine n m) =
        (∑ m ∈ Icc 1 n, weight n m) +
          (2/15) * (∑ m ∈ Ioc (n/7) (n/6), (1 : ℚ)/m) := by
    unfold weightNine
    rw [sum_add_distrib, mul_sum, ← sum_filter]
    have h : ((Icc 1 n).filter (fun m => 6*m ≤ n ∧ n < 7*m)) = Ioc (n/7) (n/6) := by
      ext m
      simp only [mem_filter,mem_Icc,mem_Ioc]
      have h1 : n/7 < m ↔ n < 7*m := by
        rw [mul_comm 7 m]
        exact Nat.div_lt_iff_lt_mul (by decide)
      have h2 : m ≤ n/6 ↔ 6*m ≤ n := by
        rw [mul_comm 6 m]
        exact Nat.le_div_iff_mul_le (by decide)
      rw [h1, h2]
      omega
    rw [h]
    congr 1
    apply sum_congr rfl
    intro m hm
    ring_nf

  have harmonic_le_one_up_to_nine_multiples {n : ℕ} {A : Finset ℕ} (hn : 1024 ≤ n)
      (hA : ∀ a ∈ A, 0 < a ∧ a ≤ n)
      (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
      (hband : ∀ a ∈ A, n < 10*a) :
      (∑ a ∈ A, (1 : ℚ) / a) ≤ 1 := by
    have H := harmonic_plus_forced_penalty hA hpair hband
    rw [weight_nine_total, weight_total_decomposition] at H
    have ht (t : ℕ) :
        (1 : ℚ)/(18*(t : ℚ)) = (1/18)*(1/(t : ℚ)) := by ring_nf
    simp_rw [ht, ← mul_sum] at H
    have HQ : (((∑ a ∈ A, (1 : ℚ) / a) +
        (1/18) * (∑ t ∈ Ioc (n/14) (n/12), (1 : ℚ)/t) : ℚ) : ℝ) ≤
        ((((1/2) * (∑ m ∈ Ioc (n/2) n, (1 : ℚ)/m) +
        (1/3) * (∑ m ∈ Ioc (n/3) n, (1 : ℚ)/m) +
        (1/6) * (∑ m ∈ Ioc (n/5) n, (1 : ℚ)/m)) +
        (2/15) * (∑ m ∈ Ioc (n/7) (n/6), (1 : ℚ)/m) : ℚ) : ℝ) := by exact_mod_cast H
    push_cast at HQ
    have H2 := harmonic_floor_band_1024 hn (show 0 < 2 by decide) (show 2 ≤ 5 by decide)
    have H3 := harmonic_floor_band_1024 hn (show 0 < 3 by decide) (show 3 ≤ 5 by decide)
    have H5 := harmonic_floor_band_1024 hn (show 0 < 5 by decide) (show 5 ≤ 5 by decide)
    push_cast at H2 H3 H5
    have H6 := harmonic_six_extra hn
    have HL := harmonic_pair_lower hn
    have hlog7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7/6 by norm_num)
    have hlogs := Real.log_two_lt_d9
    have hlogs' := Real.log_three_lt_d9
    have hlogs'' := Real.log_five_lt_d9
    have h : (∑ a ∈ A, (1 : ℝ) / a) ≤ 1 := by
      linarith only [HQ,H2,H3,H5,H6,HL,hlog7,hlogs,hlogs',hlogs'']
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h
  constructor
  · intro n A hA hlarge hsmall hband
    have hmem : ∀ a ∈ A, 0 < a ∧ a ≤ n := by
      intro a ha
      exact mem_Icc.mp (hA.1 ha)
    exact loss_le_uncovered_of_harmonic (fun a ha => (hmem a ha).1)
      (OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA)
      (harmonic_le_one_five_large_members hmem (fun a ha b hb hne => hA.2 ha hb hne)
        hband hlarge hsmall)
  · intro n A hA hn hband
    have hmem : ∀ a ∈ A, 0 < a ∧ a ≤ n := by
      intro a ha

      exact mem_Icc.mp (hA.1 ha)
    exact loss_le_uncovered_of_harmonic (fun a ha => (hmem a ha).1)
      (OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA)
      (harmonic_le_one_up_to_nine_multiples hn hmem (fun a ha b hb hne => hA.2 ha hb hne) hband)

private theorem loss_of_integer_weights {n D : ℕ} {A : Finset ℕ}
    (hD : 0 < D) (hA : Erdos542.IsLcmFree n A) (hsqrt : ∀ a ∈ A, n < a*a)
    (w : ℕ → ℕ) (hweight : ∑ m ∈ Icc 1 n, w m ≤ D)
    (hcover : ∀ a ∈ Icc 1 n, n < a*a →
      D ≤ a * ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), w m) :
    (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ) := by
  let M (a : ℕ) := (Icc 1 n).filter (fun m => a ∣ m)
  have hd : (↑A : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro m hm₁ hm₂
    obtain ⟨hm, hda⟩ := mem_filter.mp hm₁
    have hdb := (mem_filter.mp hm₂).2
    have h := Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd hda hdb)
    exact (not_lt_of_ge (h.trans (mem_Icc.mp hm).2)) (hA.2 ha hb hab)
  have hsum : (∑ m ∈ A.biUnion M, w m) ≤ D := by
    apply (sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)).trans hweight
    intro m hm
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp ha).1
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  have hharm : (∑ a ∈ A, (1 : ℚ)/a) ≤ 1 := by
    calc
      _ ≤ ∑ a ∈ A, ((∑ m ∈ M a, w m : ℕ) : ℚ)/D := by
        apply sum_le_sum
        intro a ha
        have haQ : (0 : ℚ) < a := by exact_mod_cast (mem_Icc.mp (hA.1 ha)).1
        apply (div_le_div_iff₀ haQ hDQ).mpr
        rw [one_mul, mul_comm]
        exact_mod_cast (hcover a (hA.1 ha) (hsqrt a ha))
      _ = ((∑ m ∈ A.biUnion M, w m : ℕ) : ℚ)/D := by
        rw [← sum_div, ← Nat.cast_sum, ← sum_biUnion hd]
      _ ≤ 1 := (div_le_one hDQ).mpr (by exact_mod_cast hsum)
  have hterm : ∀ a ∈ A, ((n % a : ℕ) : ℚ) / a =
      (n : ℚ) * ((1 : ℚ) / a) - ((n / a : ℕ) : ℚ) := by
    intro a ha
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp (hA.1 ha)).1)
    have hdm : (n : ℚ) = (a : ℚ) * ((n / a : ℕ) : ℚ) + ((n % a : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n a).symm
    field_simp
    linarith
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
  have hcount := OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA
  have hcountQ : (∑ a ∈ A, ((n / a : ℕ) : ℚ)) +
      ((Erdos542.uncovered n A).card : ℚ) = n := by exact_mod_cast hcount
  have hnQ : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- An integer weight certificate for each remaining finite threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, 42 ≤ n → n < 1024 → ∃ w : ℕ → ℕ,
    (∑ m ∈ Icc 1 n, w m) ≤ 1000000000 ∧
    ∀ a ∈ Icc 1 n, n < a*a →
      1000000000 ≤ a * ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), w m

/-- Large thresholds outside the nine-multiple range. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 12 ≤ n → Erdos542.IsLcmFree n A →
    (∀ a ∈ A, n < a*a) → (∃ a ∈ A, 4*a ≤ n) →
    1024 ≤ n → (∃ a ∈ A, 10*a ≤ n) →
    (∑ a ∈ A, ((n % a : ℕ) : ℚ)/a) ≤ ((Erdos542.uncovered n A).card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H2 := by
  intro hfinite hlarge n A hn hA hsqrt hsmall
  by_cases hn' : n < 1024
  · by_cases hb : ∀ a ∈ A, n < 6*a
    · exact resolved_bands.1 n A hA hsqrt hsmall hb
    · push Not at hb
      obtain ⟨a, ha, ha6⟩ := hb
      have ha7 : 7 ≤ a := by
        by_contra! hh
        have hs := hsqrt a ha
        have hle : a*a ≤ 6*a := Nat.mul_le_mul_right a (by omega)
        omega
      have hn42 : 42 ≤ n := by omega
      obtain ⟨w, hw, hcover⟩ := hfinite n hn42 hn'
      exact loss_of_integer_weights (by decide) hA hsqrt w hw hcover
  · have hn'' : 1024 ≤ n := Nat.le_of_not_lt hn'
    by_cases hb : ∀ a ∈ A, n < 10*a
    · exact resolved_bands.2 n A hA hn'' hb
    · push Not at hb
      exact hlarge n A hn hA hsqrt hsmall hn'' hb

end OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2


