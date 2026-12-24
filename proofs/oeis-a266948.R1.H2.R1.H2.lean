import OMAReductions.R_oeis_a266948_R1_H2_R1

-- Step oeis-a266948.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

private def good210 (n : ℕ) : Bool :=
  decide (Nat.Coprime n 210) && decide (n % 7 ≠ 3) && decide (n % 7 ≠ 4)

private def good210Prefix (r : ℕ) : ℕ :=
  ((Finset.range (r + 1)).filter fun k => good210 k = true).card

private lemma good210_mod (n : ℕ) : good210 n = good210 (n % 210) := by
  have hcop : Nat.Coprime n 210 ↔ Nat.Coprime (n % 210) 210 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm n 210, Nat.gcd_rec 210 n]
  have h7 : n % 7 = (n % 210) % 7 := by omega
  unfold good210
  simp only [hcop, h7]

private lemma good210_full :
    ((Finset.range 210).filter fun k => good210 k = true).card = 32 := by
  decide

private lemma good210_block (q : ℕ) :
    ((Finset.Ico (210 * q) (210 * (q + 1))).filter fun k => good210 k = true).card = 32 := by
  have hbij :
      ((Finset.Ico (210 * q) (210 * (q + 1))).filter fun k => good210 k = true) =
        ((Finset.range 210).filter fun r => good210 r = true).image (fun r => 210 * q + r) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hg⟩
      refine ⟨k - 210 * q, ⟨by omega, ?_⟩, by omega⟩
      rw [good210_mod k] at hg
      have hmod : k % 210 = k - 210 * q := by omega
      rwa [hmod] at hg
    · rintro ⟨r, ⟨hr, hg⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [good210_mod (210 * q + r)]
      have hmod : (210 * q + r) % 210 = r := by omega
      rwa [hmod]
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), good210_full]

private lemma good210_range_mul (q : ℕ) :
    ((Finset.range (210 * q)).filter fun k => good210 k = true).card = 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range (210 * (q + 1)) =
        Finset.range (210 * q) ∪ Finset.Ico (210 * q) (210 * (q + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (210 * q)) (Finset.Ico (210 * q) (210 * (q + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, good210_block q]
    ring

private lemma good210_range_le (x : ℕ) :
    ((Finset.range (x + 1)).filter fun k => good210 k = true).card =
      32 * (x / 210) + good210Prefix (x % 210) := by
  set q := x / 210
  set r := x % 210
  have hsplit : Finset.range (x + 1) =
      Finset.range (210 * q) ∪ Finset.Ico (210 * q) (210 * q + (r + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (210 * q)) (Finset.Ico (210 * q) (210 * q + (r + 1))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ico] at hk2
    omega
  have htail :
      ((Finset.Ico (210 * q) (210 * q + (r + 1))).filter fun k => good210 k = true).card =
        good210Prefix r := by
    unfold good210Prefix
    have hbij :
        ((Finset.Ico (210 * q) (210 * q + (r + 1))).filter fun k => good210 k = true) =
          ((Finset.range (r + 1)).filter fun t => good210 t = true).image (fun t => 210 * q + t) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hg⟩
        refine ⟨k - 210 * q, ⟨by omega, ?_⟩, by omega⟩
        rw [good210_mod k] at hg
        have hmod : k % 210 = k - 210 * q := by omega
        rwa [hmod] at hg
      · rintro ⟨t, ⟨ht, hg⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [good210_mod (210 * q + t)]
        have hmod : (210 * q + t) % 210 = t := by omega
        rwa [hmod]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega)]
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    good210_range_mul q, htail]

private lemma mem_good210_of_gt7 {p : ℕ} (hp : p.Prime) (hp2 : (p * p - 2).Prime) (h7 : 7 < p) :
    good210 p = true := by
  unfold good210
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have h5 : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h; omega
  have h7d : ¬ 7 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp h; omega
  have hcop : Nat.Coprime p 210 := by
    have c2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have c3 : Nat.Coprime p 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have c5 : Nat.Coprime p 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
    have c7 : Nat.Coprime p 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7d).symm
    simpa using c2.mul_right (c3.mul_right (c5.mul_right c7))
  have hp2_ge64 : 64 ≤ p * p := by nlinarith
  have hmod7 : p % 7 ≠ 3 ∧ p % 7 ≠ 4 := by
    constructor <;> intro hm
    · have hdvd : 7 ∣ p * p - 2 := by
        apply Nat.dvd_of_mod_eq_zero
        have hsq : (p * p) % 7 = 2 := by rw [Nat.mul_mod, hm]
        omega
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp2).mp hdvd
      omega
    · have hdvd : 7 ∣ p * p - 2 := by
        apply Nat.dvd_of_mod_eq_zero
        have hsq : (p * p) % 7 = 2 := by rw [Nat.mul_mod, hm]
        omega
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp2).mp hdvd
      omega
  exact ⟨⟨hcop, hmod7.1⟩, hmod7.2⟩

private lemma prefix_bound : ∀ r : Fin 210, 4 + good210Prefix r.val ≤ 6 + r.val / 6 := by
  decide +kernel

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private def fastSieve (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (2 ≤ p * p - 2) &&
    smallPrimes.all fun q =>
      (decide (p == q) || decide (p % q ≠ 0)) &&
      (decide (p * p - 2 == q) || decide ((p * p - 2) % q ≠ 0))

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  decide

private lemma fastSieve_of_primes {p : ℕ} (hp : p.Prime) (hp2 : (p * p - 2).Prime) :
    fastSieve p = true := by
  unfold fastSieve
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  refine ⟨⟨hp.two_le, hp2.two_le⟩, ?_⟩
  intro q hq
  have hqP : q.Prime := smallPrimes_prime q hq
  constructor
  · by_cases h : p = q
    · exact Or.inl h
    · right
      intro hm
      exact h ((Nat.prime_dvd_prime_iff_eq hqP hp).mp (Nat.dvd_of_mod_eq_zero hm)).symm
  · by_cases h : p * p - 2 = q
    · exact Or.inl h
    · right
      intro hm
      exact h ((Nat.prime_dvd_prime_iff_eq hqP hp2).mp (Nat.dvd_of_mod_eq_zero hm)).symm

private lemma sqr_le_fast {a b : ℕ} (hab : a ≤ b) :
    ((Finset.range (a + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤
      ((Finset.range (b + 1)).filter fun p => fastSieve p = true).card := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, fastSieve_of_primes hp.2.1 hp.2.2⟩

private lemma fast_82 : ((Finset.range 83).filter fun p => fastSieve p = true).card ≤ 12 := by
  decide +kernel

private lemma fast_88 : ((Finset.range 89).filter fun p => fastSieve p = true).card ≤ 13 := by
  decide +kernel

private lemma fast_102 : ((Finset.range 103).filter fun p => fastSieve p = true).card ≤ 14 := by
  decide +kernel

private lemma fast_130 : ((Finset.range 131).filter fun p => fastSieve p = true).card ≤ 17 := by
  decide +kernel

private lemma fast_166 : ((Finset.range 167).filter fun p => fastSieve p = true).card ≤ 21 := by
  decide +kernel

private lemma fast_228 : ((Finset.range 229).filter fun p => fastSieve p = true).card ≤ 27 := by
  decide +kernel

private lemma fast_358 : ((Finset.range 359).filter fun p => fastSieve p = true).card ≤ 38 := by
  decide +kernel

private lemma fast_419 : ((Finset.range 420).filter fun p => fastSieve p = true).card ≤ 42 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a266948_R1_H2_R1.H2 := by
  intro x hx
  change ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤ x / 6
  by_cases h420 : 420 ≤ x
  · have hsub :
        ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime) ⊆
          ({2, 3, 5, 7} : Finset ℕ) ∪
            ((Finset.range (x + 1)).filter fun k => good210 k = true) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      by_cases h7 : p ≤ 7
      · apply Finset.mem_union_left
        have hprime := hp.2.1
        interval_cases p
        · exact absurd hprime (by decide)
        · exact absurd hprime (by decide)
        · simp
        · simp
        · exact absurd hprime (by decide)
        · simp
        · exact absurd hprime (by decide)
        · simp
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hp.1, mem_good210_of_gt7 hp.2.1 hp.2.2 (by omega)⟩
    have hcard :
        ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p * p - 2).Prime).card ≤
          4 + (32 * (x / 210) + good210Prefix (x % 210)) := by
      calc
        _ ≤ (({2, 3, 5, 7} : Finset ℕ) ∪
            ((Finset.range (x + 1)).filter fun k => good210 k = true)).card :=
          Finset.card_le_card hsub
        _ ≤ ({2, 3, 5, 7} : Finset ℕ).card +
            ((Finset.range (x + 1)).filter fun k => good210 k = true).card :=
          Finset.card_union_le _ _
        _ = 4 + (32 * (x / 210) + good210Prefix (x % 210)) := by
          rw [good210_range_le x]
          rfl
    have hpre := prefix_bound ⟨x % 210, Nat.mod_lt x (by decide)⟩
    dsimp only at hpre
    omega
  · by_cases h1 : x ≤ 82
    · exact (sqr_le_fast h1).trans (fast_82.trans (by omega))
    · by_cases h2 : x ≤ 88
      · exact (sqr_le_fast h2).trans (fast_88.trans (by omega))
      · by_cases h3 : x ≤ 102
        · exact (sqr_le_fast h3).trans (fast_102.trans (by omega))
        · by_cases h4 : x ≤ 130
          · exact (sqr_le_fast h4).trans (fast_130.trans (by omega))
          · by_cases h5 : x ≤ 166
            · exact (sqr_le_fast h5).trans (fast_166.trans (by omega))
            · by_cases h6 : x ≤ 228
              · exact (sqr_le_fast h6).trans (fast_228.trans (by omega))
              · by_cases h7 : x ≤ 358
                · exact (sqr_le_fast h7).trans (fast_358.trans (by omega))
                · exact (sqr_le_fast (by omega : x ≤ 419)).trans (fast_419.trans (by omega))
