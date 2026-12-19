import OMAReductions.R_oeis_a338338_R1

-- Proof oeis-a338338.R1.H1 of step oeis-a338338.R1.H1
-- Credit: @josephabickel

/-!
# The greedy rule for A338338

In a lexicographically least valid sequence, the value at n is at most every unused
locally admissible candidate v. The prefix is extended by placing v at n and then
completing every open prime run with a finite product of the primes in v, followed
by an infinite tail of triple products of fresh large primes. The resulting sequence
is valid and agrees with the original prefix, so minimality forces a n ≤ v.
-/

namespace OMA.R_oeis_a338338_R1_H1

open OMA.S_oeis_a338338 OMA.R_oeis_a338338_R1

lemma infinite_primes_gt (M : ℕ) :
    (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ M < p)).Infinite := by
  intro hf
  let s := hf.toFinset
  let B := s.sup id
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (M + 1) (B + 1))
  have hpM : M < p := by omega
  have hmem : p ∈ s := hf.mem_toFinset.mpr ⟨hp, hpM⟩
  have hpB : p ≤ B := Finset.le_sup (f := id) hmem
  omega

lemma filter_prod_dvd (v : ℕ) (P : ℕ → Prop) [DecidablePred P] (_hv : 0 < v) :
    (v.primeFactors.filter P).prod id ∣ v := by
  have hsub : (v.primeFactors.filter P).prod id ∣ v.primeFactors.prod id :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  exact dvd_trans hsub (Nat.prod_primeFactors_dvd v)

lemma prime_dvd_filter_prod {v p : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hp : p.Prime) (_hv : 0 < v) :
    p ∣ (v.primeFactors.filter P).prod id ↔ p ∈ v.primeFactors ∧ P p := by
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) id).mp hdvd
    have hqf := Finset.mem_filter.mp hq
    have hqP : q.Prime := (Nat.mem_primeFactors.mp hqf.1).1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq
    rw [heq]
    exact ⟨hqf.1, hqf.2⟩
  · intro ⟨hpF, hP⟩
    have : p ∈ v.primeFactors.filter P := Finset.mem_filter.mpr ⟨hpF, hP⟩
    exact Finset.dvd_prod_of_mem id this

end OMA.R_oeis_a338338_R1_H1

open OMA.S_oeis_a338338 OMA.R_oeis_a338338_R1 OMA.R_oeis_a338338_R1_H1

theorem OMA.solution : OMA.R_oeis_a338338_R1.H1 := by
  intro a ha n hn v hv hfresh hadm1 hadm2
  let A : ℕ := (v.primeFactors.filter (fun p : ℕ => n = 1 ∨ ¬ p ∣ a (n - 1))).prod id
  let B : ℕ := (v.primeFactors.filter
    (fun p : ℕ => 2 ≤ n ∧ p ∣ a (n - 1) ∧ (n = 2 ∨ ¬ p ∣ a (n - 2)))).prod id
  let M : ℕ := max v ((Finset.Icc 1 (n - 1)).sup a)
  have hA_dvd : A ∣ v := filter_prod_dvd v _ hv
  have hB_dvd : B ∣ v := filter_prod_dvd v _ hv
  have hA_pos : 0 < A := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hpP : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have : p ≠ 0 := hpP.ne_zero
    exact this (by simpa using hp0)
  have hB_pos : 0 < B := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hpP : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have : p ≠ 0 := hpP.ne_zero
    exact this (by simpa using hp0)
  have hA_le : A ≤ M := (Nat.le_of_dvd hv hA_dvd).trans (le_max_left _ _)
  have hB_le : B ≤ M := (Nat.le_of_dvd hv hB_dvd).trans (le_max_left _ _)
  have hvM : v ≤ M := le_max_left _ _
  have hpref_le : ∀ i, 1 ≤ i → i < n → a i ≤ M := by
    intro i hi hin
    have himem : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hi, by omega⟩
    exact (Finset.le_sup (f := a) himem).trans (le_max_right _ _)
  let q : ℕ → ℕ := fun j => Nat.nth (fun p : ℕ => p.Prime ∧ M < p) j
  have hinf := infinite_primes_gt M
  have hqP : ∀ j, (q j).Prime := fun j => (Nat.nth_mem_of_infinite hinf j).1
  have hqM : ∀ j, M < q j := fun j => (Nat.nth_mem_of_infinite hinf j).2
  have hq_lt : ∀ i j, i < j → q i < q j := by
    intro i j hij
    exact (Nat.nth_strictMono hinf) hij
  have hq_inj : ∀ i j, q i = q j → i = j := by
    intro i j h
    exact (Nat.nth_strictMono hinf).injective h
  let b : ℕ → ℕ := fun k =>
    if k < n then a k
    else if k = n then v
    else if k = n + 1 then A * B * q 0
    else if k = n + 2 then A * q 0 * q 1
    else q (k - n - 3) * q (k - n - 2) * q (k - n - 1)
  have b_lt : ∀ k, k < n → b k = a k := by
    intro k hk
    dsimp only [b]
    rw [if_pos hk]
  have b_n : b n = v := by
    dsimp only [b]
    rw [if_neg (by omega : ¬ n < n), if_pos (rfl : n = n)]
  have b_n1 : b (n + 1) = A * B * q 0 := by
    dsimp only [b]
    rw [if_neg (by omega : ¬ n + 1 < n), if_neg (by omega : n + 1 ≠ n), if_pos (rfl : n + 1 = n + 1)]
  have b_n2 : b (n + 2) = A * q 0 * q 1 := by
    dsimp only [b]
    rw [if_neg (by omega : ¬ n + 2 < n), if_neg (by omega : n + 2 ≠ n),
      if_neg (by omega : n + 2 ≠ n + 1), if_pos (rfl : n + 2 = n + 2)]
  have b_ge : ∀ k, n + 3 ≤ k → b k = q (k - n - 3) * q (k - n - 2) * q (k - n - 1) := by
    intro k hk
    dsimp only [b]
    rw [if_neg (by omega : ¬ k < n), if_neg (by omega : k ≠ n),
      if_neg (by omega : k ≠ n + 1), if_neg (by omega : k ≠ n + 2)]
  have hbpos : ∀ k, 1 ≤ k → 0 < b k := by
    intro k hk
    by_cases hlt : k < n
    · rw [b_lt k hlt]
      exact ha.1.1 k hk
    · by_cases heqn : k = n
      · subst heqn
        rw [b_n]; exact hv
      · by_cases heq1 : k = n + 1
        · subst heq1
          rw [b_n1]
          exact Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) (hqP 0).pos
        · by_cases heq2 : k = n + 2
          · subst heq2
            rw [b_n2]
            exact Nat.mul_pos (Nat.mul_pos hA_pos (hqP 0).pos) (hqP 1).pos
          · have hk3 : n + 3 ≤ k := by omega
            rw [b_ge k hk3]
            exact Nat.mul_pos (Nat.mul_pos (hqP _).pos (hqP _).pos) (hqP _).pos
  have hq_not_dvd_le : ∀ j t, 0 < t → t ≤ M → ¬ q j ∣ t := by
    intro j t htpos ht hdiv
    have : q j ≤ t := Nat.le_of_dvd htpos hdiv
    have : M < t := lt_of_lt_of_le (hqM j) this
    omega
  have hA_dvd_iff : ∀ p, p.Prime → (p ∣ A ↔ p ∈ v.primeFactors ∧ (n = 1 ∨ ¬ p ∣ a (n - 1))) := by
    intro p hp
    exact prime_dvd_filter_prod (fun p : ℕ => n = 1 ∨ ¬ p ∣ a (n - 1)) hp hv
  have hB_dvd_iff : ∀ p, p.Prime →
      (p ∣ B ↔ p ∈ v.primeFactors ∧ 2 ≤ n ∧ p ∣ a (n - 1) ∧ (n = 2 ∨ ¬ p ∣ a (n - 2))) := by
    intro p hp
    exact prime_dvd_filter_prod
      (fun p : ℕ => 2 ≤ n ∧ p ∣ a (n - 1) ∧ (n = 2 ∨ ¬ p ∣ a (n - 2))) hp hv
  have hAB_coprime : Nat.Coprime A B := by
    refine (Nat.coprime_iff_gcd_eq_one).mpr ?_
    by_contra hne
    have hne1 : Nat.gcd A B ≠ 1 := hne
    have hp : (Nat.gcd A B).minFac.Prime := Nat.minFac_prime hne1
    have hdA : (Nat.gcd A B).minFac ∣ A :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left A B)
    have hdB : (Nat.gcd A B).minFac ∣ B :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right A B)
    have hAf := (hA_dvd_iff _ hp).mp hdA
    have hBf := (hB_dvd_iff _ hp).mp hdB
    rcases hAf.2 with hn1 | hnot
    · omega
    · exact hnot hBf.2.2.1
  have hAB_dvd : A * B ∣ v := Nat.Coprime.mul_dvd_of_dvd_of_dvd hAB_coprime hA_dvd hB_dvd
  have hAB_le : A * B ≤ M := (Nat.le_of_dvd hv hAB_dvd).trans hvM
  have hq_not_dvd_A : ∀ j, ¬ q j ∣ A := fun j => hq_not_dvd_le j A hA_pos hA_le
  have hq_not_dvd_B : ∀ j, ¬ q j ∣ B := fun j => hq_not_dvd_le j B hB_pos hB_le
  have hq_not_dvd_v : ∀ j, ¬ q j ∣ v := fun j => hq_not_dvd_le j v hv hvM
  have hq_not_dvd_pref : ∀ j i, 1 ≤ i → i < n → ¬ q j ∣ a i := by
    intro j i hi hin
    exact hq_not_dvd_le j (a i) (ha.1.1 i hi) (hpref_le i hi hin)
  have q_dvd_iff : ∀ j k, 1 ≤ k → (q j ∣ b k ↔ k = n + j + 1 ∨ k = n + j + 2 ∨ k = n + j + 3) := by
    intro j k hk
    constructor
    · intro hdvd
      by_cases hlt : k < n
      · exact absurd hdvd (by rw [b_lt k hlt]; exact hq_not_dvd_pref j k hk hlt)
      · by_cases heqn : k = n
        · subst heqn
          exact absurd (by simpa [b_n] using hdvd) (hq_not_dvd_v j)
        · by_cases heq1 : k = n + 1
          · subst heq1
            have hcases : q j ∣ A ∨ q j ∣ B ∨ q j ∣ q 0 := by
              have := (by simpa [b_n1] using hdvd)
              rcases (hqP j).dvd_mul.mp this with hAB | hq0
              · rcases (hqP j).dvd_mul.mp hAB with hA | hB
                · exact Or.inl hA
                · exact Or.inr (Or.inl hB)
              · exact Or.inr (Or.inr hq0)
            rcases hcases with hA | hB | hq0
            · exact absurd hA (hq_not_dvd_A j)
            · exact absurd hB (hq_not_dvd_B j)
            · have hj0 : j = 0 := hq_inj j 0 (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP 0) |>.mp hq0)
              subst hj0
              omega
          · by_cases heq2 : k = n + 2
            · subst heq2
              have hcases : q j ∣ A ∨ q j ∣ q 0 ∨ q j ∣ q 1 := by
                have := (by simpa [b_n2] using hdvd)
                rcases (hqP j).dvd_mul.mp this with hAq0 | hq1
                · rcases (hqP j).dvd_mul.mp hAq0 with hA | hq0
                  · exact Or.inl hA
                  · exact Or.inr (Or.inl hq0)
                · exact Or.inr (Or.inr hq1)
              rcases hcases with hA | hq0 | hq1
              · exact absurd hA (hq_not_dvd_A j)
              · have hj0 : j = 0 := hq_inj j 0 (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP 0) |>.mp hq0)
                subst hj0
                omega
              · have hj1 : j = 1 := hq_inj j 1 (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP 1) |>.mp hq1)
                subst hj1
                omega
            · have hk3 : n + 3 ≤ k := by omega
              have hcases : q j = q (k - n - 3) ∨ q j = q (k - n - 2) ∨ q j = q (k - n - 1) := by
                have := (by rw [b_ge k hk3] at hdvd; exact hdvd)
                rcases (hqP j).dvd_mul.mp this with h12 | h3
                · rcases (hqP j).dvd_mul.mp h12 with h1 | h2
                  · exact Or.inl (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP _) |>.mp h1)
                  · exact Or.inr (Or.inl (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP _) |>.mp h2))
                · exact Or.inr (Or.inr (Nat.prime_dvd_prime_iff_eq (hqP j) (hqP _) |>.mp h3))
              rcases hcases with h1 | h2 | h3
              · have hj : j = k - n - 3 := hq_inj _ _ h1
                omega
              · have hj : j = k - n - 2 := hq_inj _ _ h2
                omega
              · have hj : j = k - n - 1 := hq_inj _ _ h3
                omega
    · intro hpos
      rcases hpos with hpos | hpos | hpos
      · -- k = n + j + 1
        subst hpos
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [b_n1]; exact dvd_mul_of_dvd_right (dvd_rfl : q 0 ∣ q 0) (A * B)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj2
          · -- j = 1, k = n+2
            have : n + 1 + 1 = n + 2 := by omega
            rw [this, b_n2]
            exact dvd_mul_of_dvd_right (dvd_rfl : q 1 ∣ q 1) _
          · -- j ≥ 2, k = n+j+1 ≥ n+3
            have hk3 : n + 3 ≤ n + j + 1 := by omega
            rw [b_ge _ hk3]
            have hidx0 : n + j + 1 - n - 3 = j - 2 := by omega
            have hidx1 : n + j + 1 - n - 2 = j - 1 := by omega
            have hidx2 : n + j + 1 - n - 1 = j := by omega
            rw [hidx0, hidx1, hidx2]
            exact dvd_mul_of_dvd_right (dvd_rfl : q j ∣ q j) _
      · -- k = n + j + 2
        subst hpos
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have : n + 0 + 2 = n + 2 := by omega
          rw [this, b_n2]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_rfl : q 0 ∣ q 0) A) (q 1)
        · have hk3 : n + 3 ≤ n + j + 2 := by omega
          rw [b_ge _ hk3]
          have hidx0 : n + j + 2 - n - 3 = j - 1 := by omega
          have hidx1 : n + j + 2 - n - 2 = j := by omega
          have hidx2 : n + j + 2 - n - 1 = j + 1 := by omega
          rw [hidx0, hidx1, hidx2]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_rfl : q j ∣ q j) _) _
      · -- k = n + j + 3
        subst hpos
        have hk3 : n + 3 ≤ n + j + 3 := by omega
        rw [b_ge _ hk3]
        have hidx0 : n + j + 3 - n - 3 = j := by omega
        have hidx1 : n + j + 3 - n - 2 = j + 1 := by omega
        have hidx2 : n + j + 3 - n - 1 = j + 2 := by omega
        rw [hidx0, hidx1, hidx2]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_rfl : q j ∣ q j) _) _
  have hb_gt : ∀ k, n < k → M < b k := by
    intro k hk
    by_cases heq1 : k = n + 1
    · subst heq1
      rw [b_n1]
      have : q 0 ≤ A * B * q 0 := Nat.le_mul_of_pos_left _ (Nat.mul_pos hA_pos hB_pos)
      exact lt_of_lt_of_le (hqM 0) this
    · by_cases heq2 : k = n + 2
      · subst heq2
        rw [b_n2]
        have : q 0 ≤ A * q 0 * q 1 := by
          have h1 : q 0 ≤ A * q 0 := Nat.le_mul_of_pos_left _ hA_pos
          have h2 : A * q 0 ≤ A * q 0 * q 1 := Nat.le_mul_of_pos_right _ (hqP 1).pos
          exact h1.trans h2
        exact lt_of_lt_of_le (hqM 0) this
      · have hk3 : n + 3 ≤ k := by omega
        rw [b_ge k hk3]
        have : q (k - n - 1) ≤ q (k - n - 3) * q (k - n - 2) * q (k - n - 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (hqP _).pos (hqP _).pos)
        exact lt_of_lt_of_le (hqM _) this
  have hbinj : Set.InjOn b (Set.Ici 1) := by
    have distinct : ∀ i j, 1 ≤ i → 1 ≤ j → i < j → b i ≠ b j := by
      intro i j hi1 hj1 hlt
      by_cases hjn : j < n
      · have hin : i < n := Nat.lt_trans hlt hjn
        intro heq
        have : a i = a j := by
          rw [← b_lt i hin, ← b_lt j hjn, heq]
        exact Nat.ne_of_lt hlt (ha.1.2.1 (Set.mem_Ici.mpr hi1) (Set.mem_Ici.mpr hj1) this)
      · have hjn' : n ≤ j := by omega
        by_cases hin : i < n
        · rw [b_lt i hin]
          rcases eq_or_lt_of_le hjn' with rfl | hjt
          · rw [b_n]
            exact hfresh i hi1 hin
          · intro heq
            have : a i ≤ M := hpref_le i hi1 hin
            have : M < b j := hb_gt j hjt
            omega
        · have hin' : n ≤ i := by omega
          by_cases hi0 : i = n
          · subst hi0
            have : M < b j := hb_gt j hlt
            intro h
            rw [b_n] at h
            omega
          · by_cases hi1' : i = n + 1
            · subst hi1'
              by_cases hj2 : j = n + 2
              · subst hj2
                intro h
                have heqAB : A * B * q 0 = A * q 0 * q 1 := by
                  rw [← b_n1, ← b_n2, h]
                have hpos : 0 < A * q 0 := Nat.mul_pos hA_pos (hqP 0).pos
                have hBeq : B = q 1 := by
                  have h1 : A * B * q 0 = B * (A * q 0) := by ring
                  have h2 : A * q 0 * q 1 = q 1 * (A * q 0) := by ring
                  rw [h1, h2] at heqAB
                  exact Nat.eq_of_mul_eq_mul_right hpos heqAB
                exact (hq_not_dvd_B 1) (by rw [← hBeq])
              · have hj3 : n + 3 ≤ j := by omega
                intro h
                have hq0i : q 0 ∣ b (n + 1) := by
                  rw [b_n1]; exact dvd_mul_of_dvd_right dvd_rfl _
                have hq0j : q 0 ∣ b j := by rw [← h]; exact hq0i
                have hjpos := (q_dvd_iff 0 j hj1).mp hq0j
                rcases hjpos with hjn1 | hjn2 | hjn3
                · omega
                · omega
                · have hb3 : b (n + 3) = q 0 * q 1 * q 2 := by
                    rw [b_ge (n + 3) (by omega)]
                    have i0 : n + 3 - n - 3 = 0 := by omega
                    have i1 : n + 3 - n - 2 = 1 := by omega
                    have i2 : n + 3 - n - 1 = 2 := by omega
                    rw [i0, i1, i2]
                  have heq3 : A * B * q 0 = q 0 * q 1 * q 2 := by
                    have : j = n + 3 := hjn3
                    rw [← b_n1, ← hb3, ← this]; exact h
                  have hABeq : A * B = q 1 * q 2 := by
                    have h1 : A * B * q 0 = (A * B) * q 0 := rfl
                    have h2 : q 0 * q 1 * q 2 = (q 1 * q 2) * q 0 := by ring
                    rw [h1, h2] at heq3
                    exact Nat.eq_of_mul_eq_mul_right (hqP 0).pos heq3
                  have hlt' : M < q 1 * q 2 := by
                    have : q 1 ≤ q 1 * q 2 := Nat.le_mul_of_pos_right _ (hqP 2).pos
                    exact lt_of_lt_of_le (hqM 1) this
                  omega
            · by_cases hi2 : i = n + 2
              · subst hi2
                have hj3 : n + 3 ≤ j := by omega
                intro h
                have hq1i : q 1 ∣ b (n + 2) := by
                  rw [b_n2]; exact dvd_mul_of_dvd_right dvd_rfl _
                have hq1j : q 1 ∣ b j := by rw [← h]; exact hq1i
                have hjpos := (q_dvd_iff 1 j hj1).mp hq1j
                rcases hjpos with hja | hjb | hjc
                · omega
                · -- j = n + 3
                  have hb3 : b (n + 3) = q 0 * q 1 * q 2 := by
                    rw [b_ge (n + 3) (by omega)]
                    have i0 : n + 3 - n - 3 = 0 := by omega
                    have i1 : n + 3 - n - 2 = 1 := by omega
                    have i2 : n + 3 - n - 1 = 2 := by omega
                    rw [i0, i1, i2]
                  have heq3 : A * q 0 * q 1 = q 0 * q 1 * q 2 := by
                    have : j = n + 3 := hjb
                    rw [← b_n2, ← hb3, ← this]; exact h
                  have hAeq : A = q 2 := by
                    have h1 : A * q 0 * q 1 = A * (q 0 * q 1) := by ring
                    have h2 : q 0 * q 1 * q 2 = q 2 * (q 0 * q 1) := by ring
                    rw [h1, h2] at heq3
                    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hqP 0).pos (hqP 1).pos) heq3
                  exact (hq_not_dvd_A 2) (by rw [← hAeq])
                · -- j = n + 4
                  have hb4 : b (n + 4) = q 1 * q 2 * q 3 := by
                    rw [b_ge (n + 4) (by omega)]
                    have i0 : n + 4 - n - 3 = 1 := by omega
                    have i1 : n + 4 - n - 2 = 2 := by omega
                    have i2 : n + 4 - n - 1 = 3 := by omega
                    rw [i0, i1, i2]
                  have heq4 : A * q 0 * q 1 = q 1 * q 2 * q 3 := by
                    have : j = n + 4 := hjc
                    rw [← b_n2, ← hb4, ← this]; exact h
                  have hq0r : q 0 ∣ q 1 * q 2 * q 3 := by
                    have : q 0 ∣ A * q 0 * q 1 :=
                      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl A) _
                    rwa [heq4] at this
                  rcases (hqP 0).dvd_mul.mp hq0r with h12 | h3
                  · rcases (hqP 0).dvd_mul.mp h12 with h1 | h2
                    · have heq01 : 0 = 1 := hq_inj 0 1 ((Nat.prime_dvd_prime_iff_eq (hqP 0) (hqP 1)).mp h1)
                      omega
                    · have heq02 : 0 = 2 := hq_inj 0 2 ((Nat.prime_dvd_prime_iff_eq (hqP 0) (hqP 2)).mp h2)
                      omega
                  · have heq03 : 0 = 3 := hq_inj 0 3 ((Nat.prime_dvd_prime_iff_eq (hqP 0) (hqP 3)).mp h3)
                    omega
              · have hi3 : n + 3 ≤ i := by omega
                have hj3 : n + 3 ≤ j := by omega
                intro h
                have hqi : q (i - n - 3) ∣ b i := by
                  rw [b_ge i hi3]
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
                have hqj : q (i - n - 3) ∣ b j := by rw [← h]; exact hqi
                have hjpos := (q_dvd_iff (i - n - 3) j hj1).mp hqj
                have idx0 : n + (i - n - 3) + 1 = i - 2 := by omega
                have idx1 : n + (i - n - 3) + 2 = i - 1 := by omega
                have idx2 : n + (i - n - 3) + 3 = i := by omega
                rw [idx0, idx1, idx2] at hjpos
                omega
    intro i hi j hj heq
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact (distinct i j hi1 hj1 hlt heq).elim
    · rfl
    · exact (distinct j i hj1 hi1 hlt heq.symm).elim
  -- Valid runs for b
  have hbruns : ∀ p : ℕ, p.Prime → ∀ k, 1 ≤ k → p ∣ b k →
      ∃ m, 1 ≤ m ∧ m ≤ k ∧ k ≤ m + 2 ∧ p ∣ b m ∧ p ∣ b (m + 1) ∧ p ∣ b (m + 2) ∧
        (m = 1 ∨ ¬ p ∣ b (m - 1)) ∧ ¬ p ∣ b (m + 3) := by
    intro p hp k hk hpk
    -- first, if p is some q j
    by_cases hIsq : ∃ j, p = q j
    · obtain ⟨j, rfl⟩ := hIsq
      refine ⟨n + j + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · have := (q_dvd_iff j k hk).mp hpk
        omega
      · have := (q_dvd_iff j k hk).mp hpk
        omega
      · exact (q_dvd_iff j (n + j + 1) (by omega)).mpr (Or.inl rfl)
      · exact (q_dvd_iff j (n + j + 2) (by omega)).mpr (Or.inr (Or.inl rfl))
      · exact (q_dvd_iff j (n + j + 3) (by omega)).mpr (Or.inr (Or.inr rfl))
      · right
        intro hdiv
        have : n + j + 1 - 1 = n + j := by omega
        rw [this] at hdiv
        have := (q_dvd_iff j (n + j) (by omega)).mp hdiv
        omega
      · intro hdiv
        have := (q_dvd_iff j (n + j + 1 + 3) (by omega)).mp hdiv
        omega
    · -- p is not a fresh prime
      have hp_ne_q : ∀ j, p ≠ q j := by
        intro j h; exact hIsq ⟨j, h⟩
      have hp_not_q0 : p ≠ q 0 := hp_ne_q 0
      have hp_not_q1 : p ≠ q 1 := hp_ne_q 1
      have not_dvd_n3 : ¬ p ∣ b (n + 3) := by
        intro hd
        rw [b_ge (n + 3) (by omega)] at hd
        have i0 : n + 3 - n - 3 = 0 := by omega
        have i1 : n + 3 - n - 2 = 1 := by omega
        have i2 : n + 3 - n - 1 = 2 := by omega
        rw [i0, i1, i2] at hd
        rcases hp.dvd_mul.mp hd with h12 | h3
        · rcases hp.dvd_mul.mp h12 with h1 | h2
          · exact hp_ne_q 0 ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp h1)
          · exact hp_ne_q 1 ((Nat.prime_dvd_prime_iff_eq hp (hqP 1)).mp h2)
        · exact hp_ne_q 2 ((Nat.prime_dvd_prime_iff_eq hp (hqP 2)).mp h3)
      -- p cannot divide a tail of only q-factors unless it equals one of them
      -- Classify the position k
      by_cases hlt : k < n
      · -- p divides a k; use Valid a, then repair boundary windows
        have hpak : p ∣ a k := by rwa [b_lt k hlt] at hpk
        obtain ⟨m, hm1, hmk, hkm, hm, hm1d, hm2d, hstart, hstop⟩ := ha.1.2.2 p hp k hk hpak
        by_cases hinw : m + 3 < n
        · -- entire neighbourhood lies in the prefix
          refine ⟨m, hm1, hmk, hkm, ?_, ?_, ?_, ?_, ?_⟩
          · rw [b_lt m (by omega)]; exact hm
          · rw [b_lt (m + 1) (by omega)]; exact hm1d
          · rw [b_lt (m + 2) (by omega)]; exact hm2d
          · rcases hstart with h1 | hnm
            · exact Or.inl h1
            · right
              rw [b_lt (m - 1) (by omega)]
              exact hnm
          · rw [b_lt (m + 3) (by omega)]; exact hstop
        · -- the a-window meets the splice; the run is open or just closing at n
          have hmge : n ≤ m + 3 := by omega
          -- m ≤ k ≤ n-1 so m ≤ n-1, hence m+3 ≤ n+2
          -- possible: m+3 = n, n+1, or n+2
          by_cases hL3 : m + 2 + 1 = n
          · -- m + 3 = n, completed length-3 run ending at n-1; hadm2 gives ¬ p ∣ v
            have hmn : m + 3 = n := by omega
            have hnpos : ¬ p ∣ v := by
              have hn4 : 4 ≤ n := by omega
              have : p ∣ a (n - 1) := by
                have : m + 2 = n - 1 := by omega
                rw [← this]; exact hm2d
              have : p ∣ a (n - 2) := by
                have : m + 1 = n - 2 := by omega
                rw [← this]; exact hm1d
              have : p ∣ a (n - 3) := by
                have : m = n - 3 := by omega
                rw [← this]; exact hm
              exact hadm2 p hp hn4 ‹p ∣ a (n - 1)› ‹p ∣ a (n - 2)› ‹p ∣ a (n - 3)›
            refine ⟨m, hm1, hmk, hkm, ?_, ?_, ?_, ?_, ?_⟩
            · rw [b_lt m (by omega)]; exact hm
            · rw [b_lt (m + 1) (by omega)]; exact hm1d
            · rw [b_lt (m + 2) (by omega)]; exact hm2d
            · rcases hstart with h1 | hnm
              · exact Or.inl h1
              · right
                rw [b_lt (m - 1) (by omega)]; exact hnm
            · -- m+3 = n, b n = v
              rw [hmn, b_n]; exact hnpos
          · -- open run at the boundary: m = n-2 or m = n-1
            have hm_cases : m = n - 2 ∨ m = n - 1 := by omega
            rcases hm_cases with hm_eq | hm_eq
            · -- L2: window m = n-2; need p ∣ v and ¬ p ∣ b (n+1)
              have hn3 : 3 ≤ n := by omega
              have hp_v : p ∣ v := by
                have h2n : 2 ≤ n := by omega
                have hpn1 : p ∣ a (n - 1) := by
                  have : m + 1 = n - 1 := by omega
                  rw [← this]; exact hm1d
                have hnot3 : ¬ (4 ≤ n ∧ p ∣ a (n - 2) ∧ p ∣ a (n - 3)) := by
                  intro ⟨hn4, _, hpn3⟩
                  -- Valid a would have started the run at n-3, so m would be n-3, not n-2
                  have hstart_not : ¬ p ∣ a (m - 1) := hstart.resolve_left (by omega)
                  have hmidx : m - 1 = n - 3 := by omega
                  rw [hmidx] at hstart_not
                  exact hstart_not hpn3
                exact hadm1 p hp h2n hpn1 hnot3
              have hp_n1 : ¬ p ∣ b (n + 1) := by
                intro hdiv
                rw [b_n1] at hdiv
                rcases hp.dvd_mul.mp hdiv with hAB | hq0
                · rcases hp.dvd_mul.mp hAB with hA | hB
                  · have hAf := (hA_dvd_iff p hp).mp hA
                    -- p ∈ primeFactors v and (n=1 ∨ ¬ p ∣ a(n-1)); but n≥3 and p ∣ a(n-1)
                    have hpn1 : p ∣ a (n - 1) := by
                      have : m + 1 = n - 1 := by omega
                      rw [← this]; exact hm1d
                    rcases hAf.2 with hn1 | hnot
                    · omega
                    · exact hnot hpn1
                  · have hBf := (hB_dvd_iff p hp).mp hB
                    -- B requires n=2 or ¬ p ∣ a(n-2); but p ∣ a(n-2)
                    have hpn2 : p ∣ a (n - 2) := by
                      have : m = n - 2 := hm_eq
                      rw [← this]; exact hm
                    rcases hBf.2.2.2 with hn2 | hnot
                    · omega
                    · exact hnot hpn2
                · have : p = q 0 := (Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0
                  exact hp_not_q0 this
              refine ⟨n - 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
              · have : n - 2 < n := by omega
                rw [b_lt (n - 2) this, ← hm_eq]; exact hm
              · have : n - 1 < n := by omega
                have he : n - 2 + 1 = n - 1 := by omega
                rw [he, b_lt (n - 1) this]
                have : m + 1 = n - 1 := by omega
                rw [← this]; exact hm1d
              · have he : n - 2 + 2 = n := by omega
                rw [he, b_n]; exact hp_v
              · -- start of run
                have : n - 2 = m := hm_eq.symm
                rw [this]
                rcases hstart with h1 | hnm
                · exact Or.inl h1
                · by_cases hm1eq : m = 1
                  · exact Or.inl hm1eq
                  · right
                    rw [b_lt (m - 1) (by omega)]
                    exact hnm
              · have he : n - 2 + 3 = n + 1 := by omega
                rw [he]; exact hp_n1
            · -- B case: m = n-1, need p ∣ v and p ∣ b(n+1) and ¬ p ∣ b(n+2)
              have hn2 : 2 ≤ n := by omega
              have hpn1 : p ∣ a (n - 1) := by rw [← hm_eq]; exact hm
              have hstart' : n = 2 ∨ ¬ p ∣ a (n - 2) := by
                rcases hstart with h1 | hnm
                · left; omega
                · right
                  have : m - 1 = n - 2 := by omega
                  rw [← this]; exact hnm
              have hp_v : p ∣ v := by
                have hnot3 : ¬ (4 ≤ n ∧ p ∣ a (n - 2) ∧ p ∣ a (n - 3)) := by
                  intro ⟨hn4, hpn2, _⟩
                  rcases hstart' with hn2eq | hnot
                  · omega
                  · exact hnot hpn2
                exact hadm1 p hp hn2 hpn1 hnot3
              have hp_B : p ∣ B := by
                have hpF : p ∈ v.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hp, hp_v, Nat.ne_of_gt hv⟩
                exact (hB_dvd_iff p hp).mpr ⟨hpF, hn2, hpn1, hstart'⟩
              have hp_n1 : p ∣ b (n + 1) := by
                rw [b_n1]
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_B A) _
              have hp_n2 : ¬ p ∣ b (n + 2) := by
                intro hdiv
                rw [b_n2] at hdiv
                rcases hp.dvd_mul.mp hdiv with hAq0 | hq1
                · rcases hp.dvd_mul.mp hAq0 with hA | hq0
                  · have hAf := (hA_dvd_iff p hp).mp hA
                    rcases hAf.2 with hn1eq | hnot
                    · omega
                    · exact hnot hpn1
                  · have : p = q 0 := (Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0
                    exact hp_not_q0 this
                · have : p = q 1 := (Nat.prime_dvd_prime_iff_eq hp (hqP 1)).mp hq1
                  exact hp_not_q1 this
              refine ⟨n - 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
              · rw [b_lt (n - 1) (by omega)]; exact hpn1
              · have he : n - 1 + 1 = n := by omega
                rw [he, b_n]; exact hp_v
              · have he : n - 1 + 2 = n + 1 := by omega
                rw [he]; exact hp_n1
              · rcases hstart' with hn2eq | hnot
                · left; omega
                · right
                  have he : n - 1 - 1 = n - 2 := by omega
                  rw [he, b_lt (n - 2) (by omega)]; exact hnot
              · have he : n - 1 + 3 = n + 2 := by omega
                rw [he]; exact hp_n2
      · -- n ≤ k, p ∤ any q j
        by_cases heqn : k = n
        · -- keep n (subst on k = n would replace n by k)
          rw [heqn] at hpk
          have hpv : p ∣ v := by rwa [b_n] at hpk
          by_cases hstartA : (n = 1 ∨ ¬ p ∣ a (n - 1))
          · -- A-run starting at n
            have hpA : p ∣ A :=
              (hA_dvd_iff p hp).mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpv, Nat.ne_of_gt hv⟩, hstartA⟩
            have hp_n1 : p ∣ b (n + 1) := by
              rw [b_n1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA _) _
            have hp_n2 : p ∣ b (n + 2) := by
              rw [b_n2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA _) _
            have hp_n3 : ¬ p ∣ b (n + 3) := not_dvd_n3
            refine ⟨n, hn, heqn.ge, by omega, by rwa [b_n], hp_n1, hp_n2, ?_, hp_n3⟩
            · rcases hstartA with hn1 | hnot
              · exact Or.inl hn1
              · right
                rw [b_lt (n - 1) (by omega)]; exact hnot
          · -- p ∣ a (n-1) and n ≥ 2
            have hn2 : 2 ≤ n := by omega
            have hpn1 : p ∣ a (n - 1) := by
              have : ¬ (n = 1 ∨ ¬ p ∣ a (n - 1)) := hstartA
              tauto
            by_cases hlen1 : (n = 2 ∨ ¬ p ∣ a (n - 2))
            · -- B-run, m = n-1
              have hpB : p ∣ B :=
                (hB_dvd_iff p hp).mpr
                  ⟨Nat.mem_primeFactors.mpr ⟨hp, hpv, Nat.ne_of_gt hv⟩, hn2, hpn1, hlen1⟩
              have hp_n1 : p ∣ b (n + 1) := by
                rw [b_n1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB A) _
              have hp_n2 : ¬ p ∣ b (n + 2) := by
                intro hdiv
                rw [b_n2] at hdiv
                rcases hp.dvd_mul.mp hdiv with hAq0 | hq1
                · rcases hp.dvd_mul.mp hAq0 with hA | hq0
                  · have hAf := (hA_dvd_iff p hp).mp hA
                    rcases hAf.2 with hn1eq | hnot
                    · omega
                    · exact hnot hpn1
                  · exact hp_not_q0 ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0)
                · exact hp_not_q1 ((Nat.prime_dvd_prime_iff_eq hp (hqP 1)).mp hq1)
              refine ⟨n - 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
              · rw [b_lt (n - 1) (by omega)]; exact hpn1
              · have he : n - 1 + 1 = n := by omega
                rw [he, b_n]; exact hpv
              · have he : n - 1 + 2 = n + 1 := by omega
                rw [he]; exact hp_n1
              · rcases hlen1 with hn2eq | hnot
                · left; omega
                · right
                  have he : n - 1 - 1 = n - 2 := by omega
                  rw [he, b_lt (n - 2) (by omega)]; exact hnot
              · have he : n - 1 + 3 = n + 2 := by omega
                rw [he]; exact hp_n2
            · -- L2: n ≥ 3 and p ∣ a(n-2)
              have hn3 : 3 ≤ n := by omega
              have hpn2 : p ∣ a (n - 2) := by
                have : ¬ (n = 2 ∨ ¬ p ∣ a (n - 2)) := hlen1
                tauto
              have hstartL2 : n = 3 ∨ ¬ p ∣ a (n - 3) := by
                by_cases hn3eq : n = 3
                · exact Or.inl hn3eq
                · right
                  intro hpn3
                  have hn4 : 4 ≤ n := by omega
                  exact hadm2 p hp hn4 hpn1 hpn2 hpn3 hpv
              have hp_n1 : ¬ p ∣ b (n + 1) := by
                intro hdiv
                rw [b_n1] at hdiv
                rcases hp.dvd_mul.mp hdiv with hAB | hq0
                · rcases hp.dvd_mul.mp hAB with hA | hB
                  · have hAf := (hA_dvd_iff p hp).mp hA
                    rcases hAf.2 with hn1eq | hnot
                    · omega
                    · exact hnot hpn1
                  · have hBf := (hB_dvd_iff p hp).mp hB
                    rcases hBf.2.2.2 with hn2eq | hnot
                    · omega
                    · exact hnot hpn2
                · exact hp_not_q0 ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0)
              refine ⟨n - 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
              · rw [b_lt (n - 2) (by omega)]; exact hpn2
              · have he : n - 2 + 1 = n - 1 := by omega
                rw [he, b_lt (n - 1) (by omega)]; exact hpn1
              · have he : n - 2 + 2 = n := by omega
                rw [he, b_n]; exact hpv
              · rcases hstartL2 with hn3eq | hnot
                · left; omega
                · right
                  have he : n - 2 - 1 = n - 3 := by omega
                  rw [he, b_lt (n - 3) (by omega)]; exact hnot
              · have he : n - 2 + 3 = n + 1 := by omega
                rw [he]; exact hp_n1
        · by_cases heq1 : k = n + 1
          · subst heq1
            -- p ∣ A*B*q0, not a q, so p ∣ A or p ∣ B
            have hdiv : p ∣ A * B * q 0 := by rwa [b_n1] at hpk
            have hAB : p ∣ A ∨ p ∣ B := by
              rcases hp.dvd_mul.mp hdiv with hAB | hq0
              · exact hp.dvd_mul.mp hAB
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0) hp_not_q0
            rcases hAB with hA | hB
            · -- A-run, m = n, and k = n+1 is in the window
              have hAf := (hA_dvd_iff p hp).mp hA
              have hpv : p ∣ v := (Nat.mem_primeFactors.mp hAf.1).2.1
              have hp_n : p ∣ b n := by rw [b_n]; exact hpv
              have hp_n2 : p ∣ b (n + 2) := by
                rw [b_n2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA _) _
              have hp_n3 : ¬ p ∣ b (n + 3) := not_dvd_n3
              refine ⟨n, hn, by omega, by omega, hp_n, by rwa [b_n1], hp_n2, ?_, hp_n3⟩
              · rcases hAf.2 with hn1 | hnot
                · exact Or.inl hn1
                · right
                  rw [b_lt (n - 1) (by omega)]; exact hnot
            · -- B-run, m = n-1
              have hBf := (hB_dvd_iff p hp).mp hB
              have hpv : p ∣ v := (Nat.mem_primeFactors.mp hBf.1).2.1
              have hn2 : 2 ≤ n := hBf.2.1
              have hpn1 : p ∣ a (n - 1) := hBf.2.2.1
              have hlen1 : n = 2 ∨ ¬ p ∣ a (n - 2) := hBf.2.2.2
              have hp_n2 : ¬ p ∣ b (n + 2) := by
                intro hd
                rw [b_n2] at hd
                rcases hp.dvd_mul.mp hd with hAq0 | hq1
                · rcases hp.dvd_mul.mp hAq0 with hA | hq0
                  · have hAf := (hA_dvd_iff p hp).mp hA
                    rcases hAf.2 with hn1eq | hnot
                    · omega
                    · exact hnot hpn1
                  · exact hp_not_q0 ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0)
                · exact hp_not_q1 ((Nat.prime_dvd_prime_iff_eq hp (hqP 1)).mp hq1)
              refine ⟨n - 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
              · rw [b_lt (n - 1) (by omega)]; exact hpn1
              · have he : n - 1 + 1 = n := by omega
                rw [he, b_n]; exact hpv
              · have he : n - 1 + 2 = n + 1 := by omega
                rw [he]; exact hpk
              · rcases hlen1 with hn2eq | hnot
                · left; omega
                · right
                  have he : n - 1 - 1 = n - 2 := by omega
                  rw [he, b_lt (n - 2) (by omega)]; exact hnot
              · have he : n - 1 + 3 = n + 2 := by omega
                rw [he]; exact hp_n2
          · by_cases heq2 : k = n + 2
            · subst heq2
              -- p ∣ A*q0*q1, not a q, so p ∣ A
              have hdiv : p ∣ A * q 0 * q 1 := by rwa [b_n2] at hpk
              have hA : p ∣ A := by
                rcases hp.dvd_mul.mp hdiv with hAq0 | hq1
                · rcases hp.dvd_mul.mp hAq0 with hA | hq0
                  · exact hA
                  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP 0)).mp hq0) hp_not_q0
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP 1)).mp hq1) hp_not_q1
              have hAf := (hA_dvd_iff p hp).mp hA
              have hpv : p ∣ v := (Nat.mem_primeFactors.mp hAf.1).2.1
              have hp_n : p ∣ b n := by rw [b_n]; exact hpv
              have hp_n1 : p ∣ b (n + 1) := by
                rw [b_n1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA _) _
              have hp_n3 : ¬ p ∣ b (n + 3) := not_dvd_n3
              refine ⟨n, hn, by omega, by omega, hp_n, hp_n1, by rwa [b_n2], ?_, hp_n3⟩
              · rcases hAf.2 with hn1 | hnot
                · exact Or.inl hn1
                · right
                  rw [b_lt (n - 1) (by omega)]; exact hnot
            · -- k ≥ n+3, b k is a product of three q's, so p equals one of them: contradiction
              have hk3 : n + 3 ≤ k := by omega
              have hdiv : p ∣ q (k - n - 3) * q (k - n - 2) * q (k - n - 1) := by
                rwa [b_ge k hk3] at hpk
              rcases hp.dvd_mul.mp hdiv with h12 | h3
              · rcases hp.dvd_mul.mp h12 with h1 | h2
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP _)).mp h1) (hp_ne_q _)
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP _)).mp h2) (hp_ne_q _)
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (hqP _)).mp h3) (hp_ne_q _)
  have hbvalid : Valid b := ⟨hbpos, hbinj, hbruns⟩
  -- lexicographic minimality
  have hagree : ∀ i, 1 ≤ i → i < n → a i = b i := by
    intro i hi hin
    exact (b_lt i hin).symm
  rcases ha.2 b hbvalid with halleq | ⟨k, hk1, hpre, hltv⟩
  · have : a n = b n := halleq n hn
    rw [this, b_n]
  · have hnk : n ≤ k := by
      by_contra h
      have : a k = b k := hagree k hk1 (by omega)
      omega
    rcases eq_or_lt_of_le hnk with rfl | hnklt
    · have : a n < v := by
        have : b n = v := b_n
        omega
      exact Nat.le_of_lt this
    · have : a n = b n := hpre n hn hnklt
      rw [this, b_n]
