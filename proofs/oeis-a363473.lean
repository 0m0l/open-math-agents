import OMAStatements.S_oeis_a363473

open OMA.S_oeis_a363473

private noncomputable abbrev nthPrime := Nat.nth Nat.Prime
private abbrev countBelow := Nat.primeCounting'

private theorem factors {m : ℕ} (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_sup _ ((Nat.nonempty_primeFactors (n := m)).mpr (by omega)) id
  change (m.primeFactors.sup id).Prime ∧ m.primeFactors.sup id ∣ m
  rw [e]
  exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private theorem gen (b : ℕ → ℕ) (hb : Set.BijOn b (Set.Ici 1) (Set.Ici 1)) (hb1 : b 1 = 1) :
    Set.BijOn (fun x : ℕ × ℕ => Tb b x.1 x.2) {x : ℕ × ℕ | 1 ≤ x.2 ∧ x.2 ≤ x.1} (Set.Ici 1) := by
  have mono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ b k := hb.mapsTo hk
  let primeIndex (n k : ℕ) := n - max 2 k + countBelow (gpf (b k))
  -- Apart from the entry at (1,1), every column lists consecutive prime multiples.
  have row {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
      Tb b n k = b k * nthPrime (primeIndex n k) := by
    by_cases e : k = 1
    · subst k
      simp [Tb, A008578, prime, primeIndex, hb1, show n ≠ 1 by omega, gpf, countBelow, Nat.primeCounting', nthPrime,
        show n - 1 - 1 = n - 2 by omega]
    have h : 2 ≤ b k := by
      have := pos hk
      have : b k ≠ b 1 := fun h => e (hb.injOn hk (show 1 ≤ 1 by decide) h)
      omega
    have hp := (factors h).1
    simp [Tb, e, A061395, prime, nthPrime, primeIndex, max_eq_right (show 2 ≤ k by omega),
      Nat.primeCounting_eq_primeCounting'_succ, countBelow, Nat.primeCounting', Nat.count_succ, hp]
  -- The greatest prime factor recovers the multiplier, and division recovers the column value.
  have key {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : gpf (Tb b n k) = nthPrime (primeIndex n k) := by
    have hp := Nat.prime_nth_prime (primeIndex n k)
    have h : gpf (b k) ≤ nthPrime (primeIndex n k) :=
      (Nat.le_nth_count Nat.infinite_setOfPred_prime _).trans (mono.monotone (Nat.le_add_left _ _))
    rw [row hn hk, gpf, Nat.primeFactors_mul (by have := pos hk; omega) hp.ne_zero,
      hp.primeFactors, Finset.sup_union, Finset.sup_singleton]
    exact max_eq_right h
  have large {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : 2 ≤ Tb b n k := by
    rw [row hn hk]
    exact (Nat.prime_nth_prime _).two_le.trans (Nat.le_mul_of_pos_left _ (pos hk))
  have first {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2) : Tb b n k = 1 := by
    obtain rfl : n = 1 := by omega
    obtain rfl : k = 1 := by omega
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n,k⟩ ⟨hk,hkn⟩
    change 1 ≤ Tb b n k
    by_cases hn : 2 ≤ n
    · exact (large hn hk).trans' (by decide)
    · rw [first hk hkn (by omega)]
  · rintro ⟨n,k⟩ ⟨hk,hkn⟩ ⟨v,l⟩ ⟨hl,hlv⟩ eqn
    change Tb b n k = Tb b v l at eqn
    change 1 ≤ k at hk
    change k ≤ n at hkn
    change 1 ≤ l at hl
    change l ≤ v at hlv
    by_cases hn : 2 ≤ n <;> by_cases hv : 2 ≤ v
    · have eqp := (key hn hk).symm.trans ((congrArg gpf eqn).trans (key hv hl))
      rw [row hn hk, row hv hl, eqp] at eqn
      have eqk : k = l := hb.injOn hk hl (Nat.eq_of_mul_eq_mul_right (Nat.prime_nth_prime _).pos eqn)
      subst l
      have := mono.injective eqp
      dsimp [primeIndex] at this
      congr 1; omega
    · have := large hn hk
      rw [first hl hlv (by omega)] at eqn
      omega
    · have := large hv hl
      rw [first hk hkn (by omega)] at eqn
      omega
    · congr 1 <;> omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : 2 ≤ m
    · obtain ⟨hp, hd⟩ := factors h
      let c := m / gpf m
      have prod : c * gpf m = m := Nat.div_mul_cancel hd
      have hc : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
      obtain ⟨k, hk, bk⟩ := hb.surjOn hc
      have le : gpf c ≤ gpf m := Finset.sup_mono (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega))
      let n := max 2 k + (countBelow (gpf m) - countBelow (gpf c))
      have hn : max 2 k ≤ n := Nat.le_add_right _ _
      refine ⟨(n,k), ⟨hk, (le_max_right ..).trans hn⟩, ?_⟩
      change Tb b n k = m
      rw [row ((le_max_left ..).trans hn) hk]
      have hj : primeIndex n k = countBelow (gpf m) := by
        have hcount : countBelow (gpf c) ≤ countBelow (gpf m) := Nat.monotone_primeCounting' le
        dsimp [primeIndex,n]
        rw [bk]
        omega
      rw [hj, bk, show nthPrime (countBelow (gpf m)) = gpf m from Nat.nth_count hp, prod]
    · obtain rfl : m = 1 := by omega
      exact ⟨(1,1), ⟨le_rfl, le_rfl⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a363473.main :=
  ⟨gen id (Set.bijOn_id _) rfl, gen⟩
