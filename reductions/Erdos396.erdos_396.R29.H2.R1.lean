import OMAReductions.R_Erdos396_erdos_396_R29

namespace OMA.R_Erdos396_erdos_396_R29_H2_R1

/-- A block ending at -1 modulo a high prime power has enough low carries. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ≤ 2 * k → p ^ (k + 1) ∣ n + 1 →
    (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p

/-- Find a block in the prescribed progression. For larger primes hitting the
block, exclude square divisors and require one upper-half residue higher up. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → n % p ≤ k →
      k < n % (p ^ 2) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % (p ^ j))

lemma carry (k n q : ℕ) (h : k ≤ n) (hq : 0 < q)
    (hc : q ≤ k % q + (n - k) % q) : n % q < k % q := by
  have ha := Nat.mod_lt k hq
  have hb := Nat.mod_lt (n - k) hq
  have he : n % q = (k % q + (n - k) % q) % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le h]
  rw [he, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
  omega

lemma large (k n p : ℕ) (hn : k < n) (hp : p.Prime) (hl : 2 * k < p)
    (hr : n % p ≤ k → k < n % (p ^ 2) ∧
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % (p ^ j)))
    (hd : 0 < (n.descFactorial (k + 1)).factorization p) :
    p ≤ Nat.sqrt (2 * n) ∧
    (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p := by
  have ht := hp.two_le
  have he : (n.descFactorial (k + 1)).factorization p =
      (Finset.filter (fun i : ℕ => p ^ i ≤ (k+1) % p ^ i + (n-(k+1)) % p ^ i)
        (Finset.Ico 1 (Nat.log p n + 1))).card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne', Finsupp.add_apply,
      Nat.factorization_factorial_eq_zero_of_lt (show k+1 < p by omega),
      zero_add, Nat.factorization_choose hp hn (Nat.lt_succ_self _)]
  rw [he] at hd ⊢
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hd
  have bound (a : ℕ) (ha : p ^ a ≤ (k+1) % p ^ a + (n-(k+1)) % p ^ a) :
      n % p ^ a ≤ k := by
    have := carry (k+1) n (p ^ a) hn (pow_pos hp.pos _) ha
    have := Nat.mod_le (k+1) (p ^ a)
    omega
  obtain ⟨hi1, hic⟩ := Finset.mem_filter.mp hi
  have hm : n % p ≤ k := by
    have hu := Nat.mod_le (n % p ^ i) p
    rw [Nat.mod_mod_of_dvd n (dvd_pow_self p (Nat.ne_of_gt (Finset.mem_Ico.mp hi1).1))] at hu
    exact hu.trans (bound i hic)
  obtain ⟨hs, j, hj, hjc⟩ := hr hm
  exact ⟨Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hj).trans
    (hjc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))), by
    apply le_trans (b := 1)
    · apply le_trans _ (Finset.card_singleton (1 : ℕ)).le
      apply Finset.card_le_card
      intro a ha
      obtain ⟨ha1, hac⟩ := Finset.mem_filter.mp ha
      have hlow := (Finset.mem_Ico.mp ha1).1
      apply Finset.mem_singleton.mpr
      by_contra hne
      have hu := Nat.mod_le (n % p ^ a) (p ^ 2)
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p (show 2 ≤ a by omega))] at hu
      exact (not_le_of_gt hs) (hu.trans (bound a hac))
    · rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
        (show Nat.log p (n+n) < Nat.log p (n+n) + j + 1 by omega)]
      apply Finset.card_pos.mpr
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by rwa [← two_mul]⟩⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R29.H2 := by
  intro small existsBlock k
  obtain ⟨n, hn, hs, hl⟩ := existsBlock k
  refine ⟨n, hn, ?_, ?_⟩
  · intro p h
    obtain ⟨hp, hd, hz⟩ := Nat.mem_primeFactors.mp h
    rcases le_or_gt p (2*k) with hle | hgt
    · exact le_max_of_le_left hle
    exact le_max_of_le_right (large k n p hn hp hgt (hl p hp hgt)
      (hp.factorization_pos_of_dvd hz hd)).1
  · intro p hp _
    rcases le_or_gt p (2*k) with hle | hgt
    · exact small k n p hn hp hle (hs p hp hle)
    rcases Nat.eq_zero_or_pos ((n.descFactorial (k+1)).factorization p) with hz | hpos
    · exact hz.le.trans (Nat.zero_le _)
    exact (large k n p hn hp hgt (hl p hp hgt) hpos).2

end OMA.R_Erdos396_erdos_396_R29_H2_R1
