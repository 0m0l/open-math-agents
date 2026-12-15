import OMAReductions.R_oeis_a037225_R1_H4_R1

/-! The totient product for an odd squarefree integer with at most three prime factors. -/

private theorem noHalfTotientForSmallList (l : List ℕ)
    (hLen : l.length ≤ 3) (hSorted : l.Pairwise (· < ·))
    (hPrimes : ∀ p ∈ l, p.Prime ∧ Odd p) :
    2 * (l.map (fun p => p - 1)).prod + 1 ≠ l.prod := by
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, l⟩⟩⟩⟩
  · decide
  · obtain ⟨hp, k, hk⟩ := hPrimes p (by simp)
    have := hp.two_le
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    omega
  · obtain ⟨hp, j, hj⟩ := hPrimes p (by simp)
    obtain ⟨hq, k, hk⟩ := hPrimes q (by simp)
    have hpq := (List.pairwise_cons.mp hSorted).1 q (by simp)
    have hp2 := hp.two_le
    have hpBound : 2 * p ≤ 3 * (p - 1) := by omega
    have hqBound : 4 * q ≤ 5 * (q - 1) := by omega
    have hBound : 8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := calc
      _ = (2 * p) * (4 * q) := by ring
      _ ≤ (3 * (p - 1)) * (5 * (q - 1)) := Nat.mul_le_mul hpBound hqBound
      _ = _ := by ring
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    intro heq
    rw [← heq] at hBound
    omega
  · obtain ⟨hp, j, hj⟩ := hPrimes p (by simp)
    obtain ⟨hq, k, hk⟩ := hPrimes q (by simp)
    have hr := (hPrimes r (by simp)).1
    have hpq := (List.pairwise_cons.mp hSorted).1 q (by simp)
    have hqr := (List.pairwise_cons.mp (List.pairwise_cons.mp hSorted).2).1 r (by simp)
    have hp2 := hp.two_le
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    intro heq
    by_cases hqsmall : q < 7
    · have hq5 : q = 5 := by omega
      have hp3 : p = 3 := by omega
      rw [hp3, hq5] at heq
      norm_num at heq
      have hr15 : r = 15 := by omega
      subst r
      exact (by decide : ¬ Nat.Prime 15) hr
    · have hr11 : 11 ≤ r := by
        by_contra! h
        have hr8 : 8 ≤ r := by omega
        interval_cases r <;> norm_num at hr
      have hpBound : 2 * p ≤ 3 * (p - 1) := by omega
      have hqBound : 6 * q ≤ 7 * (q - 1) := by omega
      have hrBound : 10 * r ≤ 11 * (r - 1) := by omega
      have hBound : 120 * (p * (q * r)) ≤ 231 * ((p - 1) * ((q - 1) * (r - 1))) := calc
        _ = (2 * p) * ((6 * q) * (10 * r)) := by ring
        _ ≤ (3 * (p - 1)) * ((7 * (q - 1)) * (11 * (r - 1))) :=
          Nat.mul_le_mul hpBound (Nat.mul_le_mul hqBound hrBound)
        _ = _ := by ring
      rw [← heq] at hBound
      omega
  · simp only [List.length_cons] at hLen
    omega

theorem OMA.solution : OMA.R_oeis_a037225_R1_H4_R1.H1 := by
  intro n hNo _ hCard hEq
  let m := 2 * n + 1
  have hmPos : 0 < m := by dsimp [m]; omega
  have hSq : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    exact hNo ⟨p, hp, by simpa [pow_two, m] using hd⟩
  let l := m.primeFactors.sort
  have hLen : l.length ≤ 3 := by simpa [l, m] using hCard
  have hNodup : l.Nodup := Finset.sort_nodup _ _
  have hSorted : l.Pairwise (· < ·) := m.primeFactors.sortedLT_sort.pairwise
  have hF : l.toFinset = m.primeFactors := Finset.sort_toFinset _ _
  have hPrimes : ∀ p ∈ l, p.Prime ∧ Odd p := by
    intro p hp
    have hpF : p ∈ m.primeFactors := by simpa [l] using hp
    obtain ⟨hpPrime, hd, _⟩ := Nat.mem_primeFactors.mp hpF
    rcases hpPrime.eq_two_or_odd' with rfl | hOdd
    · obtain ⟨k, hk⟩ := hd
      dsimp [m] at hk
      omega
    · exact ⟨hpPrime, hOdd⟩
  have hmProd : l.prod = m := calc
    _ = ∏ p ∈ m.primeFactors, p := by
      simpa [hF] using (List.prod_toFinset id hNodup).symm
    _ = m := Nat.prod_primeFactors_of_squarefree hSq
  have hPhi : (l.map (fun p => p - 1)).prod = m.totient := calc
    _ = ∏ p ∈ m.primeFactors, (p - 1) := by
      simpa [hF] using (List.prod_toFinset (fun p : ℕ => p - 1) hNodup).symm
    _ = m.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hSq,
        Nat.div_self hmPos, one_mul]
  have hEq' : m.totient = n := hEq
  exact noHalfTotientForSmallList l hLen hSorted hPrimes (by rw [hPhi, hmProd, hEq'])
