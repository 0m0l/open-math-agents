import OMAReductions.R_oeis_a339185_R1

-- Credit: @sashaMSU

open Finset

private def countPrimesFrom (p d : ℕ) : ℕ :=
  Nat.count (fun t => (p + t).Prime) d

private def sumPrimesFrom (p d : ℕ) : ℕ :=
  ∑ t ∈ range d, if (p + t).Prime then p + t else 0

/-- The sum over an interval of candidates is a block of consecutive primes.
The (possibly large) prime-counting function at its left endpoint stays symbolic. -/
private theorem block_sum (p d : ℕ) :
    (∑ i ∈ range (countPrimesFrom p d), Nat.nth Nat.Prime (Nat.count Nat.Prime p + i)) =
      sumPrimesFrom p d := by
  induction d with
  | zero => simp [countPrimesFrom, sumPrimesFrom]
  | succ d ih =>
    have ex : countPrimesFrom p (d + 1) = countPrimesFrom p d + if (p + d).Prime then 1 else 0 :=
      Nat.count_succ (p := fun t => (p + t).Prime) d
    unfold sumPrimesFrom at ih ⊢
    rw [ex, Finset.sum_range_succ (f := fun t => if (p + t).Prime then p + t else 0)]
    by_cases hp : (p + d).Prime
    · simp only [hp, if_true, sum_range_succ, ih]
      rw [countPrimesFrom, ←Nat.count_add, Nat.nth_count hp]
    · simp [hp, ih]

/-- Trial division through the square root, for kernel evaluation on short intervals. -/
private def testPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt - 1)).all (fun j => decide (n % (j + 2) ≠ 0))

private theorem testPrime_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  simp only [testPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · intro ⟨hn, h⟩
    refine ⟨hn, fun m hm hs hdiv => ?_⟩
    have := h (m - 2) (by omega)
    rw [show m - 2 + 2 = m by omega, Nat.mod_eq_zero_of_dvd hdiv] at this
    exact this rfl
  · intro ⟨hn, h⟩
    exact ⟨hn, fun j hj he => h (j + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)⟩

private def window (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | d + 1 => let (k, total) := window p d
           if testPrime (p + d) then (k + 1, total + (p + d)) else (k, total)

private theorem window_spec (p d : ℕ) :
    window p d = (countPrimesFrom p d, sumPrimesFrom p d) := by
  induction d with
  | zero => simp [window, countPrimesFrom, sumPrimesFrom]
  | succ d ih =>
    simp only [window, ih, sumPrimesFrom, Finset.sum_range_succ, countPrimesFrom, Nat.count_succ]
    by_cases h : (p + d).Prime
    · simp [h, (testPrime_spec _).2 h]
    · have h' : testPrime (p + d) = false := by
        cases hh : testPrime (p + d) with
        | false => rfl
        | true => exact (h ((testPrime_spec _).1 hh)).elim
      simp [h, h']

private lemma checkedBlock (n p d total : ℕ) (hw : window p d = (n, total))
    (hf : total.primeFactorsList.length = n) :
    ∃ i : ℕ, (OMA.S_oeis_a339185.consecSum i n).primeFactorsList.length = n := by
  rw [window_spec, Prod.mk.injEq] at hw
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  have hs := block_sum p d
  rw [hw.1, hw.2] at hs
  simpa only [OMA.S_oeis_a339185.consecSum, hs] using hf

private theorem factors_of_product (factors : List ℕ) {s n : ℕ}
    (hs : factors.prod = s) (hp : factors.all Nat.Prime = true) (hn : factors.length = n) :
    s.primeFactorsList.length = n := by
  exact (Nat.primeFactorsList_unique hs (by simpa using hp)).length_eq.symm.trans hn

-- The starting primes are tabulated in OEIS A339185. @goldjoshua81-dev proposed
-- this finite range, and @AaronChapman recorded the witness indices on the project desk.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a339185_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact checkedBlock 3 137 13 425 (by decide +kernel)
      (factors_of_product [5, 5, 17] rfl (by decide) rfl)
  · exact checkedBlock 4 5 9 36 (by decide +kernel)
      (factors_of_product [2, 2, 3, 3] rfl (by decide) rfl)
  · exact checkedBlock 5 41 19 243 (by decide +kernel)
      (factors_of_product [3, 3, 3, 3, 3] rfl (by decide) rfl)
  · exact checkedBlock 6 109 31 756 (by decide +kernel)
      (factors_of_product [2, 2, 3, 3, 3, 7] rfl (by decide) rfl)
  · exact checkedBlock 7 4253 37 29889 (by decide +kernel)
      (factors_of_product [3, 3, 3, 3, 3, 3, 41] rfl (by decide) rfl)
  · exact checkedBlock 8 569 39 4704 (by decide +kernel)
      (factors_of_product [2, 2, 2, 2, 2, 3, 7, 7] rfl (by decide) rfl)
  · exact checkedBlock 9 23057 75 207765 (by decide +kernel)
      (factors_of_product [3, 3, 3, 3, 3, 3, 3, 5, 19] rfl (by decide) rfl)
  · exact checkedBlock 10 821 57 8448 (by decide +kernel)
      (factors_of_product [2, 2, 2, 2, 2, 2, 2, 2, 3, 11] rfl (by decide) rfl)
  · exact checkedBlock 11 405863 127 4465125 (by decide +kernel)
      (factors_of_product [3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7] rfl (by decide) rfl)
  · exact checkedBlock 12 9013 121 108864 (by decide +kernel)
      (factors_of_product [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7] rfl (by decide) rfl)
  · exact checkedBlock 13 1049173 215 13640319 (by decide +kernel)
      (factors_of_product [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11] rfl (by decide) rfl)
  · exact checkedBlock 14 73009 133 1022976 (by decide +kernel)
      (factors_of_product [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37] rfl (by decide) rfl)
