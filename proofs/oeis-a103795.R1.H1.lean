import OMAReductions.R_oeis_a103795_R1

/-! The first ten cases have explicit bases. The larger prime values are
verified by Lucas certificates, with all modular powers evaluated in Lean
by repeated squaring. -/

namespace A103795Certificate

open OMA.S_oeis_a103795

-- Binary powering adapted from the `leafPow` certificate in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a072849.lean
private def binaryPower {m : ℕ} (a : ZMod m) : ℕ → ℕ → ZMod m
  | 0, _ => 1
  | fuel + 1, e =>
    let b := binaryPower a fuel (e / 2)
    if e % 2 = 0 then b * b else b * b * a

private theorem binaryPower_eq {m : ℕ} (a : ZMod m) (fuel e : ℕ) (h : e < 2 ^ fuel) :
    binaryPower a fuel e = a ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, binaryPower]
  | succ fuel ih =>
    rw [binaryPower, ih _ (by rw [pow_succ] at h; omega), ← pow_add]
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ d ∈ fs, Nat.Prime d) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons d fs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp d (List.mem_cons_self ..))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun e he => hp e (List.mem_cons_of_mem _ he)) hd))

private theorem certify (m fuel : ℕ) (a : ZMod m) (fs : List ℕ)
    (hf : fs.prod = m - 1) (hsize : m - 1 < 2 ^ fuel)
    (hprime : ∀ q ∈ fs, Nat.Prime q) (hfull : binaryPower a fuel (m - 1) = 1)
    (hproper : ∀ q ∈ fs, binaryPower a fuel ((m - 1) / q) ≠ 1) : Nat.Prime m := by
  apply lucas_primality m a ((binaryPower_eq a fuel (m - 1) hsize) ▸ hfull)
  intro q hq hqd
  have hm := prime_mem_of_dvd_prod hq fs hprime (hf.symm ▸ hqd)
  rw [← binaryPower_eq a fuel ((m - 1) / q) ((Nat.div_le_self ..).trans_lt hsize)]
  exact hproper q hm

-- The two largest certificates use the same generator and factorization as
-- @adammcarter's unitary-perfect-number reduction at
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
private theorem prime_2796203 : Nat.Prime 2796203 := by
  apply certify 2796203 22 (5 : ZMod 2796203) [2, 23, 89, 683]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13564461457 : Nat.Prime 13564461457 := by
  apply certify 13564461457 34 (10 : ZMod 13564461457) [2, 2, 2, 2, 3, 3, 7, 7, 13, 19, 43, 181]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_402488219476647465854701 : Nat.Prime 402488219476647465854701 := by
  apply certify 402488219476647465854701 79 (6 : ZMod 402488219476647465854701) [2, 2, 3, 5, 5, 7, 29, 113, 911, 4733, 13564461457]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_13564461457 | norm_num1 | decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply certify 715827883 30 (5 : ZMod 715827883) [2, 3, 7, 11, 31, 151, 331]
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem witness {n p b : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1)
    (hb : 2 ≤ b) (hd : (b + 1) ∣ (b ^ p + 1))
    (hq : Nat.Prime ((b ^ p + 1) / (b + 1))) :
    ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime n + 1) ∧
      Nat.Prime ((b ^ nthPrime n + 1) / (b + 1)) := by
  unfold nthPrime
  rw [← hc, Nat.nth_count hp]
  exact ⟨b, hb, hd, hq⟩

end A103795Certificate

open A103795Certificate in
theorem OMA.solution : OMA.R_oeis_a103795_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact witness (p := 3) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 5) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 7) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 11) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 13) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 19) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by norm_num)
  · exact witness (p := 23) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) prime_2796203
  · exact witness (p := 29) (b := 7) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) prime_402488219476647465854701
  · exact witness (p := 31) (b := 2) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) prime_715827883
