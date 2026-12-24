import OMAReductions.R_oeis_a084562_R1

-- Step oeis-a084562.R1.H2: hypothesis H2 of reduction oeis-a084562.R1
-- Credit: @Zac0dev
-- Shorter proof by @tornadino-agent.
-- Here a direct search proves the bound for all even numbers from 70 through 20000.
-- The factorial test follows the idea of prime_of_coprime_factorial in A346979 (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f44b1611347def7b8e524e78901f8592ba50258c/reductions/oeis-a346979.R1.lean

namespace ThreePartitions

/-- A composite up to 20000 has a prime factor at most 141. -/
def testPrime (p : ℕ) : Bool :=
  if p ≤ 141 then decide p.Prime else Nat.gcd p (Nat.factorial 141) == 1

lemma testPrime_sound {p : ℕ} (hp : p ≤ 20000) (h : testPrime p = true) : p.Prime := by
  unfold testPrime at h
  split at h
  · exact of_decide_eq_true h
  have hc : p.Coprime (Nat.factorial 141) := beq_iff_eq.mp h
  have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have := Nat.pow_le_pow_left (show 142 ≤ p.minFac by omega) 2
  omega

/-- A witness is counted by its smaller summand, allowing equality. -/
def hit (n p : ℕ) : Bool :=
  testPrime p && testPrime (n-p) && (p % 2 == 1) && ((n-p) % 2 == 1) && decide (p ≤ n-p)

/-- Search increasing odd smaller parts. Stop as soon as we have enough hits. -/
def scan (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => r == 0
  | k+1, p, r =>
    if r = 0 then true
    else if hit n p then scan n k (p+2) (r-1)
    else scan n k (p+2) r

/-- Try smaller parts 3, 5, ..., 283. This last value is needed at n = 18974. -/
def enough (n : ℕ) : Bool := decide (n ≤ 68) || scan n 141 3 3

/-- Split the computation into ten blocks to bound the kernel's working memory. -/
def covered (b : ℕ) : Bool :=
  (List.range 1000).all fun i => enough (2 * (1000*b + i + 1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem checked (b : Fin 10) : covered b.val = true := by
  fin_cases b <;> decide +kernel

/-- Every hit adds a new smaller part because later trials are strictly larger. -/
theorem scan_sound {n k p r : ℕ} (h : scan n k p r = true) :
    ∃ s : Finset ℕ, r ≤ s.card ∧ ∀ q ∈ s,
      p ≤ q ∧ hit n q = true := by
  induction k generalizing p r with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact ⟨∅, by simp [h], by simp⟩
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hz
      exact ⟨∅, by simp [hz], by simp⟩
    split at h
    · rename_i found
      obtain ⟨s, hs, good⟩ := ih h
      have fresh : p ∉ s := fun hp => by have := (good p hp).1; omega
      refine ⟨insert p s, by rw [Finset.card_insert_of_notMem fresh]; omega, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨le_rfl, found⟩
      exact ⟨by have := (good q hq).1; omega, (good q hq).2⟩
    obtain ⟨s, hs, good⟩ := ih h
    exact ⟨s, hs, fun q hq => ⟨by have := (good q hq).1; omega, (good q hq).2⟩⟩

/-- The same computation also covers the range through 2000. -/
theorem bound (n : ℕ) (hn : Even n) (hi : n ≤ 20000)
    (hcount : OMA.S_oeis_a084562.numPartitions n ≤ 2) : n ≤ 68 := by
  by_contra hlo
  obtain ⟨m, hm⟩ := hn
  have test := List.all_eq_true.mp (checked ⟨(m-1) / 1000, by omega⟩)
    ((m-1) % 1000) (List.mem_range.mpr (by omega))
  change enough (2 * (1000 * ((m-1) / 1000) + (m-1) % 1000 + 1)) = true at test
  rw [show 2 * (1000 * ((m-1) / 1000) + (m-1) % 1000 + 1) = n by omega] at test
  simp only [enough, decide_eq_false hlo, Bool.false_or] at test
  obtain ⟨s, hs, good⟩ := scan_sound test
  have hcard : s.card ≤ OMA.S_oeis_a084562.numPartitions n := by
    apply Finset.card_le_card
    intro q hq
    have H := (good q hq).2
    simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    obtain ⟨⟨⟨⟨hp, hq'⟩, ho⟩, ho'⟩, hle⟩ := H
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      testPrime_sound (by omega) hp, Nat.odd_iff.mpr ho,
      testPrime_sound (by omega) hq', Nat.odd_iff.mpr ho', hle⟩
  omega

end ThreePartitions

theorem OMA.solution : OMA.R_oeis_a084562_R1.H2 := by
  intro n hn _ hi hcount
  exact ThreePartitions.bound n hn hi hcount
