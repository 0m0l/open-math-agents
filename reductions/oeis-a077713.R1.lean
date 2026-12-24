import OMAStatements.S_oeis_a077713
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a077713.R1 of A077713: a(0) = 3, a(n+1) = nextPrimePrefix (a n).
-- Credit: @vmancier
-- Proves the mod-3 obstruction (3 | d + x implies d * 10^k + x is composite for k >= 1),
-- proves exact nextPrimePrefix values using decidable factor witness lists for all smaller
-- legal candidates, closes n = 0..5 explicitly, and splits the remaining range into
-- H1 (6 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a077713_R1

open OMA.S_oeis_a077713

/-- Remaining steps 6 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 100 →
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

/-- Remaining steps n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

section Helpers

private theorem ten_pow_mod_three (k : ℕ) : 10 ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ']; omega

private theorem mod_three_obstruction {x d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h3 : 3 ∣ d + x) : ¬ (d * 10 ^ k + x).Prime := by
  have h10 : 10 ^ k % 3 = 1 := ten_pow_mod_three k
  have hmod : (d * 10 ^ k + x) % 3 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, h10]
    omega
  have hbig : 3 < d * 10 ^ k + x := by
    have h10p : 10 ≤ 10 ^ k := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hmul : 10 ≤ d * 10 ^ k := by
      calc 10 = 1 * 10 := by norm_num
        _ ≤ d * 10 ^ k := Nat.mul_le_mul hd h10p
    omega
  intro hp
  have hdvd : 3 ∣ d * 10 ^ k + x := Nat.dvd_of_mod_eq_zero hmod
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd
  omega

private def checkWitnesses (x : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  ws.all (fun t => decide (1 < t.2.2 ∧ t.2.2 < t.1 * 10 ^ t.2.1 + x ∧ (t.1 * 10 ^ t.2.1 + x) % t.2.2 = 0))

private def coversSmaller (L d k : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (k - L + 1)).all (fun off =>
    let k' := L + off
    (List.range 9).all (fun i =>
      let d' := i + 1
      decide (k' = k ∧ d ≤ d') || ws.any (fun t => decide (t.1 = d' ∧ t.2.1 = k'))))

private theorem not_prime_of_covers {x L d k : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hd_le : d ≤ 9) (hchk : checkWitnesses x ws = true) (hcov : coversSmaller L d k ws = true)
    {d' k' : ℕ} (hd1 : 1 ≤ d') (hd9 : d' ≤ 9) (hkL : L ≤ k')
    (hlt : d' * 10 ^ k' + x < d * 10 ^ k + x) : ¬ (d' * 10 ^ k' + x).Prime := by
  have hk_le : k' ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ k' := by omega
    have hpow : 10 * 10 ^ k ≤ 10 ^ k' := by
      calc 10 * 10 ^ k = 10 ^ (k + 1) := by rw [pow_succ']
        _ ≤ 10 ^ k' := Nat.pow_le_pow_right (by decide) hk1
    have h1 : d * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul_right _ hd_le
    have h2 : 10 * 10 ^ k ≤ d' * 10 ^ k' := by
      calc 10 * 10 ^ k ≤ 1 * 10 ^ k' := by simpa using hpow
        _ ≤ d' * 10 ^ k' := Nat.mul_le_mul_right _ hd1
    omega
  have hd_lt_if : k' = k → d' < d := by
    intro heq; subst heq
    have hmul : d' * 10 ^ k' < d * 10 ^ k' := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [coversSmaller, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true] at hcov
  have hcell := hcov (k' - L) (by omega) (d' - 1) (by omega)
  have hk_eq : L + (k' - L) = k' := by omega
  have hd_eq : d' - 1 + 1 = d' := by omega
  rw [hk_eq, hd_eq] at hcell
  rcases hcell with himp | ⟨t, htm, ht1, ht2⟩
  · exact absurd himp.2 (not_le_of_gt (hd_lt_if himp.1))
  · simp only [checkWitnesses, List.all_eq_true, decide_eq_true_eq] at hchk
    have hw := hchk t htm
    rw [ht1, ht2] at hw
    intro hp
    have hdvd : t.2.2 ∣ d' * 10 ^ k' + x := Nat.dvd_of_mod_eq_zero hw.2.2
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

private theorem nextPrimePrefix_eq {x L d k : ℕ} (hL : (Nat.digits 10 x).length = L)
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hkL : L ≤ k) (hp : (d * 10 ^ k + x).Prime)
    (ws : List (ℕ × ℕ × ℕ)) (hchk : checkWitnesses x ws = true)
    (hcov : coversSmaller L d k ws = true) :
    nextPrimePrefix x = d * 10 ^ k + x := by
  unfold nextPrimePrefix
  set S : Set ℕ := {p : ℕ | p.Prime ∧ ∃ d' k' : ℕ,
    1 ≤ d' ∧ d' ≤ 9 ∧ (Nat.digits 10 x).length ≤ k' ∧ p = d' * 10 ^ k' + x}
  have hmem : d * 10 ^ k + x ∈ S := ⟨hp, d, k, hd1, hd9, hL ▸ hkL, rfl⟩
  have hle : sInf S ≤ d * 10 ^ k + x := Nat.sInf_le hmem
  apply le_antisymm hle
  apply le_csInf ⟨_, hmem⟩
  intro q hq
  obtain ⟨hqp, d', k', hd1', hd9', hk', rfl⟩ := hq
  by_contra hlt
  have hlt' : d' * 10 ^ k' + x < d * 10 ^ k + x := Nat.lt_of_not_ge hlt
  exact not_prime_of_covers hd9 hchk hcov hd1' hd9' (hL ▸ hk') hlt' hqp

private theorem a_0 : a 0 = 3 := rfl

private theorem a_1 : a 1 = 13 := by
  show nextPrimePrefix (a 0) = 13
  rw [a_0]
  have h := nextPrimePrefix_eq (x := 3) (L := 1) (d := 1) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [] (by decide) (by decide)
  simpa using h

private theorem a_2 : a 2 = 113 := by
  show nextPrimePrefix (a 1) = 113
  rw [a_1]
  have h := nextPrimePrefix_eq (x := 13) (L := 2) (d := 1) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [] (by decide) (by decide)
  simpa using h

private theorem a_3 : a 3 = 2113 := by
  show nextPrimePrefix (a 2) = 2113
  rw [a_2]
  have h := nextPrimePrefix_eq (x := 113) (L := 3) (d := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [(1, 3, 3)] (by decide) (by decide)
  simpa using h

private theorem a_4 : a 4 = 12113 := by
  show nextPrimePrefix (a 3) = 12113
  rw [a_3]
  have h := nextPrimePrefix_eq (x := 2113) (L := 4) (d := 1) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [] (by decide) (by decide)
  simpa using h

private theorem a_5 : a 5 = 612113 := by
  show nextPrimePrefix (a 4) = 612113
  rw [a_4]
  have h := nextPrimePrefix_eq (x := 12113) (L := 5) (d := 6) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [(1, 5, 3), (2, 5, 11), (3, 5, 19), (4, 5, 3), (5, 5, 7)] (by decide) (by decide)
  simpa using h

private theorem a_6 : a 6 = 50612113 := by
  show nextPrimePrefix (a 5) = 50612113
  rw [a_5]
  have h := nextPrimePrefix_eq (x := 612113) (L := 6) (d := 5) (k := 7)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    [(1, 6, 3), (2, 6, 7), (3, 6, 73), (4, 6, 3), (5, 6, 13), (6, 6, 1307), (7, 6, 3), (8, 6, 67), (9, 6, 7), (1, 7, 3), (2, 7, 223), (3, 7, 7), (4, 7, 3)] (by decide) (by decide)
  simpa using h

private theorem small_cases (n : ℕ) (hn : n ≤ 5) :
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime := by
  interval_cases n
  · rw [a_0]; exact ⟨1, 1, by decide, by decide, by decide, by norm_num⟩
  · rw [a_1]; exact ⟨1, 2, by decide, by decide, by decide, by norm_num⟩
  · rw [a_2]; exact ⟨2, 3, by decide, by decide, by decide, by norm_num⟩
  · rw [a_3]; exact ⟨1, 4, by decide, by decide, by decide, by norm_num⟩
  · rw [a_4]; exact ⟨6, 5, by decide, by decide, by decide, by norm_num⟩
  · rw [a_5]; exact ⟨5, 7, by decide, by decide, by decide, by norm_num⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077713.main := by
  intro h1 h2 n
  by_cases hs : n ≤ 5
  · exact small_cases n hs
  by_cases h100 : n ≤ 100
  · exact h1 n (by omega) h100
  · exact h2 n (by omega)

end OMA.R_oeis_a077713_R1
