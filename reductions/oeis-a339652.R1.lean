import OMAStatements.S_oeis_a339652

-- Reduction oeis-a339652.R1 of A339652: every n is r(k) for some k > 0, where r(k) counts the
-- primes q <= k with 2k + 1 - 2q prime (the Lemoine representations of 2k + 1).
-- Credit: @vmancier
-- The kernel checks every n <= 100 with an explicit k (the least one, so k = a(n)); r(k) is
-- recomputed with an exact primality test below 143^2 = 20449 (coprimality with 142!).
-- H1 is the finite range 100 < n <= 1000 and H2 the tail n > 1000.

namespace OMA.R_oeis_a339652_R1

open OMA.S_oeis_a339652

/-- Exact primality test below 143^2 = 20449. -/
private def testPrime (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime else Nat.gcd p (Nat.factorial 142) == 1

/-- r(k), computed with the test above. -/
private def cnt (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun q => testPrime q && testPrime (2 * k + 1 - 2 * q)).card

/-- The least k with r(k) = n, for n = 0, ..., 100. -/
private def wit : List ℕ :=
  [
    1, 3, 4, 10, 8, 16, 22, 25, 37, 49, 55, 46, 52, 67, 76, 100, 82, 124, 115, 118, 160, 112,
    136, 181, 205, 196, 142, 157, 235, 241, 217, 202, 232, 277, 340, 247, 391, 337, 436, 424,
    481, 864, 292, 262, 448, 397, 520, 457, 367, 427, 595, 412, 382, 547, 487, 502, 517, 562,
    655, 703, 598, 760, 592, 745, 931, 472, 667, 757, 637, 652, 712, 1000, 916, 850, 934, 994,
    940, 577, 772, 832, 1240, 742, 1111, 955, 787, 862, 982, 682, 907, 1027, 1012, 1489, 1186,
    1414, 1057, 1147, 1042, 1177, 1132, 1228, 1162]

/-- Block b checks n = 10 b + j for j < 10 (and n = 100 in block 10). -/
private def covered (b : ℕ) : Bool :=
  (List.range 10).all fun j =>
    let n := 10 * b + j
    let k := wit.getD n 0
    !decide (n ≤ 100) || (decide (0 < k) && decide (k ≤ 10000) && cnt k == n)

/-- The finite range 100 < n <= 1000. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 1000 → 0 < a n

/-- The tail n > 1000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → 0 < a n

private theorem testPrime_iff {p : ℕ} (hp : p < 20449) : testPrime p = true ↔ p.Prime := by
  unfold testPrime
  split
  · exact decide_eq_true_iff
  rename_i hle
  rw [beq_iff_eq, ← Nat.Coprime, Nat.coprime_factorial_iff (by omega)]
  constructor
  · intro hm
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 143 ≤ p.minFac by omega) 2
    omega
  · intro h
    rw [h.minFac_eq]
    omega

private theorem r_eq {k : ℕ} (hk : k ≤ 10000) : r k = cnt k := by
  unfold r cnt
  congr 1
  apply Finset.filter_congr
  intro q hq
  rw [Finset.mem_range] at hq
  rw [Bool.and_eq_true, testPrime_iff (by omega), testPrime_iff (by omega)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 11) : covered b.val = true := by
  fin_cases b <;> decide +kernel

private theorem pos_of_witness {n k : ℕ} (hk : 0 < k) (h : r k = n) : 0 < a n := by
  classical
  have hex : ∃ k, 0 < k ∧ r k = n := ⟨k, hk, h⟩
  unfold a
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339652.main := by
  intro h1 h2 n
  by_cases hbig : 100 < n
  · by_cases htail : 1000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨n / 10, by omega⟩) (n % 10)
    (List.mem_range.mpr (by omega))
  rw [show 10 * (n / 10) + n % 10 = n by omega] at test
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at test
  rcases test with h | ⟨⟨hk, hle⟩, hc⟩
  · omega
  · exact pos_of_witness hk ((r_eq hle).trans hc)

end OMA.R_oeis_a339652_R1
