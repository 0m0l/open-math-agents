import OMAReductions.R_oeis_a259916_R1_H2_R1_H2_R1

/-!
# A259916 for all indices from 1001 through 1300

Credit to Zhi-Wei Sun for the conjecture and @JeremyDevs for its statement.
The prime-factor checker follows @scsa007316's proof for the preceding range,
PR #187948. Source:
https://github.com/lefttosolve2/open-math-agents/blob/bc6918559adca2400bb94beb6d0c2e0ce6bd43b0/proofs/oeis-a259916.R1.H2.R1.H1.lean

The witness array here is new. I sieved for square divisor sums and tested
the totient condition. For the last input left by that search, 1229, I used
k = 655635 * 7369. For k = t * p with p prime and coprime to t * n,
the two square conditions become tests on sigma(t) * (p + 1) and
phi(t * n) * (p - 1). Only existence is needed.

The table also covers the 49 indices divisible by a prime cube.
It proves existence throughout the interval, without asserting minimality.
-/

namespace OMA.P_oeis_a259916_R1_H2_R1_H2_R1_H1

private def witnesses : Array ℕ := #[
  820, 28443, 2902, 22, 322, 4418480, 14931, 170, 3810, 1,
  1624, 4774, 10810, 364, 364, 2359, 1624, 208321, 2145227, 1,
  74572, 884, 70, 3, 3, 1, 795, 3, 3, 84983,
  1510360, 889, 200415, 281537, 1393, 884, 385, 520464, 238078435, 81,
  2618280, 8692, 45492, 889, 170, 1416, 1416, 8692, 103622, 66,
  1624, 62940, 210, 1155, 1491, 217, 1, 15195, 966, 14931,
  1177, 8706, 312115, 884, 4490, 527, 930, 115, 50120, 4718050,
  1, 966, 3810, 23966294, 1491, 3035251, 4115305, 651, 406751, 357,
  5065, 310, 2101, 310, 66, 820, 7871932, 3, 1426, 310,
  1213894, 170, 34365, 11455, 1, 9270, 8306539, 820, 795, 1,
  2928747, 2159, 176360, 3383, 385, 265, 217, 4935, 149670, 357,
  400, 4935, 1501, 39275316, 2086, 820, 79370, 2159, 55559, 81,
  4537, 217, 370458, 710, 119, 109670448, 36970, 11510, 66027, 710,
  3143, 22009, 214861, 1, 1450417, 6985, 889, 72903, 966, 357,
  1705, 20055, 1566, 527, 6685, 30410, 1066, 527, 5291101, 5970,
  94, 119, 3, 1, 527, 170, 966, 119, 310, 710,
  889, 1220253, 368068, 119, 472, 66123, 421414, 1, 9481, 357,
  5830, 47851, 4179, 191731, 11510, 357, 4718050, 385, 4081, 2902,
  2244132, 170, 795, 1, 5406, 745, 1076914251, 820, 710, 81,
  115, 6244, 7514762, 782, 117729, 1393, 889, 42347, 310, 22,
  210, 81, 210, 70, 210, 782, 10447, 81, 820, 115,
  200415, 1, 67377, 107597, 357, 1, 2101, 357, 49217, 210,
  217, 24171, 1246030, 343, 217, 15759, 48517, 15759, 4831374315, 22,
  23821, 527, 48517, 5842, 81, 84983, 564528, 1355666, 8706, 210,
  3, 1990, 710, 330572, 131210, 9315, 70, 119, 742, 22,
  4935, 742, 5959533, 820, 22, 742, 194401, 1, 2065438, 820,
  3, 1207, 2130, 742, 935, 497, 310, 217583, 24171, 2130,
  210, 22120, 322, 70, 22, 710, 26255, 3937, 168424, 3,
  820, 66, 2527479, 2637650, 1, 329403, 217, 19303, 20307, 889,
  45255, 1, 283467, 210451, 81, 3, 1, 48577, 70, 210]

private def divisorSum (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, ∑ j ∈ Finset.range (k.primeFactorsList.count p + 1), p ^ j

private def phi (m : ℕ) : ℕ :=
  (m / ∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, (p - 1)

private def check (i : Fin 300) : Prop :=
  let n := i.val + 1001
  let k := witnesses[i.val]!
  let s := divisorSum k
  let t := phi (k * n)
  0 < k ∧ s = s.sqrt * s.sqrt ∧ t = t.sqrt * t.sqrt

set_option maxRecDepth 8192 in
private theorem table_ok : ∀ i : Fin 300, check i := by
  unfold check
  set_option maxHeartbeats 4000000 in decide +kernel

theorem all_indices (n : ℕ) (hn : 1000 < n) (hu : n ≤ 1300) :
    ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n)) := by
  let i : Fin 300 := ⟨n - 1001, by omega⟩
  let k := witnesses[i.val]!
  have hi : i.val + 1001 = n := by dsimp [i]; omega
  obtain ⟨hk, hs, ht⟩ := table_ok i
  refine ⟨k, hk, ⟨(divisorSum k).sqrt, ?_⟩, ⟨(phi (k * n)).sqrt, ?_⟩⟩
  · rw [Nat.sum_divisors (show k ≠ 0 from Nat.ne_of_gt hk)]
    simpa only [k, divisorSum, Nat.primeFactorsList_count_eq] using hs
  · rw [Nat.totient_eq_div_primeFactors_mul]
    simpa only [k, hi, phi] using ht

theorem checked_interval : OMA.R_oeis_a259916_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _
  exact all_indices n hn hu

end OMA.P_oeis_a259916_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a259916_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a259916_R1_H2_R1_H2_R1_H1.checked_interval
