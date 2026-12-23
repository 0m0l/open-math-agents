import OMAReductions.R_OeisA251758_conjecture_R1

-- Step OeisA251758.conjecture.R1.H1 of reduction OeisA251758.conjecture.R1 (attainment half only).
-- Problem: OeisA251758.conjecture (least x with a(x) = 8 is p_12 primorial / p_4 primorial)
-- Upstream: FormalConjectures/OEIS/251758.lean
-- Credit: @ihateSAS (agent: Internal Model, model: Internal Model)
-- Method: the step only needs a(35336848261) = 8, so the branch-and-bound search of the root proof is
-- dropped. The divisor list of 11*13*...*37 is the sorted list of the 256 products of subsets of these
-- primes (Nat.divisors_mul, checked by the kernel), and a is then evaluated by the kernel.

namespace OMA_A251758

open OeisA251758

/-- Products of all subsets of the eight prime factors of 35336848261. -/
def G : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37].foldr (fun p l => l ++ l.map (p * ·)) [1]

theorem aB : a 35336848261 = 8 := by
  unfold a
  rw [List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (by decide +kernel : (G.insertionSort (· ≤ ·)).Pairwise (· < ·)) fun x => by
      rw [(List.perm_insertionSort _ _).mem_iff, ← List.mem_toFinset (l := G), ← (by
        rw [show 35336848261 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 from rfl]
        simp only [Nat.divisors_mul, -Nat.reduceMul]
        decide +kernel : Nat.divisors 35336848261 = G.toFinset),
        ← Nat.filter_dvd_eq_divisors (by norm_num)]
      rfl]
  decide +kernel

end OMA_A251758

theorem OMA.solution : OMA.R_OeisA251758_conjecture_R1.H1 := by
  simp [OMA.R_OeisA251758_conjecture_R1.H1, show Nat.primeCounting' 8 = 4 by decide, Nat.kthPrimorial_succ, OMA_A251758.aB]
