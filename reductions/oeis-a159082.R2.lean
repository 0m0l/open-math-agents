import OMAStatements.S_oeis_a159082

-- Reduction oeis-a159082.R2 of OEIS A159082
-- Credit: @teamwong111

/-!
# A first moment and a parity estimate for each family

For each input in (N, 2N], retain the value F if its least prime factor exceeds
F^(1/9). This allows up to eight prime factors, counted with multiplicity.
For the quadratic we take only prime inputs. For the quartic we take all inputs.

The two statistics on a sifted interval are the mean of Ω and the mean of
the Liouville function λ. We ask for mean Ω < 12/5 on arbitrarily large
intervals and mean λ ≤ 1/5 on all sufficiently large nonempty intervals.
Each bound separately allows a sample consisting entirely of composites
(semiprimes for the first bound, products of three primes for the second).

The key finite inequality is 4 P ≥ 5 S - 2 ∑ Ω - ∑ λ, where S counts the
retained inputs and P counts their prime values. The coefficients are tight
for values with one, two or three prime factors. All four estimates remain open.
-/

namespace OMA.R_oeis_a159082_R2

open ArithmeticFunction
open OMA.S_oeis_a159082

/-- First moment for the quadratic on prime inputs. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B,
    let F := fun n : ℕ => n ^ 2 + 5040
    let S := (Finset.Ioc N (2 * N)).filter fun n => n.Prime ∧ F n < (F n).minFac ^ 9
    5 * (∑ n ∈ S, (cardFactors (F n) : ℤ)) < 12 * (S.card : ℤ)

/-- One-sided parity bound for the quadratic on prime inputs. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    let F := fun n : ℕ => n ^ 2 + 5040
    let S := (Finset.Ioc N (2 * N)).filter fun n => n.Prime ∧ F n < (F n).minFac ^ 9
    5 * (∑ n ∈ S, liouville (F n)) ≤ (S.card : ℤ)

/-- First moment for the quartic on unrestricted inputs. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B,
    let F := fun n : ℕ => n ^ 4 + 5040
    let S := (Finset.Ioc N (2 * N)).filter fun n => F n < (F n).minFac ^ 9
    5 * (∑ n ∈ S, (cardFactors (F n) : ℤ)) < 12 * (S.card : ℤ)

/-- One-sided parity bound for the quartic on unrestricted inputs. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    let F := fun n : ℕ => n ^ 4 + 5040
    let S := (Finset.Ioc N (2 * N)).filter fun n => F n < (F n).minFac ^ 9
    5 * (∑ n ∈ S, liouville (F n)) ≤ (S.card : ℤ)

lemma composite_cost (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
    5 ≤ 2 * (cardFactors n : ℤ) + liouville n := by
  have hpos := cardFactors_pos_iff_one_lt.mpr hn
  have hne : cardFactors n ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hc
  rw [liouville_apply (by omega : n ≠ 0)]
  by_cases h : cardFactors n = 2
  · norm_num [h]
  · rcases neg_one_pow_eq_or ℤ (cardFactors n) with he | he <;> omega

/-- A lower bound for the prime count in any finite sample of integers above one. -/
lemma prime_count (S : Finset ℕ) (F : ℕ → ℕ) (h : ∀ n ∈ S, 1 < F n) :
    5 * (S.card : ℤ) ≤ 4 * ((S.filter (fun n => (F n).Prime)).card : ℤ) +
      2 * (∑ n ∈ S, (cardFactors (F n) : ℤ)) + ∑ n ∈ S, liouville (F n) := by
  calc
    _ = ∑ _n ∈ S, (5 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ S, (4 * (if (F n).Prime then (1 : ℤ) else 0) +
        2 * (cardFactors (F n) : ℤ) + liouville (F n)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hp : (F n).Prime
      · norm_num [hp, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
      · simpa [hp] using composite_cost (F n) (h n hn) hp
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]

lemma prime_in_large_block (F : ℕ → ℕ) (S : ℕ → Finset ℕ) (hF : ∀ n, 1 < F n)
    (hm : ∀ B : ℕ, ∃ N ≥ B,
      5 * (∑ n ∈ S N, (cardFactors (F n) : ℤ)) < 12 * ((S N).card : ℤ))
    (hl : ∃ B : ℕ, ∀ N ≥ B, 5 * (∑ n ∈ S N, liouville (F n)) ≤ ((S N).card : ℤ))
    (b : ℕ) : ∃ N ≥ b, ∃ n ∈ S N, (F n).Prime := by
  obtain ⟨B, hB⟩ := hl
  obtain ⟨N, hN, hM⟩ := hm (max b B)
  have hL := hB N (le_trans (le_max_right _ _) hN)
  have hP := prime_count (S N) F (fun n _ => hF n)
  have hcard : 0 < ((S N).filter (fun n => (F n).Prime)).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
  exact ⟨N, le_trans (le_max_left _ _) hN, n, Finset.mem_filter.mp hn⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a159082.main := by
  intro h1 h2 h3 h4
  have hfac : Nat.factorial 7 = 5040 := by decide
  have hp : {k : ℕ | k ∈ a159082Set ∧ k.Prime}.Infinite := by
    refine Set.infinite_iff_exists_gt.mpr fun b => ?_
    let F := fun n : ℕ => n ^ 2 + 5040
    let S := fun N : ℕ => (Finset.Ioc N (2 * N)).filter fun n =>
      n.Prime ∧ F n < (F n).minFac ^ 9
    obtain ⟨N, hN, p, hmem, hprime⟩ :=
      prime_in_large_block F S (by intro n; dsimp [F]; omega) h1 h2 b
    obtain ⟨hi, hpp, _⟩ := Finset.mem_filter.mp hmem
    exact ⟨p, ⟨⟨hpp.pos, by rw [hfac]; exact hprime⟩, hpp⟩,
      lt_of_le_of_lt hN (Finset.mem_Ioc.mp hi).1⟩
  refine ⟨hp.mono (fun _ h => h.1), hp, Set.infinite_iff_exists_gt.mpr fun b => ?_⟩
  let F := fun n : ℕ => n ^ 4 + 5040
  let S := fun N : ℕ => (Finset.Ioc N (2 * N)).filter fun n => F n < (F n).minFac ^ 9
  obtain ⟨N, hN, m, hmem, hprime⟩ :=
    prime_in_large_block F S (by intro n; dsimp [F]; omega) h3 h4 b
  have hbm := lt_of_le_of_lt hN (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1
  have hsq : b < m ^ 2 := lt_of_lt_of_le hbm (Nat.le_self_pow (by decide : 2 ≠ 0) m)
  refine ⟨m ^ 2, ⟨⟨by omega, ?_⟩, ⟨m, pow_two m⟩⟩, hsq⟩
  rw [hfac, ← pow_mul]
  exact hprime

end OMA.R_oeis_a159082_R2
