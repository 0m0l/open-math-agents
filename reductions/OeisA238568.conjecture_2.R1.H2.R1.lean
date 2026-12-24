import OMAReductions.R_OeisA238568_conjecture_2_R1

/-!
# Prime gaps that contribute to Zhi-Wei Sun's A238568

The reduction uses the parent formalization by @ihateSAS. Previous
computational checks were reported by @cks442-star and @Heroic297.
Prime-gap identity and reduction by @follperson with OpenAI Codex.

Index the primes from zero. The rank j+1 is attained exactly on the
half-open interval between primes of indices j and j+1. The number of
eligible multiples of n below its right endpoint, minus the count below
its left endpoint, is its contribution when n²-(j+1) is prime.
-/
namespace OMA.R_OeisA238568_conjecture_2_R1_H2_R1
open Finset

private theorem count_le_iff_multiple (n k j : ℕ) (hn : 0 < n) :
    Nat.primeCounting (k*n) ≤ j ↔ k ≤ (Nat.nth Nat.Prime j - 1) / n := by
  change Nat.count Nat.Prime (k*n + 1) ≤ j ↔ _
  rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.le_div_iff_mul_le hn]
  change k*n + 1 ≤ Nat.nth Nat.Prime j ↔ k*n ≤ Nat.nth Nat.Prime j - 1
  have := Nat.add_two_le_nth_prime j
  omega

/-- Exact number of eligible multiples in the gap after the j-th zero-indexed prime. -/
theorem count_in_gap (n j : ℕ) (hn : 2 ≤ n) :
    ((Ico 1 n).filter (fun k => Nat.primeCounting (k*n) = j+1)).card =
      min (n-1) ((Nat.nth Nat.Prime (j+1) - 1) / n) -
      min (n-1) ((Nat.nth Nat.Prime j - 1) / n) := by
  let cut := fun i => min (n-1) ((Nat.nth Nat.Prime i - 1) / n)
  have hset : ((Ico 1 n).filter (fun k => Nat.primeCounting (k*n) = j+1)) =
      Ioc (cut j) (cut (j+1)) := by
    ext k
    simp only [mem_filter, mem_Ico, mem_Ioc, cut, le_min_iff, min_lt_iff]
    have _ := Nat.zero_le ((Nat.nth Nat.Prime j - 1) / n)
    have lo := count_le_iff_multiple n k j (by omega)
    have hi := count_le_iff_multiple n k (j+1) (by omega)
    omega
  rw [hset, Nat.card_Ioc]

private theorem positive_rank (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    0 < Nat.primeCounting (k*n) := by
  have bound : 1 < k*n := by nlinarith
  exact Nat.pos_of_ne_zero fun h => (Nat.primeCounting_eq_zero_iff.mp h).not_gt bound

/-- Repeated samples of one positive rank force its prime gap to be longer
than the spacing of the samples. -/
theorem repeated_rank_forces_long_gap (n k l j : ℕ) (hkl : k < l)
    (hk : Nat.primeCounting (k*n) = j+1) (hl : Nat.primeCounting (l*n) = j+1) :
    n < Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j := by
  have lower : Nat.nth Nat.Prime j < k*n+1 :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp
      (show j < Nat.count Nat.Prime (k*n+1) by
        change j < Nat.primeCounting (k*n)
        omega)
  have upper : l*n+1 ≤ Nat.nth Nat.Prime (j+1) :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
      (show Nat.count Nat.Prime (l*n+1) ≤ j+1 from hl.le)
  have sep := Nat.mul_le_mul_right n (show k+1 ≤ l by omega)
  rw [Nat.add_mul, Nat.one_mul] at sep
  omega

/-- Sum of all prime-producing gap contributions, with both endpoints clipped
to the allowed multiples n, 2n, ..., (n-1)n. -/
theorem prime_gap_sum (n : ℕ) (hn : 2 ≤ n) :
    OeisA238568.a n =
      ∑ j ∈ (range (n^2)).filter (fun j => Nat.Prime (n^2-(j+1))),
        (min (n-1) ((Nat.nth Nat.Prime (j+1)-1) / n) -
         min (n-1) ((Nat.nth Nat.Prime j-1) / n)) := by
  let s := (range (n^2)).filter (fun j => Nat.Prime (n^2-(j+1)))
  let idx := fun k => Nat.primeCounting (k*n)-1
  have allRanks : ((Ico 1 n).filter (fun k => idx k ∈ s)) =
      (Ico 1 n).filter (fun k => Nat.Prime (n^2 - Nat.primeCounting (k*n))) := by
    ext k
    simp only [mem_filter, mem_Ico, s, mem_range, and_congr_right_iff]
    intro hk
    have hpos := positive_rank n k hn hk.1
    have hlt : k*n < n^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hk.2 (by omega : 0<n)
    have hub : Nat.primeCounting (k*n) ≤ k*n+1 := Nat.count_le Nat.Prime
    have heq : idx k + 1 = Nat.primeCounting (k*n) := by dsimp [idx]; omega
    rw [heq]
    exact and_iff_right (by dsimp [idx]; omega)
  change _ = ∑ j ∈ s, _
  unfold OeisA238568.a
  rw [← allRanks, ← sum_card_fiberwise_eq_card_filter (Ico 1 n) s idx]
  apply sum_congr rfl
  intro j _
  rw [← count_in_gap n j hn]
  congr 1
  ext k
  simp only [mem_filter, mem_Ico, and_congr_right_iff]
  intro hk
  have := positive_rank n k hn hk.1
  dsimp [idx]
  omega

private theorem sum_one_iff (s : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = 1 ↔ ∃ j ∈ s, f j = 1 ∧ ∀ i ∈ s, i ≠ j → f i = 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun i (_ : i ∈ s) => Nat.zero_le (f i))).mp
      (show 0 < ∑ i ∈ s, f i by omega)
    have split := Finset.add_sum_erase s f hj
    have hjone : f j = 1 := by omega
    refine ⟨j,hj,hjone,?_⟩
    intro i hi hij
    have rem : ∑ t ∈ s.erase j, f t = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Nat.zero_le (f t))).mp rem i
      (mem_erase.mpr ⟨hij,hi⟩)
  · rintro ⟨j,hj,hone,hzero⟩
    rw [Finset.sum_eq_single_of_mem j hj hzero, hone]

/-- Exact criterion for Sun's count to equal one. A single gap contributes
one sample and all the other candidate gaps contribute zero. -/
theorem count_one_iff_single_gap (n : ℕ) (hn : 2 ≤ n) :
    let s := (range (n^2)).filter (fun j => Nat.Prime (n^2-(j+1)))
    let cut := fun j => min (n-1) ((Nat.nth Nat.Prime j-1) / n)
    OeisA238568.a n = 1 ↔ ∃ j ∈ s, cut (j+1) - cut j = 1 ∧
      ∀ i ∈ s, i ≠ j → cut (i+1) - cut i = 0 := by
  dsimp only
  rw [prime_gap_sum n hn]
  exact sum_one_iff _ _

/-- The classification on the initial interval. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 500 → OeisA238568.a n = 1 →
  n ∈ ({2,3,4,8,10,24,41} : Set ℕ)

/-- Past the finite interval, every prime-producing gap that contains exactly
one allowed multiple has a different prime-producing gap with an allowed multiple. -/
def H2 : Prop := ∀ n : ℕ, 500 < n →
  let cut := fun j => min (n-1) ((Nat.nth Nat.Prime j-1) / n)
  ∀ j < n^2, Nat.Prime (n^2-(j+1)) → cut (j+1) - cut j = 1 →
  ∃ i < n^2, i ≠ j ∧ Nat.Prime (n^2-(i+1)) ∧ cut i < cut (i+1)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_2_R1.H2 := by
  intro finite gaps n h
  by_cases small : n ≤ 500
  · exact finite n small h
  · have hn : 2 ≤ n := by omega
    obtain ⟨j,hj,hone,honly⟩ := (count_one_iff_single_gap n hn).mp h
    obtain ⟨hjlt,hjp⟩ := mem_filter.mp hj
    obtain ⟨i,hi,hij,hip,hpos⟩ := gaps n (by omega) j (mem_range.mp hjlt) hjp hone
    have hzero := honly i (mem_filter.mpr ⟨mem_range.mpr hi, hip⟩) hij
    dsimp only at hpos hzero
    exact (Nat.sub_ne_zero_of_lt hpos) hzero |>.elim

end OMA.R_OeisA238568_conjecture_2_R1_H2_R1
