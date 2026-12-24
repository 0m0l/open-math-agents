import OMAReductions.R_oeis_a391538_R1

-- Problem: A391538: Guaranteed win if opponent chooses one of three baskets and the player chooses the coins with values from 1 to n (see Comments for
-- Credit: @sobrien032

/-!
# The three-basket game

Ruediger Jehn posed the general formula in OEIS A391538.
Fabien Nießen and Silas Rathke studied the 2025-coin game.
Herman Palmgren formalized the problem statement.

This step needs only the upper bound, which follows by choosing a least-loaded
basket. (The full proof's lower bound reserves the largest coin and partitions
the smaller coins into three groups.)
-/

namespace BasketWork

open Finset OMA.S_oeis_a391538

private theorem least_basket_bound {t n total : ℕ} {coins : Finset ℕ}
    {score : Fin 3 → ℕ} (win : CanForce t coins score)
    (mass : (∑ i, score i) + (∑ c ∈ coins, c) = total)
    (sizes : ∀ c ∈ coins, c ≤ n)
    (safe : ∀ i, 3 * score i ≤ total + 2 * n) : 3 * t ≤ total + 2 * n := by
  induction win with
  | finish reached =>
    obtain ⟨i, hi⟩ := reached
    exact (Nat.mul_le_mul_left 3 hi).trans (safe i)
  | @turn coins score choice legal play ih =>
    obtain ⟨i, _, least⟩ := univ.exists_min_image score univ_nonempty
    have hmin : 3 * score i ≤ ∑ j, score j := by
      simpa using card_nsmul_le_sum univ score _ least
    have erase := coins.sum_erase_add (fun c => c) (legal i)
    have update : (∑ j, Function.update score i (score i + choice i) j) =
        (∑ j, score j) + choice i := by
      rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
      have ei := univ.sum_erase_add score (mem_univ i)
      omega
    apply ih i
    · rw [update]
      omega
    · exact fun c hc => sizes c (mem_of_mem_erase hc)
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        have hsize := sizes (choice i) (legal i)
        omega
      · rw [Function.update_of_ne hj]
        exact safe j

theorem upper : OMA.R_oeis_a391538_R1.H2 := by
  intro n _ t h
  have bound := least_basket_bound (n := n) (total := ∑ c ∈ Icc 1 n, c)
    h (by simp) (fun _ hc => (mem_Icc.mp hc).2) (by simp)
  have hset : Icc 1 n = (range (n + 1)).erase 0 := by
    ext i
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  have hzero := (range (n + 1)).sum_erase_add (fun c : ℕ => c)
    (show 0 ∈ range (n + 1) by simp)
  simp only [Nat.add_zero, sum_range_succ] at hzero
  rw [hset, hzero] at bound
  have gauss := sum_range_id_mul_two n
  omega

end BasketWork

theorem OMA.solution : OMA.R_oeis_a391538_R1.H2 :=
  BasketWork.upper
