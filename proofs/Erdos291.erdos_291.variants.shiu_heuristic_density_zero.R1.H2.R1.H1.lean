import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1_H2_R1.H1 := by
  intro N k a b w hb
  have count (l r : ℕ) (c : ℤ) (hr : r ≤ N) :
      (∑ n ∈ Icc 1 N, if l < n ∧ n ≤ r then c else 0) = c * ↑(r - l) := by
    have h : (Icc 1 N).filter (fun n => l < n ∧ n ≤ r) = Ioc l r := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    rw [← sum_filter, h, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
  let f (n : ℕ) (i : Fin k) : ℤ := if a i < n ∧ n ≤ b i then w i else 0
  have linear : (∑ n ∈ Icc 1 N, ∑ i, f n i) =
      ∑ i, (w i : ℤ) * ↑(b i - a i) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => count _ _ _ (hb i)
  have quad : (∑ n ∈ Icc 1 N, (∑ i, f n i) ^ 2) =
      ∑ i, ∑ j, (w i : ℤ) * w j * ↑(min (b i) (b j) - max (a i) (a j)) := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← count _ _ _ ((min_le_left _ _).trans (hb i))]
    refine sum_congr rfl fun n _ => ?_
    simp only [f, max_lt_iff, le_min]
    split_ifs <;> first | omega | ring
  change (∑ n ∈ Icc 1 N, (1 - ∑ i, f n i) ^ 2) = _
  simp only [sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, linear, quad]
  simp [Nat.card_Icc]
