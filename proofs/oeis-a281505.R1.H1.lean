import OMAReductions.R_oeis_a281505_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a281505_R1.H1 := by
  intro p inst x w A B hx ha support lower upper
  let s := (range x).filter p
  have eq : ∑ i ∈ s, w i = ∑ i ∈ range x, w i := sum_filter_of_ne support
  have sub : ∑ i ∈ s, (w i)^2 ≤ ∑ i ∈ range x, (w i)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,eq] at cs
  have pos : 0 < ∑ i ∈ range x, w i := by
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) lower) ha.le
  have bound : ∑ i ∈ range x, w i ≤ (s.card:ℝ) * B := by
    apply le_of_mul_le_mul_left _ pos
    rw [← sq]
    exact cs.trans ((mul_le_mul_of_nonneg_left (sub.trans upper) (by positivity)).trans_eq (by ring))
  rw [Nat.count_eq_card_filter_range]
  exact lower.trans ((mul_le_mul_of_nonneg_right bound ha.le).trans_eq (mul_right_comm _ _ _))
