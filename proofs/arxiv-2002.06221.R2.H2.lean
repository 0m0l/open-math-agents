import OMAReductions.R_arxiv_2002_06221_R2
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2.H2 := by
  intro S m w F e c C wn cp Cp large first second
  let a := ∑ i ∈ S, e i
  have ha : 1 ≤ a := large
  let g (x : Fin m) := ∑ i ∈ S, F i x
  have lo : c*a ≤ ∑ x, w x * g x := by
    dsimp [a,g]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_le_sum first
  have hi : ∑ x, w x * g x ^ 2 ≤ C * (a^2 + 4*a) := by
    refine le_trans (le_of_eq ?_) second
    calc
      _ = ∑ x, ∑ i ∈ S, ∑ j ∈ S, w x * F i x * F j x := by
        simp only [g,sq,← sum_mul,← mul_sum,mul_assoc]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
  have cs : (∑ x, w x * g x)^2 ≤ (∑ x, w x) * ∑ x, w x * g x ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun x _ => wn x
    · exact fun x _ => mul_nonneg (wn x) (sq_nonneg _)
    · intro x _
      exact le_of_eq (by ring)
  have nonneg : 0 ≤ ∑ x, w x := sum_nonneg (fun x _ => wn x)
  have ap : 0 < a := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos ap 2)
  calc
    c^2 * a^2 = (c*a)^2 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) lo 2
    _ ≤ _ := cs
    _ ≤ (∑ x, w x) * (C * (a^2 + 4*a)) := mul_le_mul_of_nonneg_left hi nonneg
    _ ≤ (∑ x, w x) * (C * (5*a^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by nlinarith) Cp.le) nonneg
    _ = _ := by ring
