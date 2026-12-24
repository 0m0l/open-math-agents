import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H1

open Finset

private def reciprocal (i : ℕ) : ℚ := 1 / ((12 * i + 11 : ℕ) : ℚ)

private theorem progression_bound :
    ∀ c j : ℕ, ∀ P : Finset ℕ, P.card = c →
      (∀ p ∈ P, p % 12 = 11 ∧ 12 * j + 11 ≤ p) →
      ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ i ∈ range c, reciprocal (j + i) := by
  intro c
  induction c with
  | zero =>
    intro j P hcard _
    rw [card_eq_zero.mp hcard]
    simp
  | succ c ih =>
    intro j P hcard hmem
    have hne : P.Nonempty := card_pos.mp (by omega)
    let p := P.min' hne
    have hp : p ∈ P := min'_mem P hne
    have hlo : (1 : ℚ) / p ≤ reciprocal j := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (hmem p hp).2
    have htail : (P.erase p).card = c := by rw [card_erase_of_mem hp, hcard]; simp
    have hrest := ih (j + 1) (P.erase p) htail (by
      intro q hq
      have hqP := mem_of_mem_erase hq
      have hlt : p < q := lt_of_le_of_ne (min'_le P q hqP) (ne_of_mem_erase hq).symm
      have hp' := hmem p hp
      have hq' := hmem q hqP
      exact ⟨hq'.1, by omega⟩)
    rw [← add_sum_erase P _ hp, sum_range_succ']
    have heq : (∑ i ∈ range c, reciprocal (j + (i + 1))) =
        ∑ i ∈ range c, reciprocal (j + 1 + i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by omega]
    rw [heq, add_zero]
    exact (add_le_add hlo hrest).trans_eq (add_comm _ _)

private theorem block_bound (m a b : ℕ) (hm : 0 < m) (hb : 0 < b)
    (hab : b * m ≤ 12 * a + 11) :
    ∑ i ∈ range m, reciprocal (a + i) ≤ (1 : ℚ) / b := by
  calc
    _ ≤ ∑ _ ∈ range m, (1 : ℚ) / (b * m : ℕ) := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (hab.trans (by omega : 12 * a + 11 ≤ 12 * (a + i) + 11))
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      have hb0 : (b : ℚ) ≠ 0 := by positivity
      field_simp

private theorem power_bound (r : ℕ) :
    ∑ i ∈ range (2 ^ (r + 1) - 1), reciprocal i ≤
      (1 : ℚ) / 11 + r * (1 / 23 + 1 / 35) := by
  induction r with
  | zero => norm_num [reciprocal, sum_range_succ]
  | succ r ih =>
    let m : ℕ := 2 ^ r
    have hm : 0 < m := by dsimp [m]; positivity
    have ha : 2 ^ (r + 1) = 2 * m := by simp [m, pow_succ, mul_comm]
    have hb : 2 ^ (r + 1 + 1) = 4 * m := by
      rw [pow_succ, ha]
      omega
    have hsplit : 2 ^ (r + 1 + 1) - 1 = (2 ^ (r + 1) - 1 + m) + m := by omega
    have hleft := block_bound m (2 ^ (r + 1) - 1) 23 hm (by decide) (by omega)
    have hright := block_bound m (2 ^ (r + 1) - 1 + m) 35 hm (by decide) (by omega)
    change ∑ i ∈ range (2 ^ (r + 1 + 1) - 1), reciprocal i ≤
      (1 : ℚ) / 11 + ((r + 1 : ℕ) : ℚ) * (1 / 23 + 1 / 35)
    rw [hsplit, sum_range_add, sum_range_add]
    push_cast
    linarith

theorem bound : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1.H1 := by
  intro P hc hmem
  have hP := progression_bound P.card 0 P rfl fun p hp => ⟨hmem p hp, by have := hmem p hp; omega⟩
  simp only [zero_add] at hP
  have hidx : P.card ≤ 2 ^ (49 + 1) - 1 := by norm_num; omega
  have hm := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hidx)
    (f := reciprocal) (fun i _ _ => by unfold reciprocal; positivity)
  have hsum := hP.trans (hm.trans (power_bound 49))
  have hlim : (1 : ℚ) / 3 + (1 / 11 + 49 * (1 / 23 + 1 / 35)) < 4 := by norm_num
  exact (add_le_add (le_refl ((1 : ℚ) / 3)) hsum).trans_lt hlim

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1.H1 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H1.bound
