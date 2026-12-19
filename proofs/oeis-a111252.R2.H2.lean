import OMAReductions.R_oeis_a111252_R2
import Mathlib

open Finset

-- Step oeis-a111252.R2.H2: hypothesis H2 of reduction oeis-a111252.R2
-- Credit: @circular-reference-101
-- H2 := ∀ C B : ℕ, ∃ m ≥ B,   C*m^2 < ((range (m^3)).filter fun k => (2*k+1).Prime).card


namespace A111252H2

/-- Every prime up to `n` other than `2` is `2k+1` for some counted `k < n`. -/
theorem pi_le_count (n : ℕ) :
    Nat.primeCounting n ≤ ((range n).filter fun k => (2 * k + 1).Prime).card + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (range (n + 1)).filter Nat.Prime ⊆
      insert 2 (((range n).filter fun k => (2 * k + 1).Prime).image fun k => 2 * k + 1) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpn, hp⟩ := hp
    rcases hp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · apply mem_insert_of_mem
      obtain ⟨k, rfl⟩ := hodd
      simp only [mem_image, mem_filter, mem_range]
      exact ⟨k, ⟨by omega, hp⟩, rfl⟩
  calc ((range (n + 1)).filter Nat.Prime).card
      ≤ (insert 2 (((range n).filter fun k => (2 * k + 1).Prime).image
          fun k => 2 * k + 1)).card := card_le_card hsub
    _ ≤ (((range n).filter fun k => (2 * k + 1).Prime).image fun k => 2 * k + 1).card + 1 :=
        card_insert_le _ _
    _ ≤ ((range n).filter fun k => (2 * k + 1).Prime).card + 1 := by
        have := card_image_le (s := (range n).filter fun k => (2 * k + 1).Prime)
          (f := fun k : ℕ => 2 * k + 1)
        omega

/-- The analytic estimate: `C m^2 + 1 < π (m^3)` once `√m ≥ 100 (C + 2)`. -/
theorem big (C m : ℕ) (hm : (100 * ((C : ℝ) + 2)) ^ 2 ≤ m) :
    (C : ℝ) * m ^ 2 + 1 < Nat.primeCounting (m ^ 3) := by
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set s := Real.sqrt m with hs_def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : s ^ 2 = m := Real.sq_sqrt hm0
  have hs200 : 200 ≤ s := by
    rw [hs_def]
    calc (200 : ℝ) ≤ 100 * ((C : ℝ) + 2) := by linarith
      _ = Real.sqrt ((100 * ((C : ℝ) + 2)) ^ 2) := by rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hm
  have hsC : 100 * ((C : ℝ) + 2) ≤ s := by
    rw [hs_def]
    calc 100 * ((C : ℝ) + 2) = Real.sqrt ((100 * ((C : ℝ) + 2)) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hm
  have hmpos : (1 : ℝ) < m := by nlinarith
  -- log m ≤ 2 s
  have hlogm : Real.log m ≤ 2 * s := by
    have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log m = 2 * Real.log s := by
      rw [← hsq, Real.log_pow]; push_cast; ring
    linarith
  have hlogm0 : 0 < Real.log m := Real.log_pos hmpos
  set n : ℕ := m ^ 3 with hn
  have hnR : (n : ℝ) = (m : ℝ) ^ 3 := by rw [hn]; push_cast; ring
  have hlogn : Real.log n = 3 * Real.log m := by rw [hnR, Real.log_pow]; push_cast; ring
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by rw [hnR]; positivity)]
    apply Real.log_le_log (by positivity)
    have : (1 : ℝ) ≤ n := by rw [hnR]; exact one_le_pow₀ hmpos.le
    linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have key := Chebyshev.pi_ge n
  have hlogn0 : 0 < Real.log n := by rw [hlogn]; linarith
  rw [div_le_iff₀ hlogn0] at key
  -- reduce to: (C m^2 + 1) log n < n log 2 - log (n+1)
  suffices h : ((C : ℝ) * m ^ 2 + 1) * Real.log n < n * Real.log 2 - Real.log (n + 1) by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hlogn0.le
    linarith
  rw [hlogn, hnR]
  have hm2 : (m : ℝ) = s ^ 2 := hsq.symm
  have hb : ((C : ℝ) * m ^ 2 + 1) * (3 * Real.log m) + (Real.log 2 + 3 * Real.log m)
      ≤ ((C : ℝ) + 2) * m ^ 2 * (6 * s) + 1 := by
    have hm2pos : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlogm (show (0 : ℝ) ≤ 3 * ((C : ℝ) * m ^ 2 + 1) by positivity)]
  have hc : ((C : ℝ) + 2) * m ^ 2 * (6 * s) ≤ 6 / 100 * (m : ℝ) ^ 3 := by
    have : ((C : ℝ) + 2) * s ≤ s * s / 100 := by nlinarith
    have hm3 : (m : ℝ) ^ 3 = m ^ 2 * (s * s) := by rw [hm2]; ring
    rw [hm3]
    have hmm : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hmm]
  have hm3big : (100 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
  have : Real.log ((m : ℝ) ^ 3 + 1) ≤ Real.log 2 + 3 * Real.log m := by
    rw [← hnR, ← hlogn]; exact hlogn1
  nlinarith

end A111252H2

open A111252H2 in
theorem OMA.solution : OMA.R_oeis_a111252_R2.H2 := by
  intro C B
  obtain ⟨M, hM⟩ := exists_nat_ge ((100 * ((C : ℝ) + 2)) ^ 2)
  refine ⟨max B M, le_max_left _ _, ?_⟩
  have h1 := big C (max B M) (hM.trans (by exact_mod_cast le_max_right B M))
  have h2 := pi_le_count ((max B M) ^ 3)
  have h1' : C * (max B M) ^ 2 + 1 < Nat.primeCounting ((max B M) ^ 3) := by
    exact_mod_cast h1
  omega
