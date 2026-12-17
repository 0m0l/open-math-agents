import OMAReductions.R_OeisA212496_conjecture_3_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt

-- Reduction OeisA212496.conjecture_3.R1.H2.R1 of step OeisA212496.conjecture_3.R1.H2
-- Credit: @Alewawa

/-! An integer bound on the finite range and interpolation on a sparse grid beyond it. -/

namespace OMA.R_OeisA212496_conjecture_3_R1_H2_R1

/-- An integer certificate for the upper bound with constant 23/10. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000000 < n → n ≤ 729000000000000 → 0 ≤ OeisA212496.a n →
    100 * (OeisA212496.a n) ^ 2 ≤ 529 * (n : ℤ)

/-- A bound with room for interpolation at regularly spaced points in each square interval. -/
def H2 : Prop :=
  ∀ k j : ℕ, 27000000 ≤ k → j * (k / 4 + 1) ≤ 2 * k →
    let m := k ^ 2 + j * (k / 4 + 1)
    (OeisA212496.a m : ℝ) <
      Real.sqrt (m : ℝ) * (Real.log (Real.log (m : ℝ)) - 1 / 4)

private theorem a_succ_le (n : ℕ) :
    OeisA212496.a (n + 1) ≤ OeisA212496.a n + 1 := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    simp [Finset.mem_Icc]
  rw [OeisA212496.a, hIcc, Finset.sum_insert hnot, OeisA212496.a]
  split <;> omega

private theorem a_le_add_gap {m n : ℕ} (hmn : m ≤ n) :
    (OeisA212496.a n : ℝ) ≤ (OeisA212496.a m : ℝ) + ((n - m : ℕ) : ℝ) := by
  have h : OeisA212496.a n ≤ OeisA212496.a m + (n : ℤ) - (m : ℤ) := by
    induction n, hmn using Nat.le_induction with
    | base => omega
    | succ n _ ih =>
      have hs := a_succ_le n
      omega
  rw [add_sub_assoc, ← Int.ofNat_sub hmn] at h
  exact_mod_cast h

private theorem log_log_lower {x : ℝ} (hx : 3000000 ≤ x) :
    (23 / 10 : ℝ) < Real.log (Real.log x) := by
  have hlog : 14 < Real.log x := by
    have h := Real.log_lt_log (show 0 < (2 : ℝ) ^ 21 by positivity)
      (show (2 : ℝ) ^ 21 < x by linarith [show (2 : ℝ) ^ 21 < 3000000 by norm_num])
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have h14 : (23 / 10 : ℝ) < Real.log 14 := by
    have h := Real.log_lt_log (show 0 < (2 : ℝ) ^ 7 by positivity)
      (show (2 : ℝ) ^ 7 < (14 : ℝ) ^ 2 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  exact h14.trans (Real.log_lt_log (by norm_num) hlog)

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_3_R1.H2 := by
  intro h1 h2 n hn
  have hnR : (3000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
  by_cases hfinite : n ≤ 729000000000000
  · have hbound : (OeisA212496.a n : ℝ) ≤ (23 / 10 : ℝ) * Real.sqrt (n : ℝ) := by
      by_cases ha : 0 ≤ OeisA212496.a n
      · have hsq : 100 * (OeisA212496.a n : ℝ) ^ 2 ≤ 529 * (n : ℝ) := by
          exact_mod_cast h1 n hn hfinite ha
        have ht : ((23 / 10 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (529 / 100 : ℝ) * n := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          norm_num
        exact (sq_le_sq₀ (by exact_mod_cast ha) (by positivity)).mp (by nlinarith)
      · have haR : (OeisA212496.a n : ℝ) ≤ 0 := by
          exact_mod_cast (le_of_lt (lt_of_not_ge ha))
        exact haR.trans (by positivity)
    calc
      (OeisA212496.a n : ℝ) ≤ (23 / 10 : ℝ) * Real.sqrt (n : ℝ) := hbound
      _ < Real.log (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_right (log_log_lower hnR) hsqrt
      _ = _ := mul_comm _ _
  · let k := Nat.sqrt n
    let s := k / 4 + 1
    let j := (n - k ^ 2) / s
    let m := k ^ 2 + j * s
    have hk : 27000000 ≤ k := Nat.le_sqrt'.2 (by
      change 729000000000000 ≤ n
      omega)
    have hk2 : k ^ 2 ≤ n := Nat.sqrt_le' n
    have hn2 : n ≤ k ^ 2 + 2 * k := by
      simpa only [pow_two, two_mul, Nat.add_assoc] using Nat.sqrt_le_add n
    have hs : 0 < s := by dsimp [s]; omega
    have hrem : n - k ^ 2 = (n - k ^ 2) % s + j * s := by
      simpa only [j, Nat.mul_comm s] using (Nat.mod_add_div (n - k ^ 2) s).symm
    have hj : j * s ≤ 2 * k := by omega
    have hmn : m ≤ n := by dsimp [m]; omega
    have hgap : n - m ≤ k / 4 := by
      have hr : (n - k ^ 2) % s ≤ k / 4 :=
        Nat.le_of_lt_succ (Nat.mod_lt (n - k ^ 2) hs)
      dsimp only [m]
      omega
    have hksqrt : (k : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le (by
        exact_mod_cast (show k ^ 2 ≤ m by dsimp [m]; omega))
    have hgapR : ((n - m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) / 4 := by
      have h4 : 4 * (n - m) ≤ k := by omega
      have h4R : 4 * ((n - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4
      linarith
    have hmR : (3000000 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 3000000 ≤ m by
        have h := Nat.pow_le_pow_left hk 2
        change 729000000000000 ≤ k ^ 2 at h
        dsimp [m]
        omega)
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hgrowth :
        Real.sqrt (m : ℝ) * Real.log (Real.log (m : ℝ)) ≤
          Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      apply mul_le_mul (Real.sqrt_le_sqrt hmnR)
      · exact Real.log_le_log hlog (Real.log_le_log (by linarith) hmnR)
      · have := log_log_lower hmR
        linarith
      · exact Real.sqrt_nonneg _
    have hsample :
        (OeisA212496.a m : ℝ) <
          Real.sqrt (m : ℝ) * (Real.log (Real.log (m : ℝ)) - 1 / 4) :=
      h2 k j hk hj
    calc
      (OeisA212496.a n : ℝ) ≤ (OeisA212496.a m : ℝ) + ((n - m : ℕ) : ℝ) :=
        a_le_add_gap hmn
      _ < Real.sqrt (m : ℝ) * Real.log (Real.log (m : ℝ)) := by
        rw [mul_sub] at hsample
        linarith
      _ ≤ _ := hgrowth

end OMA.R_OeisA212496_conjecture_3_R1_H2_R1
