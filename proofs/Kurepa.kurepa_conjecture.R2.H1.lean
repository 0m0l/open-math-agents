import OMAReductions.R_Kurepa_kurepa_conjecture_R2

/-! Two-term alternating remainder bounds for the derangement approximation `D_m ≈ m!/e`. -/

open Finset Filter Topology

namespace KurepaH1

/-- `D_n / n!` is the partial sum of the exponential series at `-1`. -/
theorem der_div (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k.factorial := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h_le]
  push_cast [Nat.factorial_dvd_factorial h_le]
  field_simp

/-- The exponential series at `-1`. -/
theorem hasSum_exp_neg_one :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / k.factorial) (Real.exp (-1)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)

end KurepaH1

/-- For even `m`, `D_m - m!/e = ∑_j (-1)^j m!/(m+1+j)!` is an alternating series with decreasing
terms `f j`, so it lies strictly between `f 0 - f 1 = 1/(m+2)` and `f 0 = 1/(m+1)`. -/
theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2.H1 := by
  intro m hm hev
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set f : ℕ → ℝ := fun j => (m.factorial : ℝ) / ((m + 1 + j).factorial : ℝ) with hf
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfpos : ∀ j, 0 < f j := fun j => by
    simp only [hf]
    positivity
  have hstep : ∀ j, f (j + 1) = f j / ((m : ℝ) + 2 + j) := by
    intro j
    simp only [hf]
    rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro j
    rw [hstep j]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact div_le_self (hfpos j).le (by linarith)
  have hT : HasSum (fun j => (-1 : ℝ) ^ j * f j)
      ((numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1)) := by
    have htail := (hasSum_nat_add_iff' (m + 1)).mpr KurepaH1.hasSum_exp_neg_one
    have h2 := htail.mul_left (-(m.factorial : ℝ))
    have hD : (numDerangements m : ℝ) =
        (m.factorial : ℝ) * ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k / k.factorial := by
      rw [← KurepaH1.der_div m]
      field_simp
    have hfun : (fun j => (-1 : ℝ) ^ j * f j) = fun i =>
        -(m.factorial : ℝ) * ((-1 : ℝ) ^ (i + (m + 1)) / ((i + (m + 1)).factorial : ℝ)) := by
      funext j
      have hpow : (-1 : ℝ) ^ (j + (m + 1)) = -(-1) ^ j := by
        rw [pow_add, pow_succ, hev.neg_one_pow]
        ring
      simp only [hf]
      rw [hpow, show m + 1 + j = j + (m + 1) by ring]
      ring
    have hval : (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) =
        -(m.factorial : ℝ) * (Real.exp (-1) -
          ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ)) := by
      rw [hD]
      ring
    rw [hfun, hval]
    exact h2
  set T := (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) with hTdef
  have hlim := hT.tendsto_sum_nat
  have hup := hanti.tendsto_le_alternating_series hlim 1
  have hlo := hanti.alternating_series_le_tendsto hlim 2
  norm_num [Finset.sum_range_succ] at hup hlo
  have h0 : f 0 = 1 / ((m : ℝ) + 1) := by
    simp only [hf]
    rw [show m + 1 + 0 = m + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  norm_num at h1 h2 h3
  have f1pos := hfpos 1
  have f2pos := hfpos 2
  have h21 : f 2 < f 1 := by
    rw [h2]
    exact div_lt_self f1pos (by linarith)
  have h32 : f 3 < f 2 := by
    rw [h3]
    exact div_lt_self f2pos (by linarith)
  have hdiff : f 0 - f 1 = 1 / ((m : ℝ) + 2) := by
    rw [h1, h0]
    field_simp
    ring
  constructor
  · linarith
  · linarith
