import OMAReductions.R_mo_209664_R1
import Mathlib

open OMA.R_mo_209664_R1

/-- The two conjugates √3 + √2 and √3 − √2 are reciprocals with sum 2√3. -/
private theorem irrational_conjugate (sumMode : Bool) :
    Irrational (if sumMode then Real.sqrt 3 + Real.sqrt 2
      else Real.sqrt 3 - Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hprod : (q : ℝ) * (2 * Real.sqrt 3 - q) = 1 := by
    rw [hq]
    cases sumMode <;> simp <;> linear_combination h3 - h2
  have hinv : (q : ℝ)⁻¹ = 2 * Real.sqrt 3 - q :=
    inv_eq_of_mul_eq_one_right hprod
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using (by decide : Nat.Prime 3).irrational_sqrt
  apply hirr.ne_rat ((q + q⁻¹) / 2)
  push_cast
  linarith only [hinv]

theorem OMA.solution : OMA.R_mo_209664_R1.H1 := by
  intro n z hz
  obtain ⟨C, hC0, hC, hstep⟩ := agreement_tails
  obtain ⟨k, hk⟩ := agreement_prefix hstep n
  rw [hC0, hz] at hk
  have hCn : C n = ((z - k : ℤ) : ℝ) := by
    push_cast
    linarith only [hk]
  have hb : 0 ≤ z - k ∧ z - k ≤ 1 := by
    have h := hC n
    rw [hCn] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨mode, hmode⟩ : ∃ mode : Bool, (if mode then C n else 1 - C n) = 0 := by
    have hend : z - k = 0 ∨ z - k = 1 := by omega
    rcases hend with h0 | h1
    · exact ⟨true, by simp [hCn, h0]⟩
    · exact ⟨false, by simp [hCn, h1]⟩
  obtain ⟨D, T, u, hform, hT, hD, dstep, tstep, hshift⟩ := signed_tails C hC hstep mode
  have hTn : T n = 0 := (hform n).trans hmode
  have hDn : D n = 0 := by
    have h := tail_domination hT hD dstep tstep n
    simpa [hTn] using h
  obtain ⟨m, hm⟩ := hshift n
  rw [hDn, add_zero] at hm
  apply (irrational_conjugate mode).ne_rat ((m : ℚ) / 2 ^ n)
  push_cast
  apply (eq_div_iff (by positivity : (2 : ℝ) ^ n ≠ 0)).2
  rw [mul_comm]
  exact hm
