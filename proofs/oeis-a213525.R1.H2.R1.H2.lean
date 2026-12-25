import OMAReductions.R_oeis_a213525_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A213525, statement by Sudharsan Rajendiran.
-- Parent reduction by @thatoneguy006 (#125799).

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1.H2 := by
  intro n u v w hu eq small
  -- The three linear forms have absolute value at most twice the square root of the norm.
  have bound (t : ℤ) (ht : t^2 ≤ u^2) : -u ≤ t ∧ t ≤ u := by
    constructor <;> by_contra! h <;> nlinarith
  have b₁ := bound (2*v+w) (by nlinarith only [small, sq_nonneg w])
  have b₂ := bound (v-w) (by nlinarith only [small, sq_nonneg (v+w)])
  have b₃ := bound (v+2*w) (by nlinarith only [small, sq_nonneg v])
  -- At least one sign gives the necessary divisibility by three.
  have h : (3:ℤ) ∣ (u-v-2*w)*(u+v+2*w) := by
    refine ⟨2*(n:ℤ)+5*u-2*u^2-5*v^2-6*v*w-6*w^2, ?_⟩
    nlinarith only [eq]
  have prime : Prime (3 : ℤ) := by norm_num
  rcases prime.dvd_or_dvd h with h | h
  · exact Or.inl ⟨h, by omega, by omega, by omega⟩
  · exact Or.inr ⟨h, by omega, by omega, by omega⟩
