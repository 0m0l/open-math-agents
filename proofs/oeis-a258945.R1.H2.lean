import OMAReductions.R_oeis_a258945_R1
import Mathlib

-- READY step oeis-a258945.R1.H2 | PR 113106 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a258945
open OMA.S_oeis_a258945

open Real

lemma e1 (k : ℕ) : (fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) (2 * k) = (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
  show (-1 : ℝ) ^ (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2 = _
  rw [pow_mul, neg_one_sq, one_pow]

lemma e2 (k : ℕ) : (fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) (2 * k + 1) = -((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  show (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = _
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]

lemma kk (k : ℕ) : (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 = 1 / 4 * (1 / (k : ℝ) ^ 2) := by
  push_cast; rw [mul_pow]; field_simp; norm_num

lemma zsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable

lemma even_hs : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
  have h := hasSum_zeta_two.mul_left (1 / 4)
  have key : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) = fun i : ℕ => 1 / 4 * (1 / (i : ℝ) ^ 2) := by
    funext k; exact kk k
  rw [key, show π ^ 2 / 24 = 1 / 4 * (π ^ 2 / 6) by ring]; exact h

lemma odd_sm : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  have hi : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp at h; omega
  exact zsum.comp_injective hi

lemma odd_hs : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have h := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) even_hs.summable odd_sm
  rw [even_hs.tsum_eq, hasSum_zeta_two.tsum_eq] at h
  have h2 := odd_sm.hasSum
  rwa [show (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = π ^ 2 / 8 by linarith] at h2
lemma g_hs : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) (-(π ^ 2 / 12)) := by
  have he : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have key : (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) = fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
      funext k; exact e1 k
    rw [key]; exact even_hs
  have ho : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (-(π ^ 2 / 8)) := by
    have key : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = fun k : ℕ => -((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
      funext k; exact e2 k
    rw [key]; exact odd_hs.neg
  have h := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) he ho
  rwa [show π ^ 2 / 24 + -(π ^ 2 / 8) = -(π ^ 2 / 12) by ring] at h

lemma f_hs : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (-(π ^ 2 / 12)) := by
  have h := (hasSum_nat_add_iff' 1).mpr g_hs
  simpa using h

lemma f_norm : Summable (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖) := by
  have : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr zsum
  have key : (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖) = fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    funext n; rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]; push_cast; ring
  rw [key]; exact this

theorem X : (1 / 10 : ℝ) * ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)) / ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2) = π ^ 4 / 1440 := by
  have h := tsum_mul_tsum_of_summable_norm f_norm f_norm
  rw [f_hs.tsum_eq] at h
  have e : (fun p : ℕ × ℕ => (-1 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)) / ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2))
      = fun z : ℕ × ℕ => (-1 : ℝ) ^ (z.1 + 1) / ((z.1 : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ (z.2 + 1) / ((z.2 : ℝ) + 1) ^ 2) := by
    funext z; rw [pow_add, mul_pow, mul_div_mul_comm]
  rw [e, ← h]; ring

theorem H2 : OMA.R_oeis_a258945_R1.H2 := by
  show doubleSum = π ^ 4 / 1440
  unfold doubleSum
  exact X

end LB5a258945

theorem OMA.solution : OMA.R_oeis_a258945_R1.H2 := LB5a258945.H2
