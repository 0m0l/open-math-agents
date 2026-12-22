import OMAReductions.R_oeis_a326409_R1
import Mathlib

-- Credit: Sudharsan Rajendiran (OEIS A326409), @stjordanis (reduction #312028).
-- Source: https://oeis.org/A326409
-- Above 16 the four roots are distinct. The linear terms cancel in the ratio.
open Filter Topology Finset

private def hits (p : ℕ) := (range p).filter (fun t =>
  p ∣ (16 * t + 3) * (16 * t + 9) * (16 * t + 13) * (16 * t + 15))

private lemma fourHits (p : ℕ) (hp : p.Prime) (h : 16 < p) : (hits p).card = 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (16 : ZMod p) ≠ 0 := by
    have H := (ZMod.natCast_eq_zero_iff 16 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) h)
    simpa using H
  let r := fun d : ℕ => (-(d : ZMod p) / 16).val
  have root (t d : ℕ) (ht : t < p) : p ∣ 16 * t + d ↔ t = r d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      add_eq_zero_iff_eq_neg, mul_comm, ← eq_div_iff nz]
    constructor
    · intro he
      simpa [ZMod.val_natCast_of_lt ht, r] using congrArg ZMod.val he
    · intro he
      rw [he]
      exact ZMod.natCast_zmod_val _
  let D : Finset ℕ := {3,9,13,15}
  have eq : hits p = D.image r := by
    ext t
    rw [hits, mem_filter, mem_range]
    by_cases ht : t < p
    · simp only [ht, true_and, hp.dvd_mul, root t _ ht]
      simp only [D, image_insert, image_singleton, mem_insert, mem_singleton]
      tauto
    · simp only [ht, false_and, mem_image, false_iff]
      rintro ⟨d, _, rfl⟩
      exact ht (ZMod.val_lt _)
  have small (d : ℕ) (hd : d ∈ D) : d < p := by
    simp only [D, mem_insert, mem_singleton] at hd
    omega
  rw [eq, card_image_of_injOn]
  · decide
  · intro a ha b hb he
    have hh : -(a : ZMod p) / 16 = -(b : ZMod p) / 16 := ZMod.val_injective p he
    have e : (a : ZMod p) = b := neg_injective ((div_left_inj' nz).mp hh)
    simpa [ZMod.val_natCast_of_lt (small a ha), ZMod.val_natCast_of_lt (small b hb)]
      using congrArg ZMod.val e

private noncomputable def factor (p : ℕ) : ℝ :=
  if p.Prime then (1 - ((hits p).card : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ 4 else 1

private lemma positiveFactor (p : ℕ) : 0 < factor p := by
  unfold factor
  split_ifs with hp
  · have hc : (hits p).card < p := by
      by_cases h : 16 < p
      · rw [fourHits p hp h]; omega
      · exact (show ∀ k ∈ range 17, k.Prime → (hits k).card < k by decide)
          p (mem_range.mpr (by omega)) hp
    have pn : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have ps : (0 : ℝ) < p := by linarith
    have hu : (hits p).card / (p : ℝ) < 1 := (div_lt_one ps).mpr (by exact_mod_cast hc)
    exact div_pos (sub_pos.mpr hu) (pow_pos (sub_pos.mpr ((div_lt_one ps).mpr pn)) _)
  · exact one_pos

private lemma ratioBound (x : ℝ) (hx : 16 < x) :
    |(1 - 4 / x) / (1 - 1 / x) ^ 4 - 1| ≤ 10 * (1 / x ^ 2) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have e : (1 - 4 / x) / (1 - 1 / x) ^ 4 - 1 =
      -((6 * x ^ 2 - 4 * x + 1) / (x - 1) ^ 4) := by
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (div_nonneg (by nlinarith) (by positivity)), ← mul_div_assoc,
    mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < x - 16 := by linarith
  nlinarith only [sq_nonneg (x - 16), h, pow_pos h 3, pow_pos h 4]

theorem OMA.solution : OMA.R_oeis_a326409_R1.H1 := by
  have hs : Summable (fun n : ℕ => factor n - 1) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 10) ?_
    filter_upwards [eventually_gt_atTop 16] with n hn
    rw [Real.norm_eq_abs]
    by_cases hp : n.Prime
    · simp only [factor, if_pos hp, fourHits n hp hn, Nat.cast_ofNat]
      exact ratioBound n (by exact_mod_cast hn)
    · simp only [factor, if_neg hp, sub_self, abs_zero]
      positivity
  have logs : Summable (fun n : ℕ => Real.log (factor n)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using Real.summable_log_one_add_of_summable hs
  refine ⟨Real.exp (∑' n, Real.log (factor n)), Real.exp_pos _, ?_⟩
  have pr := Real.hasProd_of_hasSum_log positiveFactor logs.hasSum
  simpa only [Function.comp_def, prod_filter, factor, hits] using
    pr.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
