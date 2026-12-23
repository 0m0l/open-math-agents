import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R2_H3_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R2_H3_R1.H2 := by
  classical
  intro k N p hk3 _ hNp S hS hfree
  have : NeZero p := ⟨by omega⟩
  rintro ⟨a, d, hd, hall⟩
  choose! x hx using fun i (hi : i < k) => mem_image.1 (hall i hi)
  have hb : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => mem_Icc.1 (hS (hx i hi).1)
  have hc : ∀ i, i + 1 < k → (((x (i + 1) : ℤ) - x i : ℤ) : ZMod p) = d := fun i hi => by
    push_cast
    rw [(hx _ hi).2, (hx _ (by omega)).2]
    push_cast
    ring
  have h0 : (((x 1 : ℤ) - x 0 : ℤ) : ZMod p) = d := hc 0 (by omega)
  have hs : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - x i = (x 1 : ℤ) - x 0 := fun i hi => by
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 ((hc i hi).trans h0.symm)
    have := hb (i + 1) hi; have := hb i (by omega); have := hb 1 (by omega); have := hb 0 (by omega)
    have := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have hlin : ∀ i, i < k → (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := hs i hi
      have := ih (by omega)
      push_cast
      linarith
  have hδ0 : (x 1 : ℤ) - x 0 ≠ 0 := fun h => hd (by rw [← h0, h]; simp)
  apply hfree
  rcases lt_or_gt_of_ne hδ0 with hn | hp
  · refine ⟨x (k - 1), ((x 0 : ℤ) - x 1).toNat, by omega, fun i hi => ?_⟩
    have h1 := hlin (k - 1) (by omega)
    have h2 := hlin (k - 1 - i) (by omega)
    have h3 : (((x 0 : ℤ) - x 1).toNat : ℤ) = x 0 - x 1 := Int.toNat_of_nonneg (by omega)
    have e : x (k - 1) + i * ((x 0 : ℤ) - x 1).toNat = x (k - 1 - i) := by
      zify
      rw [h3]
      rw [show ((k - 1 : ℕ) : ℤ) = k - 1 by omega] at h1
      rw [show ((k - 1 - i : ℕ) : ℤ) = k - 1 - i by omega] at h2
      linear_combination h1 - h2
    rw [e]
    exact (hx _ (by omega)).1
  · refine ⟨x 0, ((x 1 : ℤ) - x 0).toNat, by omega, fun i hi => ?_⟩
    have e : x 0 + i * ((x 1 : ℤ) - x 0).toNat = x i := by
      zify
      rw [Int.toNat_of_nonneg (by omega), hlin i hi]
    rw [e]
    exact (hx i hi).1
