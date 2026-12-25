import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_burdzy_twin_peaks_grid
open Filter Topology
open scoped Classical

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H3 := by
  classical
  intro n e g hg hdist ε hε
  let S := {f : Labeling n // HasTwoPeaks f}
  let A := {f : Labeling n // HasTwoPeaks f ∧ PeaksApart ε f}
  let inc : A → S := fun f => ⟨f.val, f.property.1⟩
  have hinj : Function.Injective inc := by
    intro f f' h
    exact Subtype.ext (congrArg (fun x : S => x.val) h)
  let w : S → ℝ := fun f => g f + g (e f)
  have hw (f : S) : 0 ≤ w f := add_nonneg (hg _) (hg _)
  have bound : (Nat.card A : ℝ) * ε ≤ 2 * ∑ f, g f := by
    calc
      (Nat.card A : ℝ) * ε = ∑ _ : A, ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ f : A, w (inc f) := by
        apply Finset.sum_le_sum
        intro f _
        obtain ⟨p, hp, q, hq, _, hfar⟩ := f.property.2
        exact hfar.le.trans (hdist (inc f) p hp q hq)
      _ = ∑ f ∈ Finset.univ.image inc, w f := (Finset.sum_image hinj.injOn).symm
      _ ≤ ∑ f : S, w f := Finset.sum_le_univ_sum_of_nonneg hw
      _ = 2 * ∑ f, g f := by
        simp only [w, Finset.sum_add_distrib, two_mul]
        exact congrArg ((∑ f, g f) + ·) (Equiv.sum_comp e g)
  -- Divide only by a nonnegative count, so this includes the empty sample space.
  change (Nat.card A : ℝ) / (Nat.card S : ℝ) ≤ (2 / ε) * ((∑ f, g f) / (Nat.card S : ℝ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hε).mpr bound
