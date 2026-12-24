import OMAStatements.S_mo_448418
import Mathlib

open Set
open scoped BigOperators
open OMA.S_mo_448418

lemma mo448418_var (f : ℝ → ℝ) (hf : Continuous f) (x δ y : ℝ) (hy : y ∈ Icc x (x + δ)) :
    |f y - f x| ≤ variation f x δ := by
  rw [abs_sub_comm]
  unfold variation
  have hc : Continuous (fun y => |f x - f y|) := (continuous_const.sub hf).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨y, hy, rfl⟩

lemma mo448418_mesh (f : ℝ → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    |f ((m : ℝ) * δ) - f 0| ≤ ∑ j ∈ Finset.range m, variation f ((j : ℝ) * δ) δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : |f (((m + 1 : ℕ) : ℝ) * δ) - f ((m : ℝ) * δ)|
        ≤ variation f ((m : ℝ) * δ) δ := by
      apply mo448418_var f hf
      have e : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
      rw [e]
      exact ⟨by linarith, le_refl _⟩
    have h2 := abs_sub_le (f (((m + 1 : ℕ) : ℝ) * δ)) (f ((m : ℝ) * δ)) (f 0)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hcn M u
  have huk : u k = (k : ℝ) * δ := min_eq_right hkc
  have hun : u n = c := min_eq_left hcn
  have hg : Continuous (fun x => f x - f 0) := hf.sub continuous_const
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun x => f x - f 0) (μ := MeasureTheory.volume) (a := u) hkn
    (fun i _ => hg.intervalIntegrable _ _)
  rw [huk, hun] at hsum
  rw [← hsum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  have hmono : u i ≤ u (i + 1) := by
    refine min_le_min (le_refl c) ?_
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact_mod_cast Nat.le_succ i
  have hb : ∀ x ∈ Set.uIoc (u i) (u (i + 1)),
      ‖f x - f 0‖ ≤ min (M + |f 0|)
        (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
    intro x hx
    rw [Set.uIoc_of_le hmono] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxc : x ≤ c := le_trans hx2 (min_le_left _ _)
    have hxi : x ≤ ((i + 1 : ℕ) : ℝ) * δ := le_trans hx2 (min_le_right _ _)
    have hui : u i = (i : ℝ) * δ := by
      refine min_eq_right ?_
      by_contra h
      have h' : u i = c := min_eq_left (le_of_lt (not_le.mp h))
      linarith
    rw [hui] at hx1
    have hi0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
    rw [Real.norm_eq_abs]
    refine le_min ?_ ?_
    · have hM : |f x| ≤ M := by
        have hc : Continuous (fun x => |f x|) := hf.abs
        exact le_csSup (isCompact_Icc.image hc).bddAbove
          ⟨x, ⟨by linarith, le_trans hxc hca⟩, rfl⟩
      have h3 := abs_sub (f x) (f 0)
      linarith
    · rw [Finset.sum_range_succ]
      have h1 : |f x - f ((i : ℝ) * δ)| ≤ variation f ((i : ℝ) * δ) δ := by
        apply mo448418_var f hf
        have e : ((i + 1 : ℕ) : ℝ) * δ = (i : ℝ) * δ + δ := by push_cast; ring
        exact ⟨hx1.le, by linarith⟩
      have h2 := mo448418_mesh f hf δ hδ i
      have h3 := abs_sub_le (f x) (f ((i : ℝ) * δ)) (f 0)
      linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmono)] at h
  rw [mul_comm]
  exact h
