import OMAStatements.S_mo_448418
import Mathlib

/-!
Split the integral over [kδ, c] into the cells [u i, u (i+1)], i ∈ [k, n).
On a nonempty cell, x lies in [iδ, iδ + δ] ∩ [0, a], so |f x - f 0| is at most
M + |f 0| and, by telescoping along the mesh points, at most the cumulative variation.
Each cell integral is then bounded by its length times the minimum of the two bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hcn M u
  have hu : ∀ i : ℕ, u i = min c ((i : ℝ) * δ) := fun i => rfl
  have hbddM : BddAbove ((fun x => |f x|) '' Set.Icc 0 a) :=
    (isCompact_Icc.image (continuous_abs.comp hf)).bddAbove
  have hvar : ∀ t y, y ∈ Set.Icc t (t + δ) →
      |f t - f y| ≤ OMA.S_mo_448418.variation f t δ := by
    intro t y hy
    exact le_csSup ((isCompact_Icc.image (continuous_abs.comp
      (continuous_const.sub hf))).bddAbove) ⟨y, hy, rfl⟩
  have hchain : ∀ i : ℕ, |f ((i : ℝ) * δ) - f 0| ≤
      ∑ j ∈ Finset.range i, OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h1 := hvar ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ)
        ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
      have h2 := abs_sub_le (f (((i + 1 : ℕ) : ℝ) * δ)) (f ((i : ℝ) * δ)) (f 0)
      have h3 := abs_sub_comm (f ((i : ℝ) * δ)) (f (((i + 1 : ℕ) : ℝ) * δ))
      linarith
  have hpt : ∀ i : ℕ, ∀ x, (i : ℝ) * δ ≤ x → x ≤ (i : ℝ) * δ + δ →
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1),
        OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ := by
    intro i x h1 h2
    rw [Finset.sum_range_succ]
    have h3 := hvar ((i : ℝ) * δ) x ⟨h1, h2⟩
    have h4 := hchain i
    have h5 := abs_sub_le (f x) (f ((i : ℝ) * δ)) (f 0)
    have h6 := abs_sub_comm (f x) (f ((i : ℝ) * δ))
    linarith
  have hcell : ∀ i ∈ Finset.Ico k n, |∫ x in u i..u (i + 1), f x - f 0| ≤
      (u (i + 1) - u i) * min (M + |f 0|) (∑ j ∈ Finset.range (i + 1),
        OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ) := by
    intro i _
    have hmono : u i ≤ u (i + 1) := by
      rw [hu, hu]
      push_cast
      exact min_le_min_left c (by nlinarith)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u i) (b := u (i + 1))
      (C := min (M + |f 0|) (∑ j ∈ Finset.range (i + 1),
        OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ)) (f := fun x => f x - f 0) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 hmono), mul_comm] at h
      exact h
    · intro x hx
      rw [Set.uIoc_of_le hmono] at hx
      obtain ⟨hx1, hx2⟩ := hx
      rw [hu] at hx1 hx2
      have hxc : x ≤ c := le_trans hx2 (min_le_left _ _)
      have hxi : x ≤ ((i + 1 : ℕ) : ℝ) * δ := le_trans hx2 (min_le_right _ _)
      have hix : (i : ℝ) * δ < x := by
        rcases min_lt_iff.1 hx1 with h | h
        · linarith
        · exact h
      have hi0 : (0 : ℝ) ≤ (i : ℝ) * δ := by positivity
      have h0 : 0 ≤ x := by linarith
      rw [Real.norm_eq_abs]
      refine le_min ?_ (hpt i x hix.le (by push_cast at hxi; nlinarith))
      have hM : |f x| ≤ M := le_csSup hbddM ⟨x, ⟨h0, le_trans hxc hca⟩, rfl⟩
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (f x), le_abs_self (f x), neg_abs_le (f 0),
        le_abs_self (f 0)]
  have hint : ∀ i ∈ Set.Ico k n, IntervalIntegrable (fun x => f x - f 0)
      MeasureTheory.volume (u i) (u (i + 1)) :=
    fun i _ => (hf.sub continuous_const).intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico hkn hint
  have huk : u k = (k : ℝ) * δ := by
    rw [hu]
    exact min_eq_right hkc
  have hun : u n = c := by
    rw [hu]
    exact min_eq_left hcn
  rw [huk, hun] at hsum
  rw [← hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
