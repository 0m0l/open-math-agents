import OMAStatements.S_mo_356319

open Filter Set OMA.S_mo_356319
open scoped Topology

namespace NetworkEnvelopes

theorem envelope (κ l u x : ℝ)
    (hκ : 0 ≤ κ) (hl : l ≤ x) (hu : x ≤ u) :
    midTangent κ l u x ≤ headLoss κ x ∧
      headLoss κ x ≤ chord κ l u x ∧
      chord κ l u x - midTangent κ l u x = κ * (u - l) ^ 2 / 4 := by
  have hTan : headLoss κ x - midTangent κ l u x =
      κ * (x - (l + u) / 2) ^ 2 := by
    unfold headLoss midTangent
    ring
  have hChord : chord κ l u x - headLoss κ x =
      κ * (x - l) * (u - x) := by
    unfold chord headLoss
    ring
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonneg.mp
    rw [hTan]
    positivity
  · apply sub_nonneg.mp
    rw [hChord]
    exact mul_nonneg (mul_nonneg hκ (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)
  · unfold chord midTangent
    ring

theorem band_residual (κ l u x y : ℝ)
    (hκ : 0 ≤ κ) (hl : l ≤ x) (hu : x ≤ u)
    (htan : midTangent κ l u x ≤ y) (hchord : y ≤ chord κ l u x) :
    |y - headLoss κ x| ≤ κ * (u - l) ^ 2 / 4 := by
  obtain ⟨h1, h2, h3⟩ := envelope κ l u x hκ hl hu
  rw [← h3, abs_le]
  constructor <;> linarith

theorem certified_gap {X : Type*} (C R : Set X) (hCR : C ⊆ R)
    (f fR : X → ℝ) (hObj : ∀ x ∈ C, fR x ≤ f x)
    (L : ℝ) (hLower : ∀ x ∈ R, L ≤ fR x)
    (xh : X) (hh : xh ∈ C) :
    L ≤ f xh ∧ ∀ x ∈ C, L ≤ f x ∧ f xh - f x ≤ f xh - L := by
  refine ⟨(hLower xh (hCR hh)).trans (hObj xh hh), ?_⟩
  intro x hx
  have h := (hLower x (hCR hx)).trans (hObj x hx)
  exact ⟨h, sub_le_sub_left h _⟩

theorem objective_regret {X : Type*} (C : Set X) (f app : X → ℝ)
    (δ : ℝ) (hClose : ∀ x ∈ C, |app x - f x| ≤ δ)
    (y : X) (hy : y ∈ C) (hOpt : ∀ x ∈ C, app y ≤ app x) :
    ∀ x ∈ C, f y - f x ≤ 2 * δ := by
  intro x hx
  have hx' := (abs_le.mp (hClose x hx)).2
  have hy' := (abs_le.mp (hClose y hy)).1
  have hp := hOpt x hx
  linarith

theorem interpolation_can_destroy_feasibility (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ^ 2 < ε ∧
      (∃ x : ℝ, x = d ∧ headLoss 1 x = d ^ 2) ∧
      ¬ ∃ x : ℝ, x = d ∧ chord 1 0 (2 * d) x = d ^ 2 := by
  let d : ℝ := min 1 (ε / 2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ ε / 2 := min_le_right _ _
  have hdSq : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  refine ⟨d, hd, by linarith, ⟨d, rfl, by simp [headLoss]⟩, ?_⟩
  rintro ⟨x, rfl, hx⟩
  simp [chord] at hx
  nlinarith [sq_pos_of_pos hd]

theorem compact_limit {X : Type*} [MetricSpace X] (D : Set X) (hD : IsCompact D)
    (paths : ℕ → X) (hPaths : ∀ n, paths n ∈ D)
    (res f : X → ℝ) (hRes : Continuous res) (hF : Continuous f)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hErr : ∀ n, |res (paths n)| ≤ ε n)
    (v : ℝ) (hv : ∀ n, f (paths n) ≤ v) :
    ∃ z ∈ D, res z = 0 ∧ f z ≤ v := by
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hD.isSeqCompact hPaths
  have hr : Tendsto (fun n => |res (paths (φ n))|) atTop (𝓝 |res z|) :=
    hRes.continuousAt.tendsto.comp hconv |>.abs
  have hτ := hε.comp hφ.tendsto_atTop
  have hZero : |res z| ≤ 0 := le_of_tendsto_of_tendsto' hr hτ (fun i => hErr (φ i))
  have hf : Tendsto (fun n => f (paths (φ n))) atTop (𝓝 (f z)) :=
    hF.continuousAt.tendsto.comp hconv
  have hf' : f z ≤ v :=
    le_of_tendsto_of_tendsto' hf tendsto_const_nhds (fun i => hv (φ i))
  exact ⟨z, hz, abs_eq_zero.mp (le_antisymm hZero (abs_nonneg _)), hf'⟩


end NetworkEnvelopes

open NetworkEnvelopes

theorem OMA.solution : type_of% @OMA.S_mo_356319.main := by
  refine ⟨envelope, band_residual, ?_, ?_, interpolation_can_destroy_feasibility, ?_⟩
  · intro X C R hCR f fR hObj L hLower xh hh
    exact certified_gap C R hCR f fR hObj L hLower xh hh
  · intro X C f app δ hClose y hy hOpt
    exact objective_regret C f app δ hClose y hy hOpt
  · intro X _ D hD paths hPaths res f hRes hF ε hε hErr v hv
    exact compact_limit D hD paths hPaths res f hRes hF ε hε hErr v hv
