import OMAStatements.S_arxiv_2404_07013
import Mathlib

theorem OMA.aux (a T t s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (a ≤ 1 → |t ^ a - s ^ a| ≤ |t - s| ^ a) ∧
    (1 < a → |t ^ a - s ^ a| ≤ a * T ^ (a - 1) * |t - s|) := by
  have hle : s ^ a ≤ t ^ a := Real.rpow_le_rpow hs hst ha.le
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hst)]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := Real.rpow_add_le_add_rpow hs (sub_nonneg.mpr hst) ha.le h1
    rw [add_sub_cancel] at this
    linarith
  · have hT : 0 ≤ T := le_trans (le_trans hs hst) htT
    have key := (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le
      (f := fun x => x ^ a) (C := a * T ^ (a - 1))
      (by
        apply ContinuousOn.rpow_const continuousOn_id
        intro x _; right; exact ha.le)
      (by
        intro x hx
        rw [interior_Icc] at hx
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx.1))).differentiableAt.differentiableWithinAt)
      (by
        intro x hx
        rw [interior_Icc] at hx
        rw [(Real.hasDerivAt_rpow_const (p := a) (Or.inl (ne_of_gt hx.1))).deriv]
        apply mul_le_mul_of_nonneg_left _ ha.le
        exact Real.rpow_le_rpow hx.1.le hx.2.le (by linarith))
      s ⟨hs, le_trans hst htT⟩ t ⟨le_trans hs hst, htT⟩ hst
    simpa using key

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  have ha : 0 < 2 * H := by linarith
  rcases le_total s t with h | h
  · obtain ⟨h1, h2⟩ := OMA.aux (2 * H) T t s ha hs.1 h ht.2
    exact ⟨fun hh => h1 (by linarith), fun hh => h2 (by linarith)⟩
  · obtain ⟨h1, h2⟩ := OMA.aux (2 * H) T s t ha ht.1 h hs.2
    rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t]
    exact ⟨fun hh => h1 (by linarith), fun hh => h2 (by linarith)⟩
