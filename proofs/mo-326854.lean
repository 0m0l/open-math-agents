import OMAStatements.S_mo_326854

open OMA.S_mo_326854
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_326854.main := by
  let f : ℝ → ℝ := fun t => if t < 0 then 1 else 0
  have hf : ∀ t : ℝ, 0 ≤ t → f t = 0 := by
    intro t ht
    simp [f, not_lt.mpr ht]
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t := by
    intro t ht
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hf s (le_of_lt hs)
  have hdf : ∀ t : ℝ, 0 < t → deriv f t = 0 := fun t ht => (hd t ht).deriv
  constructor
  · unfold IsClassicalSolution
    simp [φ, continuousOn_const, differentiableAt_const, deriv_const]
  · refine ⟨fun t _ => f t, ?_, -1, 0, ?_⟩
    · unfold IsClassicalSolution
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply continuousOn_const (c := (0 : ℝ)) |>.congr
        intro p hp
        exact hf p.1 hp.1
      · intro x
        exact hf 0 le_rfl
      · intro t ht x
        refine ⟨(hd t ht).differentiableAt, differentiableAt_const _, ?_⟩
        simpa only [deriv_const, deriv_const'] using (differentiableAt_const (𝕜 := ℝ) (c := (0 : ℝ)) (x := x))
      · apply continuousOn_const (c := (0 : ℝ)) |>.congr
        intro p hp
        exact hdf p.1 hp.1
      · simpa only [deriv_const, deriv_const'] using (continuousOn_const (c := (0 : ℝ)) :
          ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (Ioi 0 ×ˢ univ))
      · simpa only [deriv_const, deriv_const'] using (continuousOn_const (c := (0 : ℝ)) :
          ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (Ioi 0 ×ˢ univ))
      · intro t ht x
        simp [deriv_const, hdf t ht]
    · norm_num [f]
