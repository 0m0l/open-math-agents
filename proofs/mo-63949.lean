import OMAStatements.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hpx
  have hloc : ∀ z, p < z → deriv (fun z : ℝ => |z - p|) z = 1 := by
    intro z hz
    have h : (fun z : ℝ => |z - p|) =ᶠ[nhds z] (fun z => z - p) := by
      filter_upwards [lt_mem_nhds hz] with w hw
      rw [abs_of_pos (by linarith)]
    rw [h.deriv_eq]
    simp
  refine ⟨hloc x hpx, ?_⟩
  have h2 : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds hpx] with w hw
    exact hloc w hw
  rw [h2.deriv_eq]
  simp
