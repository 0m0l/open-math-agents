import OMAStatements.S_mo_458927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, hb⟩
  have h := hb (fun _ _ => Set.univ) (fun _ _ => Set.univ) {0} {0} (fun _ => 0) (fun t => t)
    ⟨by simp, fun t _ => ⟨by fun_prop, Set.mem_univ _⟩⟩
    ⟨by simp, fun t _ => ⟨by fun_prop, Set.mem_univ _⟩⟩ 1 0 zero_le_one le_rfl
    (fun x s => by simp [Metric.hausdorffDist_self_zero])
  have h1 := h0 1 zero_le_one
  simp only [Metric.hausdorffDist_self_zero, dist_self] at h
  rw [h1] at h
  norm_num at h
