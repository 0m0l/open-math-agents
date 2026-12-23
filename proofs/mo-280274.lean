import OMAStatements.S_mo_280274
import Mathlib
open OMA.S_mo_280274 Filter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280274.main) := by
  intro h
  have := h (0, 1)
  simp only [norm_zero] at this
  refine (zero_lt_one' ℝ).not_ge (this ▸ le_csInf ⟨_, 1, fun _ => ⟨fun n => if n = 1 then 1 else 0, tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun n hn => by simp [hn.ne'])⟩, fun _ => 1, by simp, by simp, rfl⟩ ?_)
  rintro r ⟨n, a, b, -, hl, rfl⟩
  rw [← norm_one (α := K), ← show _ = (1 : K) from hl]
  have k (j) := Finset.le_sup' (fun j : Option (Fin n) => j.elim 0 fun i => gauss (a i) * ‖b i‖) (Finset.mem_univ j)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (k none) fun i _ => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_ciSup (a i).2.norm.bddAbove_range 1) (norm_nonneg _)).trans (k (some i))
