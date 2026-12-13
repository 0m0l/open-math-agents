import OMAStatements.S_mo_280274
import Mathlib
open OMA.S_mo_280274 Filter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280274.main) := by
  intro h
  have h0 := h (0,1)
  simp only [norm_zero] at h0
  have hl : 1 ≤ projective (0,1) := by
    unfold projective
    apply le_csInf
    · let a : Disc := ⟨fun n => if n = 1 then 1 else 0, by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_gt_atTop 1] with n hn
          simp [ne_of_gt hn]⟩
      refine ⟨_, 1, fun _ => a, fun _ => 1, ?_, ?_, rfl⟩ <;> simp [a]
    · rintro r ⟨n,a,b,hc,hl,rfl⟩
      let g := fun j : Option (Fin n) => j.elim (0 : ℝ) (fun i => gauss (a i) * ‖b i‖)
      have hh := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ)
        (f := fun i => (a i).val 1 * b i) (Finset.le_sup' (f := g) (Finset.mem_univ none)) fun i _ => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (le_ciSup (a i).2.norm.bddAbove_range 1) (norm_nonneg _)).trans
            (Finset.le_sup' (f := g) (Finset.mem_univ (some i)))
      simpa only [hl, norm_one] using hh
  linarith
