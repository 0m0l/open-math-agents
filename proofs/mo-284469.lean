import OMAStatements.S_mo_284469

open OMA.S_mo_284469

namespace OMA.P_mo_284469

lemma key (n : ℕ) (t : ℝ) : (halfFrame t)⁻¹ * mode n t = base t ^ n := by
  unfold halfFrame mode base
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  ring

end OMA.P_mo_284469

theorem OMA.solution : type_of% @OMA.S_mo_284469.main := by
  intro f _ ⟨s, a, hf⟩
  refine ⟨fun z => ∑ n ∈ s, a n * z ^ n, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact Differentiable.differentiableOn (by fun_prop)
  · intro t
    simp only [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← OMA.P_mo_284469.key n t]
    ring
