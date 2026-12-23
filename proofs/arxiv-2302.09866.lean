import OMAStatements.S_arxiv_2302_09866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hX a b hab
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hX hab
  have e : ((‖b - a‖₊ / 2) ^ 2 : NNReal) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    apply NNReal.eq
    push_cast
    rw [div_pow, Real.norm_eq_abs, sq_abs]
    norm_num
    rfl
  rw [e] at h
  exact h
