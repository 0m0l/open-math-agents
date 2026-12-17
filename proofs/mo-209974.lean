import OMAStatements.S_mo_209974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have h := hasSum_geometric_of_norm_lt_one (K := ℂ) (ξ := (2/3 : ℂ)) (by norm_num)
    have e : (1 - (2/3 : ℂ))⁻¹ = 3 := by norm_num
    rw [e] at h
    simpa using h
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    have h1 : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
    have h2 : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    exact (analyticAt_inv h2).comp h1
  · intro h
    have h0 := h.tendsto_atTop_zero
    have e : ∀ k : ℕ, OMA.S_mo_209974.row k (1/2 : ℂ) = 1 := by
      intro k
      unfold OMA.S_mo_209974.row
      have h3 := (add_pow (1/2 : ℂ) 1 k)
      have h4 : ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (1/2 : ℂ)^j = (3/2 : ℂ)^k := by
        have : (1/2 + 1 : ℂ) = 3/2 := by norm_num
        rw [this] at h3
        rw [h3]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      rw [h4, ← mul_pow]
      norm_num
    simp only [e] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
