import OMAStatements.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have h : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2) = 0 := by
    have : ∀ i, (u i - v i)^2 + (v i - w i)^2 + (u i - w i)^2 =
        3 * ((u i)^2 + (v i)^2 + (w i)^2) - (u i + v i + w i)^2 := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hu, hv, hw, hs]
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
  constructor <;> funext i <;> have := hz i (Finset.mem_univ i) <;> nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
