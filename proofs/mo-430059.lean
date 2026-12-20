import OMAStatements.S_mo_430059
open OMA.S_mo_430059

private def path (k t : ℝ) : Moore := ⟨(k*t^2,t^2),sq_nonneg _,fun h => by simp_all⟩

theorem OMA.solution : type_of% @OMA.S_mo_430059.main := by
 refine ⟨fun I _ => ?_, fun p h x => by simp [act, h], fun I J _ _ e p q h x => Fintype.sum_equiv e _ _ (by simp [h]),
   fun I J _ _ p q r hr x => by simp [act, Fintype.sum_sigma, Finset.sum_div, hr, div_mul_eq_div_div_swap], ?_⟩
 · exact continuous_finsetSum _ fun i _ => Continuous.div (by fun_prop) ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).snd fun a => (a.1.2.1 i).2.1.ne'
 · rintro ⟨m, hm, H⟩
   have c k : (m (path k 0, ⟨(0,1), by norm_num⟩)).val.1 = k := by
     simpa using congrFun (Continuous.ext_on (dense_compl_singleton 0) (by unfold path; fun_prop :
       Continuous fun t => (m (path k t, ⟨(0,1), by norm_num⟩)).val.1)
       (by fun_prop : Continuous fun t : ℝ => k * (t^2 + 1)) fun t ht => by
         rw [H _ _ (sq_pos_of_ne_zero ht) one_pos]; simp [path]; field_simp [show t ≠ 0 from ht]) 0
   have := c 1
   rw [show path 1 0 = path 0 0 by simp [path], c] at this
   simp at this
