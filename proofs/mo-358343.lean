import OMAStatements.S_mo_358343

-- Credit: @mjkang-estrella

namespace OMA.P_mo_358343

open OMA.S_mo_358343

variable {K : Type*} [Field K]

lemma segre_eq_iff {u v u' v' : Fin 2 → K} (h : segre u v = segre u' v') (k l : Fin 2) :
    u k * v l = u' k * v' l := by
  fin_cases k <;> fin_cases l <;> simp_all [segre]

theorem main' : type_of% @OMA.S_mo_358343.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; simp [quad, segre]; ring
  · intro x hx hq
    rw [quad] at hq
    obtain ⟨u, v, rfl⟩ : ∃ u v, x = segre u v := by
      by_cases h0 : x 0 = 0
      · simp [h0] at hq
        rcases hq with h | h <;> [use ![0, 1], ![x 2, x 3]; use ![x 1, x 3], ![0, 1]] <;>
          ext k <;> fin_cases k <;> simp [segre, *]
      · use ![x 0, x 2], ![1, x 1 / x 0]
        ext k; fin_cases k <;> simp [segre] <;> field_simp; linear_combination hq
    refine ⟨u, v, ?_, ?_, rfl⟩ <;> rintro rfl <;> simp [segre] at hx
  · intro u v u' v' hu hv h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    simp at hi hj
    have := segre_eq_iff h
    have h1 : u' i * v' j ≠ 0 := this i j ▸ mul_ne_zero hi hj
    refine ⟨u' i / u i, div_ne_zero (left_ne_zero_of_mul h1) hi, funext fun k => ?_,
      funext fun l => ?_⟩ <;> simp <;> field_simp
    · exact mul_right_cancel₀ (right_ne_zero_of_mul h1)
        (by linear_combination u k * this i j - u i * this k j)
    · linear_combination this i l
  · intro u hu v v' h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    exact funext fun l => mul_left_cancel₀ hi (segre_eq_iff h i l)
  · intro v hv u u' h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact funext fun k => mul_right_cancel₀ hj (segre_eq_iff h k j)
  · intro u u' hdet
    rw [eq_bot_iff]
    rintro _ ⟨⟨w, rfl⟩, w', h⟩
    simp [show w = 0 from funext fun l => (mul_eq_zero.1 (by
      linear_combination u' 0 * segre_eq_iff h 1 l - u' 1 * segre_eq_iff h 0 l)).resolve_left hdet]
  · intro v v' hdet
    rw [eq_bot_iff]
    rintro _ ⟨⟨w, rfl⟩, w', h⟩
    simp [show w = 0 from funext fun k => (mul_eq_zero.1 (by
      linear_combination v' 0 * segre_eq_iff h k 1 - v' 1 * segre_eq_iff h k 0)).resolve_left hdet]
  · intro u v hu hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    simp at hi
    refine ⟨?_, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨⟨v, rfl⟩, u, rfl⟩)⟩
    · simp [funext_iff, Fin.forall_fin_two] at hu hv
      simp [segre]
      tauto
    · rintro _ ⟨⟨w, rfl⟩, w', h⟩
      obtain rfl : w = (w' i / u i) • v := funext fun l => by
        simp; field_simp; linear_combination -segre_eq_iff h i l
      exact Submodule.mem_span_singleton.2 ⟨_, (map_smul (ruling1 u) _ v).symm⟩

end OMA.P_mo_358343

theorem OMA.solution : type_of% @OMA.S_mo_358343.main := by
  exact OMA.P_mo_358343.main'
