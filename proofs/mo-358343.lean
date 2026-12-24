import OMAStatements.S_mo_358343

-- Credit: @mjkang-estrella

namespace OMA.P_mo_358343

open OMA.S_mo_358343

variable {K : Type*} [Field K]

lemma segre_eq_iff (u v u' v' : Fin 2 → K) :
    segre u v = segre u' v' ↔ ∀ k l : Fin 2, u k * v l = u' k * v' l := by
  constructor
  · intro h k l
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [segre] at h0 h1 h2 h3
    fin_cases k <;> fin_cases l <;> simpa
  · intro h
    ext i
    fin_cases i <;> simp [segre] <;> [exact h 0 0; exact h 0 1; exact h 1 0; exact h 1 1]

lemma segre_eq_zero_iff (u v : Fin 2 → K) :
    segre u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hu, hv⟩ := hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have : segre u v = segre 0 0 := by rw [h]; ext k; fin_cases k <;> simp [segre]
    have := (segre_eq_iff u v 0 0).mp this i j
    simp at this hi hj
    rcases this with h' | h' <;> contradiction
  · rintro (h | h) <;> subst h <;> ext k <;> fin_cases k <;> simp [segre]

lemma segre_smul_right (c : K) (u v : Fin 2 → K) : segre u (c • v) = c • segre u v := by
  ext k; fin_cases k <;> simp [segre] <;> ring

lemma segre_smul_left (c : K) (u v : Fin 2 → K) : segre (c • u) v = c • segre u v := by
  ext k; fin_cases k <;> simp [segre] <;> ring

lemma uniq (u v u' v' : Fin 2 → K) (hu : u ≠ 0) (hv : v ≠ 0) (h : segre u v = segre u' v') :
    ∃ c : K, c ≠ 0 ∧ u' = c • u ∧ v = c • v' := by
  have key := (segre_eq_iff u v u' v').mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hi hj
  have hij := key i j
  have hprod : u' i * v' j ≠ 0 := by rw [← hij]; exact mul_ne_zero hi hj
  have hu'i : u' i ≠ 0 := left_ne_zero_of_mul hprod
  have hv'j : v' j ≠ 0 := right_ne_zero_of_mul hprod
  refine ⟨u' i / u i, div_ne_zero hu'i hi, ?_, ?_⟩
  · funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    have hkj := key k j
    field_simp
    apply mul_right_cancel₀ hv'j
    linear_combination u k * hij - u i * hkj
  · funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    have hil := key i l
    field_simp
    linear_combination hil

theorem main' : type_of% @OMA.S_mo_358343.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; simp [quad, segre]; ring
  · intro x hx hq
    simp only [quad] at hq
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · refine ⟨![0, 1], ![x 2, x 3], ?_, ?_, ?_⟩
        · intro h; have := congrFun h 1; simp at this
        · intro h
          apply hx
          have h2 := congrFun h 0
          have h3 := congrFun h 1
          simp at h2 h3
          ext k; fin_cases k <;> simp [h0, h1, h2, h3]
        · ext k; fin_cases k <;> simp [segre, h0, h1]
      · have h2 : x 2 = 0 := by
          have : x 1 * x 2 = 0 := by rw [h0] at hq; linear_combination -hq
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h h1
          · exact h
        refine ⟨![x 1, x 3], ![0, 1], ?_, ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this; exact h1 this
        · intro h; have := congrFun h 1; simp at this
        · ext k; fin_cases k <;> simp [segre, h0, h2]
    · refine ⟨![x 0, x 2], ![1, x 1 / x 0], ?_, ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this; exact h0 this
      · intro h; have := congrFun h 0; simp at this
      · ext k; fin_cases k <;> simp [segre]
        · field_simp
        · field_simp; linear_combination hq
  · exact uniq
  · intro u hu v v' h
    have key := (segre_eq_iff u v u v').mp h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    funext l
    exact mul_left_cancel₀ hi (key i l)
  · intro v hv u u' h
    have key := (segre_eq_iff u v u' v).mp h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    funext k
    exact mul_right_cancel₀ hj (key k j)
  · intro u u' hdet
    rw [eq_bot_iff]
    rintro x ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    have key := (segre_eq_iff u' w' u w).mp hw'
    have hw : w = 0 := by
      funext l
      have a := key 0 l
      have b := key 1 l
      have : (u 0 * u' 1 - u 1 * u' 0) * w l = 0 := by
        linear_combination u' 0 * b - u' 1 * a
      exact (mul_eq_zero.mp this).resolve_left hdet
    subst hw
    simp
  · intro v v' hdet
    rw [eq_bot_iff]
    rintro x ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
    have key := (segre_eq_iff w' v' w v).mp hw'
    have hw : w = 0 := by
      funext k
      have a := key k 0
      have b := key k 1
      have : (v 0 * v' 1 - v 1 * v' 0) * w k = 0 := by
        linear_combination v' 0 * b - v' 1 * a
      exact (mul_eq_zero.mp this).resolve_left hdet
    subst hw
    simp
  · intro u v hu hv
    refine ⟨fun h => ((segre_eq_zero_iff u v).mp h).elim hu hv, ?_⟩
    apply le_antisymm
    · rintro x ⟨⟨w, rfl⟩, ⟨w', hw'⟩⟩
      change segre w' v = segre u w at hw'
      change segre u w ∈ K ∙ segre u v
      by_cases hw : w = 0
      · subst hw
        rw [(segre_eq_zero_iff u 0).mpr (Or.inr rfl)]
        exact Submodule.zero_mem _
      · obtain ⟨c, -, -, hc⟩ := uniq u w w' v hu hw hw'.symm
        rw [hc, segre_smul_right]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩

end OMA.P_mo_358343

theorem OMA.solution : type_of% @OMA.S_mo_358343.main := by
  exact OMA.P_mo_358343.main'
