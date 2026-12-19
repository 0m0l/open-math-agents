import OMAStatements.S_mo_263198
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.x207w6_A (m : NNReal) : ENNReal := if m ≤ 1 then 0 else ⊤

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro h
  have hmono : Monotone OMA.x207w6_A := by
    intro x y hxy
    unfold OMA.x207w6_A
    by_cases h1 : x ≤ 1
    · simp [h1]
    · have h2 : ¬ y ≤ 1 := fun h2 => h1 (hxy.trans h2)
      simp [h1, h2]
  have hcont : ∀ x : NNReal, Filter.Tendsto OMA.x207w6_A (nhdsWithin x (Set.Iio x))
      (nhds (OMA.x207w6_A x)) := by
    intro x
    by_cases hx : x ≤ 1
    · have hval : OMA.x207w6_A x = 0 := by simp [OMA.x207w6_A, hx]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : y ≤ 1 := (le_of_lt hy).trans hx
      simp [OMA.x207w6_A, this]
    · push Not at hx
      have hval : OMA.x207w6_A x = ⊤ := by simp [OMA.x207w6_A, not_le.mpr hx]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hx] with y hy
      simp [OMA.x207w6_A, not_le.mpr hy.1]
  obtain ⟨m₀, -, hlt, hge⟩ := h OMA.x207w6_A hmono hcont ⟨1/2, by norm_num, by
    simp [OMA.x207w6_A]⟩
  by_cases hm : m₀ ≤ 1
  · have := hge 1 (by simpa using hm)
    simp [OMA.x207w6_A] at this
  · push Not at hm
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hm
    have h1 := hlt r hr2
    have h2 : ¬ r ≤ 1 := by
      intro hr; exact absurd (by exact_mod_cast hr : (r : ENNReal) ≤ 1) (not_le.mpr hr1)
    simp [OMA.x207w6_A, h2] at h1
