import OMAStatements.S_mo_210206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨?_, ?_⟩
  · intro d V _ _ b
    exact ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩
  · intro V _ _ r hr
    obtain ⟨y, hy⟩ : ∃ y, r y ≠ 0 := by
      by_contra h
      push Not at h
      exact hr (LinearMap.ext h)
    refine ⟨(r y)⁻¹ • y, by simp [hy], ?_⟩
    intro x
    have hmem : x - r x • ((r y)⁻¹ • y) ∈ LinearMap.ker r := by
      simp [LinearMap.mem_ker, hy]
    refine ⟨⟨_, hmem⟩, by simp, ?_⟩
    intro z hz
    apply Subtype.ext
    exact eq_sub_of_add_eq hz.symm

