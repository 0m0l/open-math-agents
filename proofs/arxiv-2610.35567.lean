import OMAStatements.S_arxiv_2610_35567
import Mathlib

open LinearMap LinearMap.BilinForm in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35567.main := by
  intro V _ _ _ B hB U₁ U₂ U₃ h₁₂ h₂₃ h₁ h₂
  have c₁ := isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₁
  have c₂ := isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₂
  simp only [OMA.S_arxiv_2610_35567.difference]
  refine ⟨?_, ?_, ?_⟩
  · exact Submodule.disjoint_def.2 fun x hx1 hx2 => Submodule.disjoint_def.1 c₂.disjoint x hx1.1 hx2.2
  · apply le_antisymm
    · apply sup_le
      · exact inf_le_inf_right _ h₂₃
      · exact inf_le_inf_left _ (orthogonal_le h₁₂)
    · intro x hx
      obtain ⟨hx3, hx1⟩ := hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (by rw [c₂.sup_eq_top]; trivial : x ∈ U₂ ⊔ B.orthogonal U₂)
      apply Submodule.add_mem_sup
      · refine Submodule.mem_inf.2 ⟨hy, ?_⟩
        intro u hu
        have h1 := hx1 u hu
        have h2 := hz u (h₁₂ hu)
        rw [map_add] at h1
        show B u y = 0
        linarith
      · refine Submodule.mem_inf.2 ⟨?_, hz⟩
        have : z = (y + z) - y := by abel
        rw [this]; exact U₃.sub_mem hx3 (h₂₃ hy)
  · apply le_antisymm
    · intro x hx
      obtain ⟨⟨hx3, hx1⟩, hxb⟩ := hx
      refine Submodule.mem_inf.2 ⟨hx3, ?_⟩
      intro u hu
      obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.1 (by rw [c₁.sup_eq_top]; trivial : u ∈ U₁ ⊔ B.orthogonal U₁)
      have hu2' : u2 ∈ U₂ ⊓ B.orthogonal U₁ := by
        refine Submodule.mem_inf.2 ⟨?_, hu2⟩
        have : u2 = (u1 + u2) - u1 := by abel
        rw [this]; exact U₂.sub_mem hu (h₁₂ hu1)
      show B (u1 + u2) x = 0
      rw [map_add, LinearMap.add_apply, hx1 u1 hu1, hxb u2 hu2', add_zero]
    · intro x hx
      obtain ⟨hx3, hx2⟩ := hx
      exact ⟨⟨hx3, orthogonal_le h₁₂ hx2⟩, fun u hu => hx2 u hu.1⟩
