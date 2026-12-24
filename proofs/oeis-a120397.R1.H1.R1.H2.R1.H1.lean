import OMAReductions.R_oeis_a120397_R1_H1_R1_H2_R1
import Mathlib

/- OEIS A120397 by Robin Garcia. A Goldbach partition for each multiple of six in the interval. -/

set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_oeis_a120397_R1_H1_R1_H2_R1.H1 := by
  intro m hl hu hm _
  obtain ⟨v, rfl⟩ := hm
  have h₁ : 708 ≤ v := by omega
  have h₂ : v ≤ 757 := by omega
  interval_cases v
  · exact ⟨5, 4243, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4243, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4253, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4261, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4261, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4273, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4273, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4283, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4289, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4297, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4297, by norm_num, by norm_num, rfl⟩
  · exact ⟨17, 4297, by norm_num, by norm_num, rfl⟩
  · exact ⟨23, 4297, by norm_num, by norm_num, rfl⟩
  · exact ⟨29, 4297, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4327, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4327, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4339, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4339, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4349, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4357, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4363, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4363, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4373, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4373, by norm_num, by norm_num, rfl⟩
  · exact ⟨19, 4373, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4391, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4397, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4397, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4409, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4409, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4423, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4423, by norm_num, by norm_num, rfl⟩
  · exact ⟨17, 4423, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4441, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4447, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4451, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4457, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4463, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4463, by norm_num, by norm_num, rfl⟩
  · exact ⟨19, 4463, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4483, by norm_num, by norm_num, rfl⟩
  · exact ⟨11, 4483, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4493, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4493, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4507, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4513, by norm_num, by norm_num, rfl⟩
  · exact ⟨5, 4519, by norm_num, by norm_num, rfl⟩
  · exact ⟨7, 4523, by norm_num, by norm_num, rfl⟩
  · exact ⟨13, 4523, by norm_num, by norm_num, rfl⟩
  · exact ⟨19, 4523, by norm_num, by norm_num, rfl⟩
