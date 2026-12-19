import OMAStatements.S_mo_343811
import Mathlib

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  refine ⟨fun G _ => ⟨fun h x y => ?_, fun h g => ?_⟩,
    ⟨DihedralGroup 4, inferInstance, by decide, DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩⟩
  · have hy : y ∈ Subgroup.normalClosure ({y} : Set G) := Subgroup.subset_normalClosure rfl
    have hc : x * y * x⁻¹ ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.normalClosure_normal.conj_mem _ hy x
    have e := h y _ hc _ hy
    rw [commutatorElement_def, commutatorElement_def]
    calc x * y * x⁻¹ * y⁻¹ * y * (x * y * x⁻¹ * y⁻¹)⁻¹ * y⁻¹
        = (x * y * x⁻¹ * y) * (x * y * x⁻¹)⁻¹ * y⁻¹ := by group
      _ = 1 := by rw [e]; group
  · -- conjugates of g commute pairwise
    have key : ∀ h₁ : G, h₁ * g * h₁⁻¹ * g = g * (h₁ * g * h₁⁻¹) := by
      intro h₁
      have := h h₁ g
      rw [commutatorElement_def, commutatorElement_def] at this
      have : h₁ * g * h₁⁻¹ * g⁻¹ * g = g * (h₁ * g * h₁⁻¹ * g⁻¹) := by
        calc _ = (h₁ * g * h₁⁻¹ * g⁻¹ * g * (h₁ * g * h₁⁻¹ * g⁻¹)⁻¹ * g⁻¹) * g * (h₁ * g * h₁⁻¹ * g⁻¹) := by group
          _ = _ := by rw [this]; group
      calc h₁ * g * h₁⁻¹ * g = (h₁ * g * h₁⁻¹ * g⁻¹ * g) * g := by group
        _ = g * (h₁ * g * h₁⁻¹ * g⁻¹) * g := by rw [this]
        _ = g * (h₁ * g * h₁⁻¹) := by group
    have hconj : ∀ a ∈ Group.conjugatesOfSet ({g} : Set G), ∀ b ∈ Group.conjugatesOfSet ({g} : Set G), a * b = b * a := by
      intro a ha b hb
      rw [Group.mem_conjugatesOfSet_iff] at ha hb
      obtain ⟨a', ha', ha⟩ := ha
      obtain ⟨b', hb', hb⟩ := hb
      rw [Set.mem_singleton_iff] at ha' hb'
      rw [ha'] at ha
      rw [hb'] at hb
      rw [isConj_iff] at ha hb
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      have k := key (c⁻¹ * d)
      calc c * g * c⁻¹ * (d * g * d⁻¹) = c * ((g * ((c⁻¹ * d) * g * (c⁻¹ * d)⁻¹))) * c⁻¹ := by group
        _ = c * (((c⁻¹ * d) * g * (c⁻¹ * d)⁻¹) * g) * c⁻¹ := by rw [k]
        _ = _ := by group
    have := Subgroup.isMulCommutative_closure hconj
    intro a ha b hb
    have := (this.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    simpa using congrArg Subtype.val this
