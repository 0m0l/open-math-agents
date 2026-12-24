import OMAStatements.S_mo_353999
import Mathlib

/-!
Descend the inclusion, the second homomorphism, and the identity.
For exactness in the middle, subtract a representative from the
first image to obtain an element of the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353999.main := by
  intro A B C _ _ _ f g
  let N := ((g.comp f).ker.map f).addSubgroupOf g.ker
  let M := (g.comp f).range
  let u := QuotientAddGroup.map N f.range g.ker.subtype (by
    intro x hx
    obtain ⟨a,_,ha⟩ := (show x.val ∈ (g.comp f).ker.map f from hx)
    exact ⟨a,ha⟩)
  let v := QuotientAddGroup.map f.range M g (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩)
  let w := QuotientAddGroup.map M g.range (AddMonoidHom.id C) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a,rfl⟩)
  refine ⟨u,v,w,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro x y h
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective N x
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective N y
    change (QuotientAddGroup.mk b.val : B ⧸ f.range) = QuotientAddGroup.mk c.val at h
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp h)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨a, ?_, ha⟩
    change g (f a) = 0
    rw [ha]
    exact (b-c).property
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective N x
      change (QuotientAddGroup.mk (g b.val) : C ⧸ M) = 0
      rw [show g b.val = 0 from b.property]
      rfl
    · intro x hx
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective f.range x
      change (QuotientAddGroup.mk (g b) : C ⧸ M) = 0 at hx
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      have hb : b - f a ∈ g.ker := by
        change g (b - f a) = 0
        rw [map_sub, sub_eq_zero]
        exact ha.symm
      refine ⟨QuotientAddGroup.mk (⟨b-f a,hb⟩ : g.ker), ?_⟩
      change (QuotientAddGroup.mk (b - f a) : B ⧸ f.range) = QuotientAddGroup.mk b
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-a, by rw [map_neg]; abel⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective f.range x
      change (QuotientAddGroup.mk (g b) : C ⧸ g.range) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨b,rfl⟩
    · intro x hx
      obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective M x
      change (QuotientAddGroup.mk c : C ⧸ g.range) = 0 at hx
      obtain ⟨b,rfl⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      exact ⟨QuotientAddGroup.mk b,rfl⟩
  · intro x
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective g.range x
    exact ⟨QuotientAddGroup.mk c,rfl⟩
