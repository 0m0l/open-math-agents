import OMAStatements.S_mo_5934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  open OMA.S_mo_5934 in
  have gc : ∀ (S : Set (LinAut n)) (F : Set (Form n)), S ⊆ stab F ↔ F ⊆ invForms S := by
    intro S F
    constructor
    · intro h f hf g hg; exact h hg f hf
    · intro h g hg f hf; exact h hf g hg
  open OMA.S_mo_5934 in
  have hA : ∀ S : Set (LinAut n), S ⊆ stab (invForms S) := fun S => (gc _ _).mpr subset_rfl
  open OMA.S_mo_5934 in
  have hB : ∀ F : Set (Form n), F ⊆ invForms (stab F : Set (LinAut n)) := fun F => (gc _ _).mp subset_rfl
  open OMA.S_mo_5934 in
  have antiI : ∀ S S' : Set (LinAut n), S ⊆ S' → invForms S' ⊆ invForms S :=
    fun S S' h f hf g hg => hf g (h hg)
  open OMA.S_mo_5934 in
  have antiS : ∀ F F' : Set (Form n), F ⊆ F' → (stab F' : Set (LinAut n)) ⊆ stab F :=
    fun F F' h g hg f hf => hg f (h hf)
  open OMA.S_mo_5934 in
  have c1 : ∀ S : Set (LinAut n), invForms (stab (invForms S) : Set (LinAut n)) = invForms S :=
    fun S => Set.Subset.antisymm (antiI _ _ (hA S)) (hB _)
  open OMA.S_mo_5934 in
  have c2 : ∀ F : Set (Form n), stab (invForms (stab F : Set (LinAut n))) = stab F := by
    intro F
    apply SetLike.coe_injective
    exact Set.Subset.antisymm (antiS _ _ (hB F)) (hA _)
  open OMA.S_mo_5934 in
  have hcl : invForms (Subgroup.closure S : Set (LinAut n)) = invForms S := by
    apply Set.Subset.antisymm (antiI _ _ Subgroup.subset_closure)
    intro f hf
    have : Subgroup.closure S ≤ stab {f} := by
      rw [Subgroup.closure_le]
      intro g hg f' hf'
      rw [Set.mem_singleton_iff.mp hf']
      exact hf g hg
    intro g hg
    exact this hg f rfl
  refine ⟨gc S F, hcl, ⟨c1 S, fun H hH => ?_⟩, ⟨c2 F, fun E hE => ?_⟩⟩
  · have := hA (H : Set (LinAut n))
    rw [hH] at this
    exact this
  · have := hB E
    simp only [Set.mem_setOf_eq] at hE
    rw [hE] at this
    exact this
