import OMAStatements.S_mo_220169
import Mathlib

open scoped commutatorElement in
open OMA.S_mo_220169 in
theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  have hN : ∀ i, (N i).Normal := fun i => by unfold N; infer_instance
  refine ⟨fun i => ?_, fun u hu v hv w hw => ?_⟩
  · apply le_antisymm
    · haveI := hN i
      apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [kill, MonoidHom.mem_ker]
    · haveI := hN i
      intro g hg
      have hext : (QuotientGroup.mk' (N i)).comp (kill i) = QuotientGroup.mk' (N i) := by
        apply FreeGroup.ext_hom
        intro j
        by_cases h : j = i
        · subst h
          simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of, if_true, map_one]
          rw [eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure rfl
        · simp [kill, h]
      have := DFunLike.congr_fun hext g
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one, eq_comm,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
      exact this
  · haveI := hN 0; haveI := hN 1; haveI := hN 2
    have hvw : ⁅v, w⁆ ∈ N 1 ⊓ N 2 :=
      Subgroup.commutator_le_inf _ _ (Subgroup.commutator_mem_commutator hv hw)
    have h := Subgroup.commutator_le_inf _ _ (Subgroup.commutator_mem_commutator hu hvw)
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
