import OMAStatements.S_mo_119910
import Mathlib

private abbrev C := AddCircle (1 : ℝ)
private noncomputable def f : ℚ →+ C := (QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom
private lemma fd : DenseRange f := ((QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ))).denseRange).comp Rat.denseRange_cast (AddCircle.continuous_mk' _)
private lemma di {s : Set C} (h : Dense s) [Infinite C] : Infinite s := by
  apply Set.Infinite.to_subtype
  intro hf
  have he := h.closure_eq
  rw [hf.isClosed.closure_eq] at he
  exact Set.infinite_univ (he ▸ hf : (Set.univ : Set C).Finite)

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  let a : C := ↑(Real.sqrt 2)
  have hn : ¬IsOfFinAddOrder a := by
    apply AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div.mpr
    intro q
    simpa using (irrational_sqrt_two.ne_rat q).symm
  have ha : addOrderOf a = 0 := by simpa using hn
  have hg : Dense (AddSubgroup.zmultiples a : Set C) := AddCircle.denseRange_zsmul_iff.mpr ha
  have hi : Infinite (AddSubgroup.zmultiples a) := (infinite_zmultiples.mpr hn).to_subtype
  have : Infinite C := Infinite.of_injective _ (AddSubgroup.zmultiples a).subtype_injective
  refine ⟨_, f.range, hg, fd, inferInstance, hi, f.rangeRestrict_surjective.countable, di fd, ⟨a, AddSubgroup.mem_zmultiples a, ha, rfl⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  apply AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr
  exact ⟨q, by simp⟩
