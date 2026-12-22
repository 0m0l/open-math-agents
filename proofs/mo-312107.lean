import OMAStatements.S_mo_312107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  intro n _ parts _
  classical
  have key : ∀ (c : Fin 3) (i j : Fin n) (p : OMA.S_mo_312107.Placement n),
      OMA.S_mo_312107.lineDifference c i j p =
        OMA.S_mo_312107.lineValue c (p i) - OMA.S_mo_312107.lineValue c (p j) := by
    intro c i j p
    simp [OMA.S_mo_312107.lineDifference]
  constructor
  · rintro ⟨p, hp⟩ c i j hr hmem
    apply hr
    rw [hp]
    have h0 : ∀ f ∈ OMA.S_mo_312107.withinBlockSpan parts, f p = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c', i', j', hr', rfl⟩ := hx
        rw [key]
        exact sub_eq_zero.mpr ((hp c' i' j').mp hr')
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have := h0 _ hmem
    rw [key] at this
    exact sub_eq_zero.mp this
  · intro h
    set W : Subspace ℝ (Module.Dual ℝ (OMA.S_mo_312107.Placement n)) :=
      OMA.S_mo_312107.withinBlockSpan parts with hW
    set Z := W.dualCoannihilator with hZ
    let ι := {t : Fin 3 × Fin n × Fin n // ¬ (parts t.1).r t.2.1 t.2.2}
    let P : ι → Subspace ℝ Z := fun t =>
      (LinearMap.ker (OMA.S_mo_312107.lineDifference t.1.1 t.1.2.1 t.1.2.2)).comap Z.subtype
    have hne : ⋃ t, (P t : Set Z) ≠ Set.univ := by
      intro hcov
      obtain ⟨t, ht⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      apply h t.1.1 t.1.2.1 t.1.2.2 t.2
      have hmem : OMA.S_mo_312107.lineDifference t.1.1 t.1.2.1 t.1.2.2 ∈
          Z.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro z hz
        have : (⟨z, hz⟩ : Z) ∈ P t := by rw [ht]; trivial
        simpa [P] using this
      rw [hZ, Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
      exact hmem
    obtain ⟨z, hz⟩ : ∃ z : Z, z ∉ ⋃ t, (P t : Set Z) := by
      by_contra hc
      exact hne (Set.eq_univ_of_forall fun z => not_not.mp fun h' => hc ⟨z, h'⟩)
    refine ⟨z.1, fun c i j => ⟨fun hr => ?_, fun he => ?_⟩⟩
    · have hm : OMA.S_mo_312107.lineDifference c i j ∈ W :=
        Submodule.subset_span ⟨c, i, j, hr, rfl⟩
      have := (Submodule.mem_dualCoannihilator _).mp z.2 _ hm
      rw [key] at this
      exact sub_eq_zero.mp this
    · by_contra hr
      apply hz
      rw [Set.mem_iUnion]
      refine ⟨⟨(c, i, j), hr⟩, ?_⟩
      show z ∈ P _
      simp only [P, Submodule.mem_comap, LinearMap.mem_ker, Submodule.subtype_apply]
      rw [key, he, sub_self]
