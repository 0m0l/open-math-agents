import OMAStatements.S_mo_81274
open MeasureTheory Filter OMA.S_mo_81274

theorem OMA.solution : type_of% @OMA.S_mo_81274.main := by
  classical
  intro X Y _ _ μ ν F m hm h1
  have nz : ∀ᵐ y ∂ν, m y ≠ 0 := by
    filter_upwards [h1] with y hy
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hy)
  have unique : ∀ g u v, Graph F m u g → Graph F m v g → u = v := by
    intro g u v hu hv
    apply F.injective
    apply Lp.ext
    filter_upwards [nz, hu, hv] with y hy hu' hv'
    exact mul_left_cancel₀ hy (hu'.trans hv'.symm)
  have solve : ∀ g, ∃ u, Graph F m u g ∧ ‖u‖ ≤ ‖g‖ := by
    intro g
    let a := fun y => g y / m y
    have le : ∀ᵐ y ∂ν, ‖a y‖ ≤ ‖g y‖ := by
      filter_upwards [h1] with y hy
      dsimp [a]
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hy
    have ha : MemLp a 2 ν := (Lp.memLp g).of_le
      (((Lp.aestronglyMeasurable g).aemeasurable.div hm.aemeasurable).aestronglyMeasurable) le
    refine ⟨F.symm (ha.toLp a), ?_, ?_⟩
    · unfold Graph
      rw [F.apply_symm_apply]
      filter_upwards [ha.coeFn_toLp, nz] with y he hy
      rw [he]
      exact mul_div_cancel₀ _ hy
    · rw [F.symm.norm_map]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [ha.coeFn_toLp, le] with y he hy
      rwa [he]
  constructor
  · let T := fun u : Sobolev F m => Classical.choose u.property
    have hT : ∀ u : Sobolev F m, Graph F m u.val (T u) := fun u => Classical.choose_spec u.property
    have bij : Function.Bijective T := by
      constructor
      · intro u v huv
        exact Subtype.ext (unique _ _ _ (hT u) (huv.symm ▸ hT v))
      · intro g
        obtain ⟨u, hu, _⟩ := solve g
        let z : Sobolev F m := ⟨u, g, hu⟩
        refine ⟨z, Lp.ext ?_⟩
        filter_upwards [hT z, hu] with y hx hy
        exact hx.symm.trans hy
    exact ⟨Equiv.ofBijective T bij, hT⟩
  · intro h
    obtain ⟨u, hu, le⟩ := solve (F h)
    rw [F.norm_map] at le
    exact ⟨u, hu, le, fun v hv => unique _ _ _ hv hu⟩
