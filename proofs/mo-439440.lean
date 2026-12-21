import OMAStatements.S_mo_439440

theorem OMA.solution : type_of% @OMA.S_mo_439440.main := by
  intro X I F hluzin hclosed huncount hdisj
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hinter : ∀ i : I, (interior (F i) ∩ D).Nonempty := by
    intro i
    have hnotnd : ¬ IsNowhereDense (F i) := fun hnd => huncount i (hluzin (F i) hnd)
    have hne : (interior (F i)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hnotnd
      rw [IsNowhereDense, (hclosed i).closure_eq, hempty]
    exact hD_dense.inter_open_nonempty (interior (F i)) isOpen_interior hne
  open Classical in
  let f : I → D := fun i => ⟨(hinter i).choose, ((hinter i).choose_spec).2⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (hinter i).choose = (hinter j).choose := congrArg Subtype.val hij
    have hi : (hinter i).choose ∈ F i := interior_subset ((hinter i).choose_spec).1
    have hj : (hinter j).choose ∈ F j := interior_subset ((hinter j).choose_spec).1
    rw [← hval] at hj
    exact Set.disjoint_left.mp (hdisj hne) hi hj
  haveI : Countable D := hD_count.to_subtype
  exact hf_inj.countable
