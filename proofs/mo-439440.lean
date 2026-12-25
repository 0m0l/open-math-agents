import OMAStatements.S_mo_439440

open OMA.S_mo_439440

theorem OMA.solution : type_of% @OMA.S_mo_439440.main := by
  intro X I F hnd hclosed hnc hdisj
  have hne : ∀ i : I, (interior (F i)).Nonempty := by
    intro i
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact hnc i (hnd (F i) ((hclosed i).isNowhereDense_iff.mpr he))
  exact Pairwise.countable_of_isOpen_disjoint
    (fun i j hij => (hdisj hij).mono interior_subset interior_subset)
    (fun _ => isOpen_interior) hne
