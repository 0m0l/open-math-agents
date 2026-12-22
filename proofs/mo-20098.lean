import OMAStatements.S_mo_20098

/-!
Closure under subsets clearly gives closure under erasing one element. Conversely, by strong induction
on G: a proper subset H of G lies in G.erase a for some a in G (Finset.ssubset_iff_exists_subset_erase),
which is a smaller member of the family.
-/

theorem OMA.solution : type_of% @OMA.S_mo_20098.main := fun _ _ _ =>
  ⟨fun h G => G.strongInductionOn fun G ih hG H hH => hH.eq_or_ssubset.elim (· ▸ hG) fun hs =>
    let ⟨a, ha, hs⟩ := Finset.ssubset_iff_exists_subset_erase.1 hs; ih _ (Finset.erase_ssubset ha) (h G hG a ha) H hs,
   fun h G hG e _ => h G hG _ (G.erase_subset e)⟩
