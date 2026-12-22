import OMAStatements.S_mo_150567
open OMA.S_mo_150567

-- Transport both quantifiers and the function along e (Equiv.forall_congr, exists_congr'),
-- reindex the W-sums over V and let simp finish.
theorem OMA.solution : type_of% @OMA.S_mo_150567.main := by
  intro V W _ _ G H _ _ e v
  classical
  have k (F : W → ℤ) : ∑ y, F y = ∑ y, F (e y) := (e.toEquiv.sum_comp F).symm
  exact e.toEquiv.forall_congr fun w => (e.toEquiv.arrowCongr (.refl ℤ)).exists_congr' fun f => e.toEquiv.forall_congr fun x => by simp [genus, lap, k, e.map_adj_iff, Fintype.card_congr e.toEquiv, pointDiv, -Finset.sum_boole]
