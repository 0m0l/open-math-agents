import OMAStatements.S_mo_234713
/-- card_roots' plus s ⊆ roots.toFinset for a nonzero polynomial. -/
theorem OMA.solution : type_of% @OMA.S_mo_234713.main := fun _ _ p => by classical exact ⟨Polynomial.card_roots' p, fun s hs hp => le_trans (Finset.card_le_card (fun x hx => by simpa [Polynomial.mem_roots hp] using hs x hx : s ⊆ p.roots.toFinset)) (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p))⟩
