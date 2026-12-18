import OMAStatements.S_mo_415060

-- On all reals, rewrite side into the form (singleton definition implies bit) and use the singleton
-- property; inside inner, any x satisfying the relativized definition would equal A, which is not in inner.

open OMA.S_mo_415060

theorem OMA.solution : type_of% @OMA.S_mo_415060.main :=
  ⟨fun _ _ _ _ ha hb _ hab hac => by_contra fun h => ha <| (hab.antisymm fun n hn => by_contra fun hna => h ⟨n, hn, hac hna⟩) ▸ hb,
   fun inner A M _ hA s ag _ =>
    have U b : side M Set.univ b ↔ b A := by
      simp_rw [side, Set.mem_univ, true_implies, true_and, ← imp_iff_not_or, ← exists_imp, ← forall_imp_iff_exists_imp, s, forall_eq]
    have i b : side M inner b := fun x hx => by_contra fun h => hA <| (s x).1 ((ag x hx).2 fun y hy => by_contra fun h' => h ⟨y, hy, fun z hz => .inl fun m => h' ⟨z, hz, m⟩⟩) ▸ hx
    ⟨U _, U _, i _, i _⟩⟩
