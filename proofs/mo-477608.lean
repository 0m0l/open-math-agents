import OMAStatements.S_mo_477608

open OMA.S_mo_477608

abbrev A := {s : Finset (Fin 2) // s.card = 1}
lemma e (α) [PartialOrder α] [Fintype α] [DecidableLT α] [DecidableEq α] : numLinExt α =
    (Finset.univ.filter fun f : α → Fin (Fintype.card α) => ∀ x y, (x < y → f x < f y) ∧ (f x = f y → x = y)).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun f => ⟨fun a => ⟨f.1 a, by simpa using f.2.2.2 a⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun x y => ⟨fun h => f.2.1 h, fun h => f.2.2.1 (congrArg Fin.val h)⟩⟩,
    fun f => ⟨fun a => f.1 a, fun a b h => by simpa using ((Finset.mem_filter.1 f.2).2 a b).1 h,
      fun a b h => ((Finset.mem_filter.1 f.2).2 a b).2 (Fin.ext h), by simp⟩, fun _ => rfl, fun _ => rfl⟩
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_477608.main :=
  ⟨A, inferInstance, inferInstance, ⟨{0}, rfl⟩, ⟨{1}, rfl⟩, by simp only [e, IsMin, CovBy]; decide +kernel⟩
