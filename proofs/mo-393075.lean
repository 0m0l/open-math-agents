import OMAStatements.S_mo_393075

/-!
# The answer to MathOverflow question 393075 is no

Take three vertices and as edges all subsets with at least two elements (the three pairs
and the whole triple). This is the example of bof's comments on the question.
Any coloring is injective (a fiber with two points would be a monochromatic edge), so
χ(H) ≥ 3; the triple forces |S| ≤ 2, and an embedding of S into a two-element type colors
Gr_H(S), so χ(Gr_H(S)) ≤ 2.
-/

open OMA.S_mo_393075 Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393075.main) := fun h => by
  have hu : 1 < (Set.univ : Set (ULift (Fin 3))).encard := by simp
  obtain ⟨S, hS, he⟩ := h _ {e | 1 < e.encard} (Set.Nonempty.ne_empty ⟨_, hu⟩) fun _ => id
  obtain ⟨f⟩ : mk S ≤ mk (ULift (Fin 2)) := by simpa [← toENat_le_ofNat] using hS _ hu
  obtain ⟨g⟩ := (he.symm.trans_le (csInf_le' ⟨mk_ne_zero _, _, f, rfl, fun _ ⟨s, t, hst, _, h⟩ _ => h ▸ ⟨s, .inl rfl, t, .inr rfl, f.injective.ne hst⟩⟩)).trans' (le_csInf ⟨_, mk_ne_zero _, _, id, rfl, fun e _ => Set.one_lt_encard_iff_nontrivial.1⟩ fun κ ⟨_, C, c, hκ, hc⟩ => hκ ▸ mk_le_of_injective fun x y hxy => by_contra fun hne => let ⟨a, ha, b, hb, hab⟩ := (fun k => hc (c ⁻¹' {c x}) k k) (Set.one_lt_encard_iff.2 ⟨x, y, rfl, hxy.symm, hne⟩); hab (ha.trans hb.symm))
  simpa using Fintype.card_le_of_embedding g
