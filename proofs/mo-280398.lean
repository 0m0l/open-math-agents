import OMAStatements.S_mo_280398

-- Same argument (a = {{e}}, O = ordinals of V) written as a single term: pattern-matching binders,
-- Or.elim instead of rcases, and the e = s contradiction closed by one rewrite.
theorem OMA.solution : type_of% @OMA.S_mo_280398.main := fun _ m _ _ hV ⟨e, ev, E⟩ hs ⟨O, ho⟩ ac ht =>
  have ⟨s, sv, S⟩ := hs e ev
  have ⟨a, av, A⟩ := hs s sv
  have o : OMA.S_mo_280398.OrdLike m O := ⟨fun t h u hu => have ⟨tv, tt, tm⟩ := (ho t).1 h; (ho u).2 ⟨hV t tv u hu, tm u hu, fun v hv => tm v (tt u hu v hv)⟩, fun t h => ((ho t).1 h).2.1⟩
  ⟨a, av, fun ⟨_, z, hx, hz, hs⟩ => have j := hs a ((hx a).2 ⟨av, Or.inr rfl⟩); hz.elim (fun hz => E e ((A e).1 (hz.2 a ((ht z).2.2 z (fun _ => id) hz.1 a j) s ((A s).2 rfl) e ((S e).2 rfl)) ▸ (S e).2 rfl)) fun h => ac _ av (h ▸ j), fun h => have v := h O (Or.inl o); ac O v ((ht O).1 O ((ho O).2 ⟨v, o⟩))⟩
