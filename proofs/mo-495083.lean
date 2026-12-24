import OMAStatements.S_mo_495083

theorem OMA.solution : type_of% @OMA.S_mo_495083.main := by
  intro V W _ _ _ _ G H _ _ φ
  have hdegree (v : V) : H.degree (φ v) = G.degree v := φ.degree_eq v
  refine ⟨hdegree, ?_, φ.card_edgeFinset_eq.symm, ?_⟩
  · intro d
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := φ.surjective w
      exact (hdegree v).trans (h.degree_eq v)
    · intro h v
      exact (hdegree v).symm.trans (h.degree_eq (φ v))
  · have hu : (Finset.univ : Finset V).val.map φ.toEquiv =
        (Finset.univ : Finset W).val := Multiset.map_univ_val_equiv φ.toEquiv
    have hf : (fun w => H.degree w) ∘ φ.toEquiv = (fun v => G.degree v) :=
      funext hdegree
    rw [← hu, Multiset.map_map, hf]
