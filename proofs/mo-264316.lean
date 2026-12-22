import OMAStatements.S_mo_264316

open OMA.S_mo_264316

theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  classical
  intro F _ _ _ K D hD h
  have hex : ∃ x : Fin 5 × Fin 6 → F, MvPolynomial.eval x D ≠ 0 := by
    by_contra! hz
    exact hD (MvPolynomial.funext fun x => by simpa using hz x)
  obtain ⟨x, hx⟩ := hex
  let v : Fin 5 → C F := fun j i => x (j, i)
  have he : MvPolynomial.eval₂ (algebraMap F K)
      (fun z => algebraMap F K (v z.1 z.2)) D ≠ 0 := by
    change MvPolynomial.eval₂ (algebraMap F K) ((algebraMap F K) ∘ x) D ≠ 0
    rw [MvPolynomial.eval₂_eq_eval_map, ← MvPolynomial.map_eval]
    exact fun hz => hx ((algebraMap F K).injective (hz.trans (map_zero _).symm))
  obtain ⟨s, p, hc⟩ := h (fun j i => algebraMap F K (v j i)) he
  let S : Set K := Set.range (fun z : Fin 3264 × Fin 6 => s z.1 z.2) ∪
    Set.range (fun z : Fin 3264 × Fin 5 × Fin 3 => p z.1 z.2.1 z.2.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let _ := hS.to_subtype
  let L := IntermediateField.adjoin F S
  refine ⟨v, L, IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral (R := F) a), ?_⟩
  let s' (i : Fin 3264) (j : Fin 6) : L :=
    ⟨s i j, IntermediateField.subset_adjoin F S (Or.inl ⟨(i,j), rfl⟩)⟩
  let p' (i : Fin 3264) (j : Fin 5) (k : Fin 3) : L :=
    ⟨p i j k, IntermediateField.subset_adjoin F S (Or.inr ⟨(i,j,k), rfl⟩)⟩
  exact ⟨s', p', hc⟩
