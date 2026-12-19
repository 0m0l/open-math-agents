import OMAStatements.S_mo_33656
import Mathlib

open Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  rintro ⟨I, instI, _hne, _hdir, G, ptG, trG, _h1, _h2, _h3, H⟩
  let T : Type := Set (ℕ ⊕ (Σ i, G i))
  have hTgt : Cardinal.mk (ℕ ⊕ (Σ i, G i)) < Cardinal.mk T := by
    show Cardinal.mk (ℕ ⊕ (Σ i, G i)) < Cardinal.mk (Set (ℕ ⊕ (Σ i, G i)))
    rw [mk_set]; exact cantor _
  have hinf : ℵ₀ ≤ Cardinal.mk T := by
    refine le_trans ?_ hTgt.le
    rw [← mk_nat]
    exact mk_le_of_injective (f := (Sum.inl : ℕ → ℕ ⊕ (Σ i, G i))) Sum.inl_injective
  have hGi : ∀ i, Cardinal.mk (G i) < Cardinal.mk T := by
    intro i
    refine lt_of_le_of_lt ?_ hTgt
    exact mk_le_of_injective (f := fun z : G i => (Sum.inr ⟨i, z⟩ : ℕ ⊕ (Σ i, G i)))
      (fun a b h => by simpa using h)
  let J : Type := {F : Set T // Cardinal.mk F < Cardinal.mk T}
  let X : J → Type := fun F => Option {t : T // t ∉ F.1}
  let ptX : ∀ F, X F := fun _ => none
  let trX : ∀ {F₁ F₂ : J}, F₁ ≤ F₂ → X F₂ → X F₁ :=
    fun h x => Option.map (fun t => ⟨t.1, fun hm => t.2 (h hm)⟩) x
  have hJne : Nonempty J := ⟨⟨∅, by rw [mk_emptyCollection]; exact lt_of_lt_of_le aleph0_pos hinf⟩⟩
  have hJdir : ∀ j₁ j₂ : J, ∃ j₃ : J, j₁ ≤ j₃ ∧ j₂ ≤ j₃ := by
    intro j₁ j₂
    refine ⟨⟨j₁.1 ∪ j₂.1, lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hinf j₁.2 j₂.2)⟩, ?_, ?_⟩
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hnotuniv : ∀ j : J, ∃ t : T, t ∉ j.1 := by
    intro j
    by_contra hc
    push Not at hc
    have : j.1 = Set.univ := Set.eq_univ_of_forall hc
    have h := j.2
    rw [this, mk_univ] at h
    exact lt_irrefl _ h
  obtain ⟨j0⟩ := hJne
  obtain ⟨idx, f, _hpt, hcomp, ⟨j, hj⟩⟩ := H J inferInstance ⟨j0⟩ hJdir X ptX trX
    (fun j x => by cases x <;> rfl)
    (fun h₁ h₂ x => by cases x <;> rfl)
    (fun h => rfl)
    ⟨j0, fun j' h => by
      obtain ⟨t, ht⟩ := hnotuniv j'
      exact ⟨some ⟨t, ht⟩, fun hc => Option.some_ne_none _ hc⟩⟩
  let g : G (idx j) → T := fun z => Option.elim (f j z) ∅ Subtype.val
  let F' : J := ⟨j.1 ∪ Set.range g,
    lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hinf j.2 (lt_of_le_of_lt mk_range_le (hGi _)))⟩
  have hjF : j ≤ F' := Set.subset_union_left
  obtain ⟨i, h₁, h₂, hH⟩ := hcomp hjF
  obtain ⟨z, hz⟩ := hj i h₁
  have hE := hH z
  cases hw : f j (trG h₁ z) with
  | none => exact hz hw
  | some t =>
    rw [hw] at hE
    have htS : t.1 ∈ F'.1 := by
      refine Or.inr ⟨trG h₁ z, ?_⟩
      simp [g, hw]
    cases hv : f F' (trG h₂ z) with
    | none => rw [hv] at hE; exact Option.some_ne_none t hE.symm
    | some s =>
      rw [hv] at hE
      have : s.1 = t.1 := congrArg (fun o => Option.elim o (∅ : T) Subtype.val) hE
      exact s.2 (this ▸ htS)
