import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3

/-!
Proof of `Erdos101.erdos_101.R1.H1.R1.H1.R4.H1.R3.H1`:
uniform 4-coloring averaging over all functions `S → Fin 4`.
-/

private lemma card_surjective_fin4 {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 4) :
    Fintype.card {g : X → Fin 4 // Function.Surjective g} = 24 := by
  classical
  have heq : Fintype.card {g : X → Fin 4 // Function.Surjective g} = Fintype.card (X ≃ Fin 4) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun g =>
          Equiv.ofBijective g.1
            ((Fintype.bijective_iff_surjective_and_card g.1).mpr ⟨g.2, by simpa using hX⟩)
        invFun := fun e => ⟨e, e.surjective⟩
        left_inv := fun g => by apply Subtype.ext; rfl
        right_inv := fun e => by ext x; rfl }
  have hperm : Fintype.card (X ≃ Fin 4) = 24 := by
    have e0 : X ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hX)
    rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin 4)))]
    rw [Fintype.card_perm]
    decide
  rw [heq, hperm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3.H1 := by
  classical
  intro α β A E hE
  by_cases hA : A.Nonempty
  · let S : Finset β := A.biUnion E
    let P (a : α) (f : S → Fin 4) : Prop := ∀ i : Fin 4, ∃ p : S, (p : β) ∈ E a ∧ f p = i
    have hcard_a : ∀ a ∈ A, 32 * (Finset.univ.filter (fun f : S → Fin 4 => P a f)).card =
        3 * Fintype.card (S → Fin 4) := by
      intro a ha
      let X := {p : S // (p : β) ∈ E a}
      let Y := {p : S // (p : β) ∉ E a}
      let splitE : (S → Fin 4) ≃ ((X → Fin 4) × (Y → Fin 4)) :=
        { toFun := fun f => (fun p => f p.1, fun p => f p.1)
          invFun := fun fg p => if h : (p : β) ∈ E a then fg.1 ⟨p, h⟩ else fg.2 ⟨p, h⟩
          left_inv := fun f => by
            funext p
            by_cases h : (p : β) ∈ E a <;> simp [h]
          right_inv := fun fg => by
            cases fg with
            | mk g h =>
              ext p
              · simp [p.2]
              · simp [p.2] }
      have hX_equiv : X ≃ E a :=
        { toFun := fun p => ⟨p.1.1, p.2⟩
          invFun := fun q => ⟨⟨q.1, Finset.mem_biUnion.mpr ⟨a, ha, q.2⟩⟩, q.2⟩
          left_inv := fun p => by apply Subtype.ext; apply Subtype.ext; rfl
          right_inv := fun q => by apply Subtype.ext; rfl }
      have hX_card : Fintype.card X = 4 := by
        rw [Fintype.card_congr hX_equiv, Fintype.card_coe, hE a ha]
      have hS_ge4 : 4 ≤ S.card := by
        rw [← hE a ha]
        exact Finset.card_le_card (Finset.subset_biUnion_of_mem E ha)
      have hY_card : Fintype.card Y = S.card - 4 := by
        have h := Fintype.card_subtype_compl (fun p : S => (p : β) ∈ E a)
        rw [Fintype.card_coe] at h
        change Fintype.card Y = S.card - Fintype.card X at h
        rw [h, hX_card]
      have hfilter : (Finset.univ.filter (fun f : S → Fin 4 => P a f)).card =
          Fintype.card {g : X → Fin 4 // Function.Surjective g} * Fintype.card (Y → Fin 4) := by
        have hbij : {f : S → Fin 4 // P a f} ≃
            ({g : X → Fin 4 // Function.Surjective g} × (Y → Fin 4)) :=
          { toFun := fun f =>
              (⟨(splitE f.1).1, fun i => by
                obtain ⟨p, hp, hi⟩ := f.2 i
                exact ⟨⟨p, hp⟩, hi⟩⟩, (splitE f.1).2)
            invFun := fun gh =>
              ⟨splitE.symm (gh.1.1, gh.2), fun i => by
                obtain ⟨q, hq⟩ := gh.1.2 i
                refine ⟨q.1, q.2, ?_⟩
                simp [splitE, q.2, hq]⟩
            left_inv := fun f => by
              apply Subtype.ext
              exact splitE.symm_apply_apply f.1
            right_inv := fun gh => by
              cases gh with
              | mk g h =>
                apply Prod.ext
                · apply Subtype.ext
                  funext p
                  simp [splitE, p.2]
                · funext p
                  simp [splitE, p.2] }
        rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_prod]
      rw [hfilter, card_surjective_fin4 hX_card, Fintype.card_fun, Fintype.card_fin, hY_card,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have hpow : 4 ^ S.card = 256 * 4 ^ (S.card - 4) := by
        have hsplit : S.card = 4 + (S.card - 4) := by omega
        conv_lhs => rw [hsplit, pow_add]
        rfl
      rw [hpow]
      ring
    have hsum : ∑ f : S → Fin 4, 32 * (A.filter (fun a => P a f)).card =
        ∑ _f : S → Fin 4, 3 * A.card := by
      have h1 : ∑ f : S → Fin 4, 32 * (A.filter (fun a => P a f)).card =
          32 * ∑ f : S → Fin 4, ∑ a ∈ A, if P a f then 1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.card_filter]
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      have h2 : ∑ a ∈ A, 32 * ∑ f : S → Fin 4, (if P a f then 1 else 0) =
          ∑ a ∈ A, 3 * Fintype.card (S → Fin 4) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← Finset.card_filter, hcard_a a ha]
      rw [h2, Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
      ring
    have hex : ∃ f : S → Fin 4, 3 * A.card ≤ 32 * (A.filter (fun a => P a f)).card := by
      by_contra hlt
      push Not at hlt
      have hstrict : ∑ f : S → Fin 4, 32 * (A.filter (fun a => P a f)).card <
          ∑ _f : S → Fin 4, 3 * A.card :=
        Finset.sum_lt_sum_of_nonempty ⟨fun _ => 0, Finset.mem_univ _⟩ (fun f _ => hlt f)
      omega
    obtain ⟨f, hf⟩ := hex
    refine ⟨fun p => if h : p ∈ S then f ⟨p, h⟩ else 0, A.filter (fun a => P a f),
      Finset.filter_subset _ _, hf, ?_⟩
    intro a ha i
    obtain ⟨p, hp, hi⟩ := (Finset.mem_filter.mp ha).2 i
    exact ⟨p.1, hp, by simp [p.2, hi]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    exact ⟨fun _ => 0, ∅, Finset.Subset.refl _, by simp, by simp⟩
