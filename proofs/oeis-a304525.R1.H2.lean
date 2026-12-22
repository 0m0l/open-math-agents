import OMAReductions.R_oeis_a304525_R1

-- Step oeis-a304525.R1.H2: hypothesis H2 of reduction oeis-a304525.R1
-- Credit: @charlesbreeze

private def verticesOf {X : Type} [DecidableEq X]
    (t : (X × X) × (X × X)) : Finset X :=
  {t.1.1, t.1.2, t.2.1, t.2.2}

private def internalConstraints {X : Type} [DecidableEq X]
    (F : Finset ((X × X) × (X × X))) (S : Finset X) :=
  F.filter fun t =>
    t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S

private def incidentConstraints {X : Type} [DecidableEq X]
    (F : Finset ((X × X) × (X × X))) (S : Finset X) (x : X) :=
  (internalConstraints F S).filter fun t => x ∈ verticesOf t

private lemma verticesOf_card_le_four {X : Type} [DecidableEq X]
    (t : (X × X) × (X × X)) : (verticesOf t).card ≤ 4 := by
  classical
  change (insert t.1.1 (insert t.1.2 (insert t.2.1 ({t.2.2} : Finset X)))).card ≤ 4
  have h₁ : (insert t.2.1 ({t.2.2} : Finset X)).card ≤ 2 := by
    calc
      _ ≤ ({t.2.2} : Finset X).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have h₂ : (insert t.1.2 (insert t.2.1 ({t.2.2} : Finset X))).card ≤ 3 := by
    calc
      _ ≤ (insert t.2.1 ({t.2.2} : Finset X)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by omega
  calc
    _ ≤ (insert t.1.2 (insert t.2.1 ({t.2.2} : Finset X))).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ 4 := by omega

private lemma sum_filter_card_swap {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (V : β → Finset α) :
    (∑ x ∈ S, (T.filter fun y => x ∈ V y).card) =
      ∑ y ∈ T, (S.filter fun x => x ∈ V y).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

private lemma exists_low_incidence {X : Type} [DecidableEq X]
    (F : Finset ((X × X) × (X × X))) (d : ℕ)
    (hsparse : ∀ S : Finset X, (internalConstraints F S).card ≤ d * S.card)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ x ∈ S, (incidentConstraints F S x).card ≤ 4 * d := by
  classical
  let E := internalConstraints F S
  have hE : E.card ≤ d * S.card := hsparse S
  have hdouble :
      (∑ x ∈ S, (incidentConstraints F S x).card) =
        ∑ t ∈ E, (verticesOf t).card := by
    calc
      _ = ∑ t ∈ E, (S.filter fun x => x ∈ verticesOf t).card := by
        simpa [E, incidentConstraints, internalConstraints] using
          (sum_filter_card_swap S E verticesOf)
      _ = ∑ t ∈ E, (verticesOf t).card := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' : t ∈ internalConstraints F S := by simpa [E] using ht
        have hv : t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S :=
          (Finset.mem_filter.mp ht').2
        have hsub : verticesOf t ⊆ S := by
          intro x hx
          simp only [verticesOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx | hx
          · simpa [hx] using hv.1
          · simpa [hx] using hv.2.1
          · simpa [hx] using hv.2.2.1
          · simpa [hx] using hv.2.2.2
        have hfilter : S.filter (fun x => x ∈ verticesOf t) = verticesOf t := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · exact And.right
          · intro hx
            exact ⟨hsub hx, hx⟩
        rw [hfilter]
  have hupper :
      (∑ x ∈ S, (incidentConstraints F S x).card) ≤ 4 * d * S.card := by
    rw [hdouble]
    calc
      _ ≤ ∑ t ∈ E, 4 := Finset.sum_le_sum fun t _ => verticesOf_card_le_four t
      _ = E.card * 4 := by simp
      _ ≤ (d * S.card) * 4 := Nat.mul_le_mul_right 4 hE
      _ = 4 * d * S.card := by ring
  by_contra h
  have hlarge : ∀ x ∈ S, 4 * d + 1 ≤ (incidentConstraints F S x).card := by
    intro x hx
    by_contra hnot
    apply h
    exact ⟨x, hx, by omega⟩
  have hlower :
      (4 * d + 1) * S.card ≤ ∑ x ∈ S, (incidentConstraints F S x).card := by
    calc
      _ = ∑ x ∈ S, (4 * d + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ S, (incidentConstraints F S x).card :=
        Finset.sum_le_sum fun x hx => hlarge x hx
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  nlinarith

private def partnerColor {X : Type} [DecidableEq X] {d : ℕ}
    (f : X → Fin (4 * d + 1)) (x : X) (t : (X × X) × (X × X)) : Fin (4 * d + 1) :=
  if x = t.1.1 then f t.1.2 else
  if x = t.1.2 then f t.1.1 else
  if x = t.2.1 then f t.2.2 else f t.2.1

private lemma update_good_of_not_partner {X : Type} [DecidableEq X] {d : ℕ}
    (f : X → Fin (4 * d + 1)) (x : X) (c : Fin (4 * d + 1))
    (t : (X × X) × (X × X))
    (h₁ : t.1.1 ≠ t.1.2) (h₂ : t.2.1 ≠ t.2.2)
    (hx : x ∈ verticesOf t)
    (hc : c ≠ partnerColor f x t) :
    Function.update f x c t.1.1 ≠ Function.update f x c t.1.2 ∨
      Function.update f x c t.2.1 ≠ Function.update f x c t.2.2 := by
  classical
  by_cases hxa : x = t.1.1
  · subst x
    left
    rw [Function.update_self, Function.update_of_ne (Ne.symm h₁)]
    simpa [partnerColor] using hc
  · by_cases hxb : x = t.1.2
    · subst x
      left
      rw [Function.update_of_ne h₁, Function.update_self]
      simpa [partnerColor, Ne.symm h₁] using hc.symm
    · by_cases hxc : x = t.2.1
      · subst x
        right
        rw [Function.update_self, Function.update_of_ne (Ne.symm h₂)]
        simpa [partnerColor, hxa, hxb] using hc
      · have hxd : x = t.2.2 := by
          simp only [verticesOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h
          · exact (hxa h).elim
          · exact (hxb h).elim
          · exact (hxc h).elim
          · exact h
        subst x
        right
        rw [Function.update_of_ne h₂, Function.update_self]
        simpa [partnerColor, hxa, hxb, hxc] using hc.symm

theorem OMA.solution : OMA.R_oeis_a304525_R1.H2 := by
  classical
  intro X instF instD F d hseparate hsparse
  letI : Fintype X := instF
  letI : DecidableEq X := instD
  have colorByCard : ∀ n : ℕ, ∀ S : Finset X, S.card = n →
      ∃ f : X → Fin (4 * d + 1),
        ∀ t ∈ internalConstraints F S,
          f t.1.1 ≠ f t.1.2 ∨ f t.2.1 ≠ f t.2.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro S hcard
        by_cases hempty : S = ∅
        · subst S
          refine ⟨fun _ => 0, ?_⟩
          simp [internalConstraints]
        · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
          obtain ⟨x, hxS, hxdeg⟩ :=
            exists_low_incidence F d (by intro T; exact hsparse T) S hS
          have herase : (S.erase x).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hxS
          obtain ⟨f, hf⟩ := ih _ herase (S.erase x) rfl
          let bad := (incidentConstraints F S x).image (partnerColor f x)
          have hbad : bad.card ≤ (incidentConstraints F S x).card := by
            exact Finset.card_image_le
          have hbadlt : bad.card < (Finset.univ : Finset (Fin (4 * d + 1))).card := by
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨c, hcuniv, hcbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadlt
          refine ⟨Function.update f x c, ?_⟩
          intro t ht
          by_cases hxt : x ∈ verticesOf t
          · have htinc : t ∈ incidentConstraints F S x :=
              Finset.mem_filter.mpr ⟨ht, hxt⟩
            have havoid : c ≠ partnerColor f x t := by
              intro heq
              apply hcbad
              exact Finset.mem_image.mpr ⟨t, htinc, heq.symm⟩
            have htF : t ∈ F := (Finset.mem_filter.mp ht).1
            exact update_good_of_not_partner f x c t (hseparate t htF).1
              (hseparate t htF).2 hxt havoid
          · have hneA : t.1.1 ≠ x := by
              intro heq
              apply hxt
              simp [verticesOf, heq]
            have hneB : t.1.2 ≠ x := by
              intro heq
              apply hxt
              simp [verticesOf, heq]
            have hneC : t.2.1 ≠ x := by
              intro heq
              apply hxt
              simp [verticesOf, heq]
            have hneD : t.2.2 ≠ x := by
              intro heq
              apply hxt
              simp [verticesOf, heq]
            have htErase : t ∈ internalConstraints F (S.erase x) := by
              apply Finset.mem_filter.mpr
              refine ⟨(Finset.mem_filter.mp ht).1, ?_⟩
              rcases (Finset.mem_filter.mp ht).2 with ⟨ha, hb, hc', hd⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · exact Finset.mem_erase.mpr ⟨hneA, ha⟩
              · exact Finset.mem_erase.mpr ⟨hneB, hb⟩
              · exact Finset.mem_erase.mpr ⟨hneC, hc'⟩
              · exact Finset.mem_erase.mpr ⟨hneD, hd⟩
            have hfGood := hf t htErase
            rw [Function.update_of_ne hneA, Function.update_of_ne hneB,
              Function.update_of_ne hneC, Function.update_of_ne hneD]
            exact hfGood
  obtain ⟨f, hf⟩ := colorByCard (Fintype.card X) Finset.univ (by simp)
  refine ⟨f, ?_⟩
  intro t ht
  have htall : t ∈ internalConstraints F Finset.univ := by
    apply Finset.mem_filter.mpr
    refine ⟨ht, ?_⟩
    simp
  exact hf t htall

