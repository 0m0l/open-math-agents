import OMAStatements.S_mo_329937

-- Reduction mo-329937.R2
-- Credit: @TheBeems
/-!
A long line has at least four points. Minimize their number among mixed
counterexamples on the same ground set, then maximize the family size.
Every triple must contain a covered pair. With two or more long lines,
each compatible substitution of triples for a long line has a coloring
in which every color still meets the removed line among the retained lines.
Both residual coloring problems remain open.
-/

namespace OMA.R_mo_329937_R2

open OMA.S_mo_329937

lemma extremal_family {n : ℕ} (T : Finset (Finset (Fin n)))
    (hbad : IsLinear T ∧ ¬ IsColorable T (n - 1) ∧
    (∀ L ∈ T, 2 < L.card) ∧ (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card)) :
    ∃ S : Finset (Finset (Fin n)), (IsLinear S ∧ ¬ IsColorable S (n - 1) ∧
    (∀ L ∈ S, 2 < L.card) ∧ (∃ A ∈ S, ∃ B ∈ S, A.card ≠ B.card)) ∧
    (∀ U : Finset (Finset (Fin n)), IsLinear U → ¬ IsColorable U (n - 1) →
      (∀ L ∈ U, 2 < L.card) → (∃ A ∈ U, ∃ B ∈ U, A.card ≠ B.card) →
      (S.filter (fun L => 3 < L.card)).card ≤ (U.filter (fun L => 3 < L.card)).card ∧
      ((U.filter (fun L => 3 < L.card)).card = (S.filter (fun L => 3 < L.card)).card → U.card ≤ S.card)) := by
  let cost (U : Finset (Finset (Fin n))) : ℕ := (U.filter (fun L => 3 < L.card)).card
  classical
  let good (U : Finset (Finset (Fin n))) : Prop :=
    IsLinear U ∧ ¬ IsColorable U (n - 1) ∧
      (∀ L ∈ U, 2 < L.card) ∧ (∃ A ∈ U, ∃ B ∈ U, A.card ≠ B.card)
  let F : Finset (Finset (Finset (Fin n))) := Finset.univ.filter good
  have memF {U : Finset (Finset (Fin n))} : U ∈ F ↔ good U := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF : F.Nonempty := ⟨T, memF.mpr hbad⟩
  obtain ⟨U₀, hU₀F, hmin⟩ := Finset.exists_min_image F cost hF
  let M := F.filter (fun U => cost U = cost U₀)
  have memM {U : Finset (Finset (Fin n))} :
      U ∈ M ↔ U ∈ F ∧ cost U = cost U₀ := by
    simp only [M, Finset.mem_filter]
  have hM : M.Nonempty := ⟨U₀, memM.mpr ⟨hU₀F, rfl⟩⟩
  obtain ⟨S, hSM, hmax⟩ := Finset.exists_max_image M (fun U => U.card) hM
  obtain ⟨hSF, hcostS⟩ := memM.mp hSM
  refine ⟨S, memF.mp hSF, ?_⟩
  intro U hlin hno hsize hmix
  have hUF : U ∈ F := memF.mpr ⟨hlin, hno, hsize, hmix⟩
  change cost S ≤ cost U ∧ (cost U = cost S → U.card ≤ S.card)
  constructor
  · rw [hcostS]
    exact hmin U hUF
  · intro hcost
    exact hmax U (memM.mpr ⟨hUF, hcost.trans hcostS⟩)

lemma triple_saturation {n : ℕ} (T : Finset (Finset (Fin n)))
    (hbad : IsLinear T ∧ ¬ IsColorable T (n - 1) ∧
    (∀ L ∈ T, 2 < L.card) ∧ (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card))
    (hopt : ∀ U : Finset (Finset (Fin n)), IsLinear U → ¬ IsColorable U (n - 1) →
      (∀ L ∈ U, 2 < L.card) → (∃ A ∈ U, ∃ B ∈ U, A.card ≠ B.card) →
      (T.filter (fun L => 3 < L.card)).card ≤ (U.filter (fun L => 3 < L.card)).card ∧
      ((U.filter (fun L => 3 < L.card)).card = (T.filter (fun L => 3 < L.card)).card → U.card ≤ T.card)) :
    ∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card := by
  intro W hW
  by_contra h
  have hsmall (A : Finset (Fin n)) (hA : A ∈ T) : (W ∩ A).card ≤ 1 := by
    have hn : ¬ 2 ≤ (W ∩ A).card := fun ha => h ⟨A, hA, ha⟩
    omega
  have hwout : W ∉ T := by
    intro hw
    have hh := hsmall W hw
    have he : W ∩ W = W := by ext x; simp
    rw [he, hW] at hh
    omega
  have hlin : IsLinear (insert W T) := by
    intro A hA B hB hne
    rcases Finset.mem_insert.mp hA with ha | ha
    · subst A
      rcases Finset.mem_insert.mp hB with hb | hb
      · exact (hne hb.symm).elim
      · exact hsmall B hb
    · rcases Finset.mem_insert.mp hB with hb | hb
      · subst B
        have he : A ∩ W = W ∩ A := by ext x; simp [and_comm]
        rw [he]
        exact hsmall A ha
      · exact hbad.1 A ha B hb hne
  have hno : ¬ IsColorable (insert W T) (n - 1) := by
    rintro ⟨c, hc⟩
    refine hbad.2.1 ⟨c, ?_⟩
    intro A hA B hB hne hi
    exact hc A (Finset.mem_insert_of_mem hA)
      B (Finset.mem_insert_of_mem hB) hne hi
  have hsize : ∀ L ∈ insert W T, 2 < L.card := by
    intro L hL
    rcases Finset.mem_insert.mp hL with hl | hl
    · subst L
      omega
    · exact hbad.2.2.1 L hl
  have hmix : ∃ A ∈ insert W T, ∃ B ∈ insert W T, A.card ≠ B.card := by
    obtain ⟨A, hA, B, hB, hab⟩ := hbad.2.2.2
    exact ⟨A, Finset.mem_insert_of_mem hA, B, Finset.mem_insert_of_mem hB, hab⟩
  have heq : (insert W T).filter (fun L => 3 < L.card) =
      T.filter (fun L => 3 < L.card) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha | ha, hs⟩
      · subst A
        omega
      · exact ⟨ha, hs⟩
    · rintro ⟨ha, hs⟩
      exact ⟨Or.inr ha, hs⟩
  have hle := (hopt (insert W T) hlin hno hsize hmix).2 (congrArg Finset.card heq)
  rw [Finset.card_insert_of_notMem hwout] at hle
  omega

lemma palette_blocked {n : ℕ} (T : Finset (Finset (Fin n)))
    (hno : ¬ IsColorable T (n - 1)) (L : Finset (Fin n)) (hL : L ∈ T)
    (c : Finset (Fin n) → Fin (n - 1))
    (hc : ∀ A ∈ (T.erase L), ∀ B ∈ (T.erase L), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) :
    ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i := by
  classical
  intro i
  by_contra hfree
  apply hno
  refine ⟨fun A => if A = L then i else c A, ?_⟩
  intro A hA B hB hab hmeet heq
  change (if A = L then i else c A) = (if B = L then i else c B) at heq
  by_cases ha : A = L
  · subst A
    have hb : B ≠ L := Ne.symm hab
    rw [if_pos rfl, if_neg hb] at heq
    exact hfree ⟨B, Finset.mem_erase.mpr ⟨hb, hB⟩, hmeet, heq.symm⟩
  · by_cases hb : B = L
    · subst B
      rw [if_neg ha, if_pos rfl] at heq
      have swap : A ∩ L = L ∩ A := by ext x; simp [and_comm]
      rw [swap] at hmeet
      exact hfree ⟨A, Finset.mem_erase.mpr ⟨ha, hA⟩, hmeet, heq⟩
    · rw [if_neg ha, if_neg hb] at heq
      exact hc A (Finset.mem_erase.mpr ⟨ha, hA⟩)
        B (Finset.mem_erase.mpr ⟨hb, hB⟩) hab hmeet heq

lemma replace_long {n : ℕ} (T : Finset (Finset (Fin n)))
    (hbad : IsLinear T ∧ ¬ IsColorable T (n - 1) ∧
    (∀ L ∈ T, 2 < L.card) ∧ (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card))
    (hopt : ∀ U : Finset (Finset (Fin n)), IsLinear U → ¬ IsColorable U (n - 1) →
      (∀ L ∈ U, 2 < L.card) → (∃ A ∈ U, ∃ B ∈ U, A.card ≠ B.card) →
      (T.filter (fun L => 3 < L.card)).card ≤ (U.filter (fun L => 3 < L.card)).card ∧
      ((U.filter (fun L => 3 < L.card)).card = (T.filter (fun L => 3 < L.card)).card → U.card ≤ T.card))
    (hmany : 2 ≤ (T.filter (fun L => 3 < L.card)).card) :
    ∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i := by
  classical
  intro L hL hl P hP htrip hlin
  let U := T.erase L ∪ P
  have counts :
      (U.filter (fun A => 3 < A.card)).card =
      (T.filter (fun A => 3 < A.card)).card - 1 := by
    have he : U.filter (fun A => 3 < A.card) =
        (T.filter (fun A => 3 < A.card)).erase L := by
      ext A
      simp only [U, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨h | h, ha⟩
        · exact ⟨h.1, h.2, ha⟩
        · have := htrip A h
          omega
      · rintro ⟨hne, ht, ha⟩
        exact ⟨Or.inl ⟨hne, ht⟩, ha⟩
    rw [he]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL, hl⟩)
  have hcol : IsColorable U (n - 1) := by
    by_contra hno
    have hmin : ∀ A ∈ U, 2 < A.card := by
      intro A ha
      rcases Finset.mem_union.mp ha with h | h
      · exact hbad.2.2.1 A (Finset.mem_erase.mp h).2
      · rw [htrip A h]
        decide
    have hpos : 0 < (U.filter (fun A => 3 < A.card)).card := by omega
    obtain ⟨K, hk⟩ := Finset.card_pos.mp hpos
    obtain ⟨hku, hlarge⟩ := Finset.mem_filter.mp hk
    obtain ⟨A, ha⟩ := hP
    have hne : A.card ≠ K.card := by
      rw [htrip A ha]
      exact ne_of_lt hlarge
    have hle := (hopt U hlin hno hmin
      ⟨A, Finset.mem_union.mpr (Or.inr ha), K, hku, hne⟩).1
    omega
  obtain ⟨c, hc⟩ := hcol
  refine ⟨c, hc, ?_⟩
  apply palette_blocked T hbad.2.1 L hL c
  intro A hA B hB
  exact hc A (Finset.mem_union.mpr (Or.inl hA)) B (Finset.mem_union.mpr (Or.inl hB))

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    (T.filter (fun L => 3 < L.card)).card = 1 → IsColorable T (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i) →
    IsColorable T (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_329937.main := by
  intro h₁ h₂ n hn S hl hnocol hsize A hA B hB
  by_contra hne
  obtain ⟨T, hb, hopt⟩ :=
    extremal_family S ⟨hl, hnocol, hsize, A, hA, B, hB, hne⟩
  have sat := triple_saturation T hb hopt
  have hpos : 0 < (T.filter (fun L => 3 < L.card)).card := by
    obtain ⟨X, hx, Y, hy, hxy⟩ := hb.2.2.2
    have hX := hb.2.2.1 X hx
    have hY := hb.2.2.1 Y hy
    apply Finset.card_pos.mpr
    by_cases h : 3 < X.card
    · exact ⟨X, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    · exact ⟨Y, Finset.mem_filter.mpr ⟨hy, by omega⟩⟩
  apply hb.2.1
  by_cases h : (T.filter (fun L => 3 < L.card)).card = 1
  · exact h₁ n hn T hb.1 hb.2.2.1 hb.2.2.2 sat h
  · have hm : 2 ≤ (T.filter (fun L => 3 < L.card)).card := by omega
    exact h₂ n hn T hb.1 hb.2.2.1 hb.2.2.2 sat hm (replace_long T hb hopt hm)

end OMA.R_mo_329937_R2
