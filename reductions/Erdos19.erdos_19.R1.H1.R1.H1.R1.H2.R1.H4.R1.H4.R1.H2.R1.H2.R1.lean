import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-! Split the degree-nine absorption problem by blocked colors and the high-degree set. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Two blocked colors at a degree-nine vertex of the full system. -/
def H1 : Prop := ∀ (L M : Finset (Finset (Fin 12))),
  let T := fun K : Finset (Finset (Fin 12)) => K.filter fun a => 3 ≤ a.card
  let P := fun K : Finset (Finset (Fin 12)) => K.filter fun a => a.card = 2
  let d := fun (E : Finset (Finset (Fin 12))) (v : Fin 12) => (E.filter (v ∈ ·)).card
  ∀ (c : ↑(T L) → Fin 5),
  let S := fun i => (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id
  let B := fun v : Fin 12 => univ.filter fun i : Fin 5 =>
    ∀ A : ↑(T L), v ∈ A.val → c A ≠ i ∧ univ \ A.val ⊆ S i
  (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ x y : Fin 12, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a) →
  (36 ≤ L.card ∧ 7 ≤ (T L).card ∧ (T L).card ≤ 15 ∧ ((T L).biUnion id).card = 12) →
  (¬ ∃ f : ↑(T L) → Fin 4, ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) →
  M ⊆ L → T L ⊆ M →
  (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D) →
  (∃ v, d (P M) v = 9) →
  (∃ v : Fin 12, d (P L) v = 9 ∧ 2 ≤ (B v).card) →
  ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Finset (Finset (Fin 12))),
    let E := P M \ univ.biUnion N
    (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
    (∀ i, N i ⊆ P M) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
    (∀ v, d E v ≤ 7) ∧
    ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
      ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1

/-- One triple contains all vertices of pair degree eight or nine. -/
def H2 : Prop := ∀ (L M : Finset (Finset (Fin 12))),
  let T := fun K : Finset (Finset (Fin 12)) => K.filter fun a => 3 ≤ a.card
  let P := fun K : Finset (Finset (Fin 12)) => K.filter fun a => a.card = 2
  let d := fun (E : Finset (Finset (Fin 12))) (v : Fin 12) => (E.filter (v ∈ ·)).card
  let V := univ.filter fun v : Fin 12 => 8 ≤ d (P M) v
  ∀ (c : ↑(T L) → Fin 5),
  let S := fun i => (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id
  let B := fun v : Fin 12 => univ.filter fun i : Fin 5 =>
    ∀ A : ↑(T L), v ∈ A.val → c A ≠ i ∧ univ \ A.val ⊆ S i
  (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ x y : Fin 12, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a) →
  (36 ≤ L.card ∧ 7 ≤ (T L).card ∧ (T L).card ≤ 15 ∧ ((T L).biUnion id).card = 12) →
  (¬ ∃ f : ↑(T L) → Fin 4, ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) →
  M ⊆ L → T L ⊆ M →
  (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D) →
  (∃ v, d (P M) v = 9) →
  ¬ (∃ v : Fin 12, d (P L) v = 9 ∧ 2 ≤ (B v).card) →
  (∃ A : ↑(T L), V ⊆ A.val) →
  ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Finset (Finset (Fin 12))),
    let E := P M \ univ.biUnion N
    (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
    (∀ i, N i ⊆ P M) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
    (∀ v, d E v ≤ 7) ∧
    ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
      ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1

/-- The high-degree set spans triples and meets a large or exceptional pattern. -/
def H3 : Prop := ∀ (L M : Finset (Finset (Fin 12))),
  let T := fun K : Finset (Finset (Fin 12)) => K.filter fun a => 3 ≤ a.card
  let P := fun K : Finset (Finset (Fin 12)) => K.filter fun a => a.card = 2
  let d := fun (E : Finset (Finset (Fin 12))) (v : Fin 12) => (E.filter (v ∈ ·)).card
  let V := univ.filter fun v : Fin 12 => 8 ≤ d (P M) v
  ∀ (c : ↑(T L) → Fin 5),
  let S := fun i => (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id
  let B := fun v : Fin 12 => univ.filter fun i : Fin 5 =>
    ∀ A : ↑(T L), v ∈ A.val → c A ≠ i ∧ univ \ A.val ⊆ S i
  (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ x y : Fin 12, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a) →
  (36 ≤ L.card ∧ 7 ≤ (T L).card ∧ (T L).card ≤ 15 ∧ ((T L).biUnion id).card = 12) →
  (¬ ∃ f : ↑(T L) → Fin 4, ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) →
  M ⊆ L → T L ⊆ M →
  (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D) →
  (∃ v, d (P M) v = 9) →
  ¬ (∃ v : Fin 12, d (P L) v = 9 ∧ 2 ≤ (B v).card) →
  ¬ (∃ A : ↑(T L), V ⊆ A.val) →
  (5 ≤ V.card ∨ (∃ A : ↑(T L), A.val ⊆ V) ∨ (V.card = 4 ∧ ∃ j : Fin 5, Disjoint V (S j) ∧
    ∀ i, i ≠ j → (V ∩ S i).card = 1)) →
  ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Finset (Finset (Fin 12))),
    let E := P M \ univ.biUnion N
    (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
    (∀ i, N i ⊆ P M) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
    (∀ v, d E v ≤ 7) ∧
    ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
      ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1

/-- The high-degree set spans triples and meets the remaining small patterns. -/
def H4 : Prop := ∀ (L M : Finset (Finset (Fin 12))),
  let T := fun K : Finset (Finset (Fin 12)) => K.filter fun a => 3 ≤ a.card
  let P := fun K : Finset (Finset (Fin 12)) => K.filter fun a => a.card = 2
  let d := fun (E : Finset (Finset (Fin 12))) (v : Fin 12) => (E.filter (v ∈ ·)).card
  let V := univ.filter fun v : Fin 12 => 8 ≤ d (P M) v
  ∀ (c : ↑(T L) → Fin 5),
  let S := fun i => (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id
  (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 3) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ x y : Fin 12, x ≠ y → ∃ a ∈ L, x ∈ a ∧ y ∈ a) →
  (36 ≤ L.card ∧ 7 ≤ (T L).card ∧ (T L).card ≤ 15 ∧ ((T L).biUnion id).card = 12) →
  (¬ ∃ f : ↑(T L) → Fin 4, ∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) →
  M ⊆ L → T L ⊆ M →
  (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D) →
  (∃ v, d (P M) v = 9) →
  ¬ (∃ A : ↑(T L), V ⊆ A.val) →
  V.card ≤ 4 →
  (∀ A : ↑(T L), ¬ A.val ⊆ V) →
  ¬ (V.card = 4 ∧ ∃ j : Fin 5, Disjoint V (S j) ∧
    ∀ i, i ≠ j → (V ∩ S i).card = 1) →
  ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Finset (Finset (Fin 12))),
    let E := P M \ univ.biUnion N
    (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
    (∀ i, N i ⊆ P M) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
    (∀ v, d E v ≤ 7) ∧
    ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
      ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃ h₄ L M hs hp h9
  let T := fun K : Finset (Finset (Fin 12)) => K.filter fun a => 3 ≤ a.card
  let P := fun K : Finset (Finset (Fin 12)) => K.filter fun a => a.card = 2
  let d := fun (E : Finset (Finset (Fin 12))) (v : Fin 12) => (E.filter (v ∈ ·)).card
  let V := univ.filter fun v : Fin 12 => 8 ≤ d (P M) v
  rcases hs with ⟨hmin, hlin, hcover, hmax, h36, h7, h15, hfull, _, hno4, hfive, _⟩
  obtain ⟨c, hc⟩ := hfive
  let S := fun i => (((T L).attach.filter fun A => c A = i).image Subtype.val).biUnion id
  let B := fun v : Fin 12 => univ.filter fun i : Fin 5 =>
    ∀ A : ↑(T L), v ∈ A.val → c A ≠ i ∧ univ \ A.val ⊆ S i
  have hsize (a) (ha : a ∈ L) : 2 ≤ a.card ∧ a.card ≤ 3 := ⟨hmin a ha, hmax a ha⟩
  have hcards : 36 ≤ L.card ∧ 7 ≤ (T L).card ∧ (T L).card ≤ 15 ∧ ((T L).biUnion id).card = 12 :=
    ⟨h36, h7, h15, hfull⟩
  have hh₁ := h₁ L M c hsize hlin hcover hcards hno4 hp.1 hp.2.1 hc h9
  have hh₂ := h₂ L M c hsize hlin hcover hcards hno4 hp.1 hp.2.1 hc h9
  have hh₃ := h₃ L M c hsize hlin hcover hcards hno4 hp.1 hp.2.1 hc h9
  have hh₄ := h₄ L M c hsize hlin hcover hcards hno4 hp.1 hp.2.1 hc h9
  have hseed : ∃ (f : ↑(T M) → Fin 5) (N : Fin 5 → Finset (Finset (Fin 12))),
      let E := P M \ univ.biUnion N
      (∀ A D, A ≠ D → (A.val ∩ D.val).Nonempty → f A ≠ f D) ∧
      (∀ i, N i ⊆ P M) ∧
      (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
      (∀ (A : ↑(T M)) e, e ∈ N (f A) → Disjoint A.val e) ∧
      (∀ v, d E v ≤ 7) ∧
      ∀ U ⊆ univ.filter (fun v => d E v = 7), U.Nonempty →
        ∃ x ∈ U, (E.filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U)).card ≤ 1 := by
    by_cases hb : (∃ v : Fin 12, d (P L) v = 9 ∧ 2 ≤ (B v).card)
    · exact hh₁ hb
    by_cases ht : (∃ A : ↑(T L), V ⊆ A.val)
    · exact hh₂ hb ht
    by_cases hl : (5 ≤ V.card ∨ (∃ A : ↑(T L), A.val ⊆ V) ∨ (V.card = 4 ∧ ∃ j : Fin 5, Disjoint V (S j) ∧
    ∀ i, i ≠ j → (V ∩ S i).card = 1))
    · exact hh₃ hb ht hl
    exact hh₄ ht (Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => hl (Or.inl h)))
      (fun A hA => hl (Or.inr (Or.inl ⟨A, hA⟩))) (fun h => hl (Or.inr (Or.inr h)))
  obtain ⟨f, N, hf, hN, hm, ha, hd, hF⟩ := hseed
  refine ⟨f, N, hf, ?_⟩
  constructor
  · constructor
    · exact hN
    · exact hm
    · exact ha
  · exact hd
  intro U hU hne
  obtain ⟨x, hx, hbound⟩ := hF U hU hne
  refine ⟨x, hx, ?_⟩
  have heq : ((P M \ univ.biUnion N).filter
      (fun e => ∃ v ∈ e, 7 < d (P M) v)).filter (fun e => x ∈ e ∧ e ⊆ U) =
      (P M \ univ.biUnion N).filter (fun e => (∃ v ∈ e, 7 < d (P M) v) ∧ x ∈ e ∧ e ⊆ U) := by
    rw [filter_filter]
  change (((P M \ univ.biUnion N).filter
    (fun e => ∃ v ∈ e, 7 < d (P M) v)).filter (fun e => x ∈ e ∧ e ⊆ U)).card ≤ 1
  rw [heq]
  exact hbound

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
