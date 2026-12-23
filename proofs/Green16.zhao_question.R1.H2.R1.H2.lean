import OMAReductions.R_Green16_zhao_question_R1_H2_R1

/-!
# Green16.zhao_question.R1.H2.R1.H2: Turán's theorem in clique form

For `E` a set of increasing pairs in `A` there is a clique `B ⊆ A` with
`|A|² ≤ |B| (|A|² - 2|E|)`. Take the graph on `A` whose edges are the pairs of `E`, let `r` be its
clique number and `B` a maximum clique. The graph is `K_{r+1}`-free, so by Turán's theorem
(Mathlib: `IsTuranMaximal`, `nonempty_iso_turanGraph`, `mul_card_edgeFinset_turanGraph_le`)
`2 r |E| ≤ (r - 1) |A|²`, which rearranges to the claim.
-/

open Finset SimpleGraph

namespace OMA.P_Green16_zhao_question_R1_H2_R1_H2

/-- Turán: an `r + 1`-clique-free graph on `n` vertices has `2 r e ≤ (r - 1) n²`. -/
lemma turan_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (cf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  obtain ⟨H, _, maxH⟩ := exists_isTuranMaximal (V := V) hr
  have h1 : #G.edgeFinset ≤ #H.edgeFinset := maxH.2 cf
  have h2 : #H.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset :=
    maxH.nonempty_iso_turanGraph.some.card_edgeFinset_eq
  have h3 := mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := r)
  calc 2 * r * #G.edgeFinset ≤ 2 * r * #H.edgeFinset := by gcongr
    _ = 2 * r * #(turanGraph (Fintype.card V) r).edgeFinset := by rw [h2]
    _ ≤ _ := h3

end OMA.P_Green16_zhao_question_R1_H2_R1_H2

open OMA.P_Green16_zhao_question_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R1.H2 := by
  classical
  intro A E hE
  let G : SimpleGraph A := SimpleGraph.fromRel (fun a b : A => ((a : ℕ), (b : ℕ)) ∈ E)
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  set r := G.cliqueNum with hr_def
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.2
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
    have hne : a' ≠ b' := by
      intro h
      rw [h] at hab
      exact lt_irrefl _ hab
    have hadj : G.Adj a' b' := hs.isClique (mem_coe.mpr ha') (mem_coe.mpr hb') hne
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h
    · exact absurd (hE _ h).2.2 (by simp only [Function.Embedding.subtype_apply] at hab ⊢; omega)
  · rw [card_map, hs.card_eq]
    -- |E| ≤ number of edges of G
    have hcardE : #E ≤ #G.edgeFinset := by
      rw [← card_attach (s := E)]
      refine Finset.card_le_card_of_injOn
        (fun p => s(⟨p.1.1, (hE p.1 p.2).1⟩, ⟨p.1.2, (hE p.1 p.2).2.1⟩)) ?_ ?_
      · intro p _
        simp only [mem_coe, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        refine ⟨?_, Or.inl p.2⟩
        intro h
        have := congrArg Subtype.val h
        have hlt := (hE p.1 p.2).2.2
        simp only at this
        omega
      · intro p _ q _ hpq
        simp only at hpq
        rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := congrArg Subtype.val h1
          have e2 := congrArg Subtype.val h2
          simp only at e1 e2
          exact Subtype.ext (Prod.ext e1 e2)
        · have e1 := congrArg Subtype.val h1
          have e2 := congrArg Subtype.val h2
          simp only at e1 e2
          have hp := (hE p.1 p.2).2.2
          have hq := (hE q.1 q.2).2.2
          omega
    have hn : Fintype.card A = #A := Fintype.card_coe A
    by_cases hA : #A = 0
    · rw [hA]
      simp
    have hr : 0 < r := by
      obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hA)
      have hc : G.IsClique (({⟨a, ha⟩} : Finset A) : Set A) := by
        rw [coe_singleton]
        exact isClique_singleton _
      have := hc.card_le_cliqueNum
      rw [card_singleton] at this
      omega
    have cf : G.CliqueFree (r + 1) := by
      intro t ht
      have h1 := ht.isClique.card_le_cliqueNum
      rw [ht.card_eq] at h1
      omega
    have hT := turan_bound G hr cf
    rw [hn] at hT
    have hT' : 2 * r * #E ≤ (r - 1) * #A ^ 2 :=
      le_trans (Nat.mul_le_mul_left _ hcardE) hT
    have hle : 2 * #E ≤ #A ^ 2 := by
      have : (r - 1) * #A ^ 2 ≤ r * #A ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
      nlinarith
    zify [hle, show 1 ≤ r from hr] at hT' ⊢
    nlinarith
