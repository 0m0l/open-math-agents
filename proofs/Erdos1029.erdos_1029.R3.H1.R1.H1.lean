import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1

/-!
Proof of the critical-witness and asymmetric alteration step H1.
This does not prove the amplification hypothesis H2 or Erdős Problem 1029.
Credit: @bouchetcyril-commits.

The target reduction is by @alpofreely (PR135785).
The hitting-set lemma and vertex-deletion construction below adapt @Saschadss's
`exists_hitting_set` and `exists_cliqueFree_of_bad_cliques` in
`reductions/Erdos1029.erdos_1029.R2.lean`, from equal clique sizes to independent a,b.
The extremal-witness lemmas reuse @Saschadss's `forcesClique_choose` and
`le_classicalRamsey_diag` in the imported ancestor R3.
Finite Ramsey theory: Erdős–Szekeres (1935), pp.464–467,
https://www.numdam.org/item/CM_1935__2__463_0/ .
-/

namespace RamseyAlteration

open Finset SimpleGraph
open scoped Classical

-- Adapted from Saschadss's exists_hitting_set in Erdos1029.erdos_1029.R2.
private lemma exists_hitting_set {α : Type*} (bad : Finset (Finset α))
    (hne : ∀ S ∈ bad, S.Nonempty) :
    ∃ hit : Finset α, hit.card ≤ bad.card ∧ ∀ S ∈ bad, ∃ v ∈ hit, v ∈ S := by
  induction bad using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp⟩
  | @insert S bad hS ih =>
    obtain ⟨hit, hcard, hhit⟩ := ih (fun T hT => hne T (mem_insert_of_mem hT))
    obtain ⟨v, hv⟩ := hne S (mem_insert_self S bad)
    refine ⟨insert v hit, ?_, ?_⟩
    · calc
        (insert v hit).card ≤ hit.card + 1 := card_insert_le v hit
        _ ≤ bad.card + 1 := Nat.add_le_add_right hcard 1
        _ = (insert S bad).card := (card_insert_of_notMem hS).symm
    · intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact ⟨v, mem_insert_self v hit, hv⟩
      · obtain ⟨w, hw, hwT⟩ := hhit T hT
        exact ⟨w, mem_insert_of_mem hw, hwT⟩

-- Asymmetric extension of Saschadss's diagonal deletion argument in the same R2.
theorem exists_cliqueFree_asymmetric {M a b B : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G : SimpleGraph (Fin M))
    (hbad : (((univ : Finset (Fin M)).powersetCard a).filter
        (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
      (((univ : Finset (Fin M)).powersetCard b).filter
        (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    ∃ H : SimpleGraph (Fin (M - B)), H.CliqueFree a ∧ Hᶜ.CliqueFree b := by
  let red := ((univ : Finset (Fin M)).powersetCard a).filter
    (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))
  let blue := ((univ : Finset (Fin M)).powersetCard b).filter
    (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))
  let bad := red ∪ blue
  have hne : ∀ S ∈ bad, S.Nonempty := by
    intro S hS
    rcases mem_union.mp hS with hS | hS
    · have hcard : S.card = a := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      exact card_pos.mp (by omega)
    · have hcard : S.card = b := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      exact card_pos.mp (by omega)
  obtain ⟨hit, hcard, hhit⟩ := exists_hitting_set bad hne
  have hhitB : hit.card ≤ B :=
    hcard.trans ((card_union_le red blue).trans hbad)
  let keep : Finset (Fin M) := univ \ hit
  have hkeep : M - B ≤ keep.card := by
    have hcard : keep.card = M - hit.card := by
      simp [keep, card_sdiff]
    omega
  let e : Fin (M - B) ↪ Fin M := (Fin.castLEEmb hkeep).trans
    (keep.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have he : ∀ x : Fin (M - B), e x ∈ keep :=
    fun x => (keep.equivFin.symm (Fin.castLEEmb hkeep x)).property
  let H := G.comap e
  refine ⟨H, ?_, ?_⟩
  · intro T hT
    let S := T.image e
    have hc : S.card = a := by
      rw [card_image_of_injective T e.injective, hT.2]
    have hcl : G.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact hT.1 hx hy (fun h => huv (congrArg e h))
    have hS : S ∈ bad := mem_union_left _
      (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hc⟩, hcl⟩)
    obtain ⟨v, hvhit, hvS⟩ := hhit S hS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hvS
    exact (mem_sdiff.mp (he x)).2 hvhit
  · intro T hT
    let S := T.image e
    have hc : S.card = b := by
      rw [card_image_of_injective T e.injective, hT.2]
    have hcl : Gᶜ.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have hadj : Hᶜ.Adj x y := hT.1 hx hy (fun h => huv (congrArg e h))
      exact (G.compl_adj _ _).mpr ⟨huv, ((H.compl_adj _ _).mp hadj).2⟩
    have hS : S ∈ bad := mem_union_right _
      (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hc⟩, hcl⟩)
    obtain ⟨v, hvhit, hvS⟩ := hhit S hS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hvS
    exact (mem_sdiff.mp (he x)).2 hvhit

end RamseyAlteration

namespace RamseyAlteration

open SimpleGraph
open OMA.R_Erdos1029_erdos_1029_R3
open scoped Classical

-- Uses the diagonal Ramsey finiteness lemmas from @Saschadss's accepted R3.
lemma exists_counterexample_at_pred (a : ℕ) (ha : 1 ≤ a) :
    1 ≤ classicalRamsey a a ∧
      ∃ G : SimpleGraph (Fin (classicalRamsey a a - 1)),
        G.CliqueFree a ∧ Gᶜ.CliqueFree a := by
  have hR : 1 ≤ classicalRamsey a a := ha.trans (le_classicalRamsey_diag ha)
  refine ⟨hR, ?_⟩
  by_contra hnone
  have hforce : ∀ G : SimpleGraph (Fin (classicalRamsey a a - 1)),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a) := by
    intro G hG
    exact hnone ⟨G, hG⟩
  have heq : classicalRamsey a a = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} := by
    simp only [classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  have hle : sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} ≤ classicalRamsey a a - 1 :=
    Nat.sInf_le hforce
  rw [← heq] at hle
  omega

lemma lt_classicalRamsey_of_counterexample {n a b : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree a ∧ Gᶜ.CliqueFree b) :
    n < classicalRamsey a b := by
  have heq : classicalRamsey a b = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} := by
    simp only [classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  have hnonempty : {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)}.Nonempty := by
    refine ⟨((max a b + max a b).choose (max a b)), ?_⟩
    intro G h
    exact forcesClique_choose (max a b) G
      ⟨CliqueFree.mono (le_max_left a b) h.1,
        CliqueFree.mono (le_max_right a b) h.2⟩
  have hmem : classicalRamsey a b ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} :=
    heq ▸ Nat.sInf_mem hnonempty
  by_contra hlt
  have hle : classicalRamsey a b ≤ n := by omega
  obtain ⟨G, hGa, hGb⟩ := hG
  let e : Fin (classicalRamsey a b) ↪ Fin n := Fin.castLEEmb hle
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hmem H ⟨hGa.comap f.isContained, hGb.comap f.complEquiv.isContained⟩

end RamseyAlteration


theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  refine ⟨RamseyAlteration.exists_counterexample_at_pred, ?_⟩
  intro M B a b G ha hb hbad
  exact RamseyAlteration.lt_classicalRamsey_of_counterexample
    (RamseyAlteration.exists_cliqueFree_asymmetric ha hb G hbad)
