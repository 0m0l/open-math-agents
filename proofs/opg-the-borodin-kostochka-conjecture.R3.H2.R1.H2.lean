import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1

namespace BKCriticalWitness

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def PC (G : SimpleGraph V) {k : ℕ} (S : Finset V) (c : V → Fin k) : Prop := ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b
private structure Critical4 (J : SimpleGraph V) (S : Finset V) : Prop where
  noColor : ∀ c : V → Fin 4, ¬ PC J S c
  vertexMinimal : ∀ A ⊆ S, A ≠ S → ∃ c : V → Fin 4, PC J A c
  edgeMinimal : ∀ K : SimpleGraph V, K ≤ J →
    (∃ a ∈ S, ∃ b ∈ S, J.Adj a b ∧ ¬ K.Adj a b) → ∃ c : V → Fin 4, PC K S c

private lemma exists_critical_witness {X : Finset V} (hX : ¬ ∃ c : V → Fin 4, PC G X c) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (S : Finset V),
      Critical4 J S ∧ J ≤ G ∧ S ⊆ X := by
  classical
  let bad := {S : Finset V | S ⊆ X ∧ ¬ ∃ c : V → Fin 4, PC G S c}
  obtain ⟨S,⟨hS,hNo⟩,hMin⟩ := Set.exists_min_image bad Finset.card (Set.toFinite _) ⟨X,Subset.rfl,hX⟩
  let graphs := {J : SimpleGraph V | J ≤ G ∧ ¬ ∃ c : V → Fin 4, PC J S c}
  have hFin : graphs.Finite := Set.toFinite _
  obtain ⟨J,⟨hJG,hJNo⟩,hEdgeMin⟩ := Set.exists_min_image graphs (fun K => (K.edgeSet).ncard)
    hFin ⟨G,le_rfl,hNo⟩
  refine ⟨J,Classical.decRel _,S,⟨fun c h => hJNo ⟨c,h⟩,?_,?_⟩,hJG,hS⟩
  · intro A hAS hNe
    by_contra hn
    have hNG : ¬ ∃ c : V → Fin 4, PC G A c := fun ⟨c,hc⟩ => hn ⟨c,fun v hv w hw he => hc v hv w hw (hJG he)⟩
    exact (not_le_of_gt (card_lt_card (ssubset_of_subset_of_ne hAS hNe)))
      (hMin A ⟨hAS.trans hS,hNG⟩)
  · intro K hK hNe
    by_contra hn
    obtain ⟨a,ha,b,hb,hAdj,hNot⟩ := hNe
    have hSub : K.edgeSet ⊂ J.edgeSet := ssubset_of_subset_of_ne
      (SimpleGraph.edgeSet_mono hK) (fun he => hNot (by
        have hE : s(a,b) ∈ J.edgeSet := hAdj
        exact (show s(a,b) ∈ K.edgeSet from he.symm ▸ hE)))
    exact (not_le_of_gt (Set.ncard_lt_ncard hSub)) (hEdgeMin K ⟨hK.trans hJG,hn⟩)

end BKCriticalWitness

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1.H2 := by
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1.H2]
  intro V _ _ G X hX
  obtain ⟨J, _, S, hCrit, hJG, hSX⟩ := BKCriticalWitness.exists_critical_witness hX
  refine ⟨J, hJG, S, hSX, ?_, ?_, hCrit.edgeMinimal⟩
  · rintro ⟨c, hc⟩
    exact hCrit.noColor c hc
  · intro A hA
    exact hCrit.vertexMinimal A hA.le hA.ne
