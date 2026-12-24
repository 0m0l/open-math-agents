import OMAStatements.S_mo_362427
import Mathlib

-- Credit: @pankajarm

def OMA.c4Graph : SimpleGraph (Fin 4) where
  Adj a b := (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp at h⟩

instance OMA.c4Dec : DecidableRel OMA.c4Graph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val))

theorem OMA.c4_conn : OMA.c4Graph.Connected := by
  have h01 : OMA.c4Graph.Adj 0 1 := by decide
  have h12 : OMA.c4Graph.Adj 1 2 := by decide
  have h23 : OMA.c4Graph.Adj 2 3 := by decide
  have r : ∀ v, OMA.c4Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact SimpleGraph.Connected.mk (fun u v => (r u).symm.trans (r v))

theorem OMA.c4_flag : OMA.S_mo_362427.CircleFlag OMA.c4Graph ∧ OMA.c4Graph.edgeFinset.card = 4 := by
  refine ⟨⟨OMA.c4_conn, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · decide

theorem OMA.circle_lower (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : OMA.S_mo_362427.CircleFlag G) : 4 ≤ Fintype.card V ∧ 4 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨hc, hd, ht⟩ := h
  obtain ⟨v⟩ := hc.nonempty
  have hv : (G.neighborFinset v).card = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hd]
  obtain ⟨a, b, hab, hvab⟩ := Finset.card_eq_two.mp hv
  have hva : G.Adj v a := by
    rw [← SimpleGraph.mem_neighborFinset, hvab]; simp
  have hvb : G.Adj v b := by
    rw [← SimpleGraph.mem_neighborFinset, hvab]; simp
  have ha : 1 < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd]; norm_num
  obtain ⟨c, hc', hcv⟩ := Finset.exists_mem_ne ha v
  have hac : G.Adj a c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc'
  have hcb : c ≠ b := by
    rintro rfl
    exact ht v a c hva hac hvb.symm
  have hca : c ≠ a := fun e => G.irrefl (e ▸ hac)
  have hva' : v ≠ a := G.ne_of_adj hva
  have hvb' : v ≠ b := G.ne_of_adj hvb
  have hcard : 4 ≤ Fintype.card V := by
    have : ({v, a, b, c} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
      · simp [hab, hca.symm]
      · simp [hva', hvb', hcv.symm]
    rw [← this]
    exact Finset.card_le_univ _
  refine ⟨hcard, ?_⟩
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

theorem OMA.solution : type_of% @OMA.S_mo_362427.main :=
  ⟨⟨OMA.c4Graph, OMA.c4Dec, OMA.c4_flag⟩, fun V _ G _ h => OMA.circle_lower V G h⟩
