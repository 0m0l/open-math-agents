import OMAStatements.S_mo_368779
import Mathlib

open OMA.S_mo_368779 hiding Path

theorem OMA.solution : type_of% @OMA.S_mo_368779.main := by

  intro n N A B hA hB hc hn
  classical
  have reach_iff : ∀ (E : Edges n) a b, reach E a b = true ↔ OMA.S_mo_368779.Path E a b := by
    intro E a b
    unfold reach OMA.S_mo_368779.Path
    rw [List.all_eq_true]
    constructor
    · intro h
      have hS : ∀ S : Finset (Fin n), S ∈ (List.finRange n).sublists.map List.toFinset := by
        intro S
        rw [List.mem_map]
        refine ⟨(List.finRange n).filter (· ∈ S), ?_, ?_⟩
        · rw [List.mem_sublists]; exact List.filter_sublist
        · ext x; simp
      have := h _ (hS (Finset.univ.filter fun x => Relation.ReflTransGen (fun a b => (a, b) ∈ E) a x))
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this ⟨Relation.ReflTransGen.refl, fun x y hx hxy => hx.tail hxy⟩
    · intro h S _
      simp only [decide_eq_true_eq]
      rintro ⟨ha, hcl⟩
      induction h with
      | refl => exact ha
      | tail _ hxy ih => exact hcl _ _ ih hxy
  have cand_iff : ∀ E : Edges n, E ∈ candidates A B N ↔ Feasible A B N E := by
    intro E
    unfold candidates
    rw [List.mem_filter]
    have hS : E ∈ (((List.finRange n).product (List.finRange n)).sublists.map List.toFinset) := by
      rw [List.mem_map]
      refine ⟨((List.finRange n).product (List.finRange n)).filter (· ∈ E), ?_, ?_⟩
      · rw [List.mem_sublists]; exact List.filter_sublist
      · ext x
        obtain ⟨x1, x2⟩ := x
        simp
    simp only [hS, true_and, decide_eq_true_eq, Feasible, reach_iff]
    have hf : ∀ (E : Edges n) b a, reach E b a = false ↔ ¬ OMA.S_mo_368779.Path E b a := fun E b a => by
      rw [← reach_iff]; simp
    simp only [hf]
  have score_eq : ∀ E : Edges n, score E = interactions E := by
    intro E
    unfold score interactions
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [reach_iff, OMA.S_mo_368779.Path]
  refine ⟨?_, ?_⟩
  · unfold best
    rw [List.argmax_eq_none, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h ⟨E, hE⟩
      exact h E ((cand_iff E).2 hE)
    · intro h E hE
      exact h ⟨E, (cand_iff E).1 hE⟩
  · intro E hE
    have hm := List.argmax_mem hE
    refine ⟨(cand_iff E).1 hm, fun F hF => ?_⟩
    rw [← score_eq, ← score_eq]
    exact List.le_of_mem_argmax ((cand_iff F).2 hF) hE
