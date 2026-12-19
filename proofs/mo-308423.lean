import OMAStatements.S_mo_308423
import Mathlib

open OMA.S_mo_308423

namespace OMA

private lemma tree_on_singleton (c : Fin 3) :
    ∃ T : SimpleGraph {u // u ∈ ({c} : Finset (Fin 3))},
      T ≤ (⊥ : SimpleGraph (Fin 3)).induce (({c} : Finset (Fin 3)) : Set (Fin 3)) ∧ T.IsTree := by
  refine ⟨⊥, bot_le, ?_⟩
  exact SimpleGraph.IsTree.of_subsingleton

private lemma independent_of_mem_singletons {A B : Finset (Fin 3)} {a b : Fin 3}
    (hab : a ≠ b) (hA : A ⊆ {a}) (hB : B ⊆ {b}) :
    independent (⊥ : SimpleGraph (Fin 3)) A B := by
  refine ⟨{a}, {b}, hA, hB, ?_, tree_on_singleton a, tree_on_singleton b⟩
  rw [Finset.disjoint_singleton]
  simp [hab]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  refine ⟨3, ⊥, {0, 1}, {2}, ?_, ?_, ?_⟩
  · simp
  · intro h
    rcases h with ⟨U, V, hAU, hBV, hUV, TU, TV⟩
    rcases TU with ⟨T, hTle, htree⟩
    have h0U : (0 : Fin 3) ∈ U := hAU (by simp)
    have h1U : (1 : Fin 3) ∈ U := hAU (by simp)
    haveI : Nontrivial {u // u ∈ U} :=
      ⟨⟨⟨0, h0U⟩, ⟨1, h1U⟩, by simp⟩⟩
    obtain ⟨u, hadj⟩ := htree.connected.preconnected.exists_adj_of_nontrivial ⟨0, h0U⟩
    have hb : (⊥ : SimpleGraph (Fin 3)).Adj (0 : Fin 3) u.1 := hTle hadj
    simp at hb
  · intro A' hA B' hB hcard
    have hcases : B' = ∅ ∨ B' = {2} := Finset.subset_singleton_iff.mp hB
    rcases hcases with rfl | rfl
    · have hAempty : A' = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa using hcard
      subst A'
      exact OMA.independent_of_mem_singletons (a := 0) (b := 2) (by decide) (by simp) (by simp)
    · have hAcard : A'.card = 1 := by simpa using hcard
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAcard
      have ha2 : a ≠ 2 := by
        intro h
        subst a
        have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hA (by simp)
        simp at this
      exact OMA.independent_of_mem_singletons (a := a) (b := 2) ha2 (by simp) (by simp)


