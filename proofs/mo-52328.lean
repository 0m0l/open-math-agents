import OMAStatements.S_mo_52328
import Mathlib

namespace OMA.H52328
open OMA.S_mo_52328 FirstOrder FirstOrder.Language

theorem X : type_of% @OMA.S_mo_52328.main := by
  intro L _ T _ _
  constructor
  · rintro ⟨A, hTA, hAs, e, rfl⟩
    refine ⟨{e}, fun F W hF => ⟨e, Finset.mem_singleton_self e, hF.trans hTA, hAs.mono Set.inter_subset_left⟩⟩
  · rintro ⟨C, hC⟩
    by_contra hne
    have key : ∀ e ∈ C, ∃ F W : Finset L.Sentence, ((↑F : L.Theory) ⊆ T) ∧
        ¬(((↑F : L.Theory) ⊆ listed e) ∧ ((listed e : L.Theory) ∩ ↑W).IsSatisfiable) := by
      intro e _
      by_cases h1 : T ⊆ listed e
      · have h2 : ¬ (listed e : L.Theory).IsSatisfiable := fun hs => hne ⟨listed e, h1, hs, e, rfl⟩
        rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at h2
        push_neg at h2
        obtain ⟨W, hW, hWs⟩ := h2
        refine ⟨∅, W, by simp, fun ⟨_, hs⟩ => hWs ?_⟩
        rwa [Set.inter_eq_right.2 hW] at hs
      · obtain ⟨φ, hφT, hφ⟩ := Set.not_subset.1 h1
        exact ⟨{φ}, ∅, by simpa using hφT, fun ⟨h, _⟩ => hφ (h (by simp))⟩
    choose! F W hF hFW using key
    classical
    obtain ⟨e, he, h1, h2⟩ := hC (C.biUnion F) (C.biUnion W) (by
      intro φ hφ
      simp only [Finset.coe_biUnion, Set.mem_iUnion] at hφ
      obtain ⟨e, he, hφ⟩ := hφ
      exact hF e he hφ)
    apply hFW e he
    refine ⟨fun φ hφ => h1 ?_, h2.mono ?_⟩
    · simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨e, he, hφ⟩
    · apply Set.inter_subset_inter_right
      intro φ hφ
      simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨e, he, hφ⟩
end OMA.H52328

theorem OMA.solution : type_of% @OMA.S_mo_52328.main := OMA.H52328.X
