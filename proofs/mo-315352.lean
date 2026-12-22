import OMAStatements.S_mo_315352
import Mathlib

namespace OMA.W271

open OMA.S_mo_315352

theorem fst_eq : ∀ (xs : List ℤ), ∀ p ∈ bySum xs, p.1 = p.2.sum
  | [] => by
    intro p hp
    simp [bySum] at hp
    subst hp
    rfl
  | a :: xs => by
    intro p hp
    simp only [bySum] at hp
    rcases List.mem_merge.mp hp with h | h
    · exact fst_eq xs p h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simp [fst_eq xs q hq]

theorem sorted : ∀ (xs : List ℤ), (bySum xs).Pairwise (fun u v => decide (u.1 ≤ v.1) = true)
  | [] => by simp [bySum]
  | a :: xs => by
    simp only [bySum]
    apply List.pairwise_merge
    · intro u v w h1 h2
      simp only [decide_eq_true_eq] at *
      exact le_trans h1 h2
    · intro u v
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    · exact sorted xs
    · rw [List.pairwise_map]
      refine (sorted xs).imp ?_
      intro u v h
      simp only [decide_eq_true_eq] at *
      linarith

theorem perm : ∀ (xs : List ℤ), ((bySum xs).map Prod.snd).Perm xs.sublists'
  | [] => by simp [bySum]
  | a :: xs => by
    simp only [bySum]
    rw [List.sublists'_cons]
    refine ((List.merge_perm_append _).map Prod.snd).trans ?_
    rw [List.map_append, List.map_map]
    refine (perm xs).append ?_
    have : (Prod.snd ∘ fun (x : ℤ × List ℤ) => (a + x.1, a :: x.2)) = List.cons a ∘ Prod.snd := by
      funext x
      rfl
    rw [this, ← List.map_map]
    exact (perm xs).map _

end OMA.W271

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  refine ⟨?_, ?_⟩
  · exact ((OMA.W271.perm xs).filter _).trans ((List.sublists_perm_sublists' xs).filter _).symm
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    refine (OMA.W271.sorted xs).imp_of_mem ?_
    intro u v hu hv h
    simp only [decide_eq_true_eq] at h
    rw [← OMA.W271.fst_eq xs u hu, ← OMA.W271.fst_eq xs v hv]
    exact h
