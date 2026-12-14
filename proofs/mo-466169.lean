import OMAStatements.S_mo_466169
import Mathlib

namespace OMA.P466169
open OMA.S_mo_466169

theorem edge_min {n : ℕ} (S : Finset (Finset (Fin n))) (u v : Finset (Fin n))
    (hu : u ∈ S) (hv : v ∈ S) (h : dirEdge u v) :
    1 ≤ min (maxInDeg S) (maxOutDeg S) := by
  have h1 : 1 ≤ inDeg S v := by
    unfold inDeg
    apply Finset.one_le_card.mpr
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
  have h2 : 1 ≤ outDeg S u := by
    unfold outDeg
    apply Finset.one_le_card.mpr
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
  have h3 : inDeg S v ≤ maxInDeg S := Finset.le_sup (f := inDeg S) hv
  have h4 : outDeg S u ≤ maxOutDeg S := Finset.le_sup (f := outDeg S) hu
  omega

theorem part1 (n : ℕ) (hn : 1 ≤ n) (S : Finset (Finset (Fin n)))
    (hS : 2 ^ (n - 1) < S.card) : 1 ≤ min (maxInDeg S) (maxOutDeg S) := by
  let i0 : Fin n := ⟨0, hn⟩
  let t : Finset (Finset (Fin n)) := (Finset.univ.erase i0).powerset
  have ht : t.card = 2 ^ (n - 1) := by
    simp [t, Finset.card_powerset, Finset.card_erase_of_mem]
  have hmap : ∀ A ∈ S, A.erase i0 ∈ t := by
    intro A _
    simp only [t, Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, Finset.mem_univ _⟩
  obtain ⟨A, hA, B, hB, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (ht ▸ hS) hmap
  by_cases ha : i0 ∈ A <;> by_cases hb : i0 ∈ B
  · exact absurd (by rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, heq]) hne
  · apply edge_min S B A hB hA
    refine ⟨i0, hb, ?_⟩
    rw [← Finset.insert_erase ha, heq, Finset.erase_eq_of_notMem hb]
  · apply edge_min S A B hA hB
    refine ⟨i0, ha, ?_⟩
    rw [← Finset.insert_erase hb, ← heq, Finset.erase_eq_of_notMem ha]
  · exact absurd (by rw [← Finset.erase_eq_of_notMem ha, ← Finset.erase_eq_of_notMem hb, heq]) hne

theorem part2 (n : ℕ) (hn : 1 ≤ n) : ∃ S : Finset (Finset (Fin n)),
    S.card = 2 ^ (n - 1) + 1 ∧ min (maxInDeg S) (maxOutDeg S) = 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  let E : Finset (Finset (Fin n)) := Finset.univ.filter (fun A => A.card % 2 ≠ n % 2)
  let E' : Finset (Finset (Fin n)) := Finset.univ.filter (fun A => ¬ (A.card % 2 ≠ n % 2))
  let g : Finset (Fin n) → Finset (Fin n) := fun A => if i0 ∈ A then A.erase i0 else insert i0 A
  have hgc : ∀ A, (g A).card % 2 ≠ A.card % 2 := by
    intro A
    by_cases h : i0 ∈ A
    · simp only [g, h, if_true]
      rw [Finset.card_erase_of_mem h]
      have := Finset.card_pos.mpr ⟨i0, h⟩
      omega
    · simp only [g, h, if_false]
      rw [Finset.card_insert_of_notMem h]
      omega
  have hgg : ∀ A, g (g A) = A := by
    intro A
    by_cases h : i0 ∈ A
    · simp [g, h, Finset.insert_erase h]
    · simp [g, h]
  have hEE : E.card = E'.card := by
    apply Finset.card_nbij' g g
    · intro A hA
      simp only [E, E', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      have := hgc A
      omega
    · intro A hA
      simp only [E, E', Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      have := hgc A
      omega
    · intro A _
      exact hgg A
    · intro A _
      exact hgg A
  have hsum : E.card + E'.card = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [Finset.card_univ, Fintype.card_finset]
  have hE : E.card = 2 ^ (n - 1) := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have huE : (Finset.univ : Finset (Fin n)) ∉ E := by
    simp [E]
  refine ⟨insert Finset.univ E, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem huE, hE]
  · have hcard : 2 ^ (n - 1) < (insert Finset.univ E).card := by
      rw [Finset.card_insert_of_notMem huE, hE]
      omega
    have h1 := part1 n hn _ hcard
    have h2 : maxOutDeg (insert Finset.univ E) ≤ 1 := by
      unfold maxOutDeg
      apply Finset.sup_le
      intro v hv
      unfold outDeg
      calc _ ≤ ({Finset.univ} : Finset (Finset (Fin n))).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_insert] at hw
            obtain ⟨hwS, i, hi, rfl⟩ := hw
            simp only [Finset.mem_singleton]
            rcases hwS with h | h
            · exact h
            · exfalso
              rcases Finset.mem_insert.mp hv with hv' | hv'
              · subst hv'
                exact hi (Finset.mem_univ i)
              · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at h hv'
                rw [Finset.card_insert_of_notMem hi] at h
                omega
        _ = 1 := Finset.card_singleton _
    omega

end OMA.P466169

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n hn
  exact ⟨OMA.P466169.part1 n hn, OMA.P466169.part2 n hn⟩

