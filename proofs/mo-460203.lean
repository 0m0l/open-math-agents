import OMAStatements.S_mo_460203
import Mathlib

open OMA.S_mo_460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor
  · rintro η ⟨hA, hB, hC⟩
    let z : Fin 0 → Fin 1 := Fin.elim0
    let g01 : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
    let g10 : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
    obtain ⟨k1, hk1⟩ : ∃ k, η 0 0 1 g01 = Sum.inr k := by
      rcases h : η 0 0 1 g01 with k | k
      · exact (k id).elim0
      · exact ⟨k, rfl⟩
    obtain ⟨k2, hk2⟩ : ∃ k, η 0 1 0 g10 = Sum.inl k := by
      rcases h : η 0 1 0 g10 with k | k
      · exact ⟨k, rfl⟩
      · exact (k id).elim0
    have e1 := hA 0 1 0 1 z g01
    have e2 := hA 0 1 1 0 z g10
    rw [hk1] at e1
    rw [hk2] at e2
    have e3 := hB 1 0 1 1 z (fun h => g01 (h ∘ z))
    have e4 := hC 1 1 0 1 z (fun h => g10 (h ∘ z))
    rw [e1] at e3
    rw [e2] at e4
    have heq : (fun h : Fin 1 → Fin 0 => Sum.map z id (g01 (h ∘ z))) =
        (fun h : Fin 1 → Fin 0 => Sum.map id z (g10 (h ∘ z))) :=
      funext fun h => (h 0).elim0
    rw [heq, e4] at e3
    simp at e3
  · rintro η ⟨hA, hB, hC⟩
    let z : Fin 0 → Fin 1 := Fin.elim0
    let g01 : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
    obtain ⟨k1, hk1⟩ : ∃ k, η 0 0 1 g01 = Sum.inr k := by
      rcases h : η 0 0 1 g01 with k | k
      · exact (k id).elim0
      · exact ⟨k, rfl⟩
    let g110 : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
    obtain ⟨k2, hk2⟩ : ∃ k, η 1 1 0 g110 = Sum.inl k := by
      rcases h : η 1 1 0 g110 with k | k
      · exact ⟨k, rfl⟩
      · exact (k id).elim0
    have e1 := hA 0 1 0 1 z g01
    rw [hk1] at e1
    have e2 := hB 1 0 1 0 z g110
    rw [hk2] at e2
    have e3 := hC 1 0 0 1 z (fun h => g110 (z ∘ h))
    rw [e2] at e3
    have heq : (fun h : Fin 1 → Fin 0 => Sum.map z id (g01 (h ∘ z))) =
        (fun h : Fin 1 → Fin 0 => Sum.map id z (g110 (z ∘ h))) :=
      funext fun h => (h 0).elim0
    rw [heq, e3] at e1
    simp at e1
