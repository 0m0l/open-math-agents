import OMAStatements.S_mo_460203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor
  · intro η hN
    obtain ⟨hA, hB, hC⟩ := hN
    have h1 : ∃ k, η 0 1 1 (fun _ => Sum.inl 0) = Sum.inl k := by
      have e := hC 0 1 0 1 Fin.elim0 (fun _ => Sum.inl 0)
      rcases h0 : η 0 1 0 (fun _ => Sum.inl 0) with k | k
      · exact ⟨_, by rw [h0] at e; exact e⟩
      · exact (k Fin.elim0).elim0
    have h2 : ∃ k, η 0 1 1 (fun _ => Sum.inr 0) = Sum.inr k := by
      have e := hB 0 0 1 1 Fin.elim0 (fun _ => Sum.inr 0)
      rcases h0 : η 0 0 1 (fun _ => Sum.inr 0) with k | k
      · exact (k Fin.elim0).elim0
      · exact ⟨_, by rw [h0] at e; exact e⟩
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    have e1 := hA 0 1 1 1 Fin.elim0 (fun _ => Sum.inl 0)
    have e2 := hA 0 1 1 1 Fin.elim0 (fun _ => Sum.inr 0)
    rw [hk1] at e1
    rw [hk2] at e2
    have hX : ∀ g g' : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 1, η 1 1 1 g = η 1 1 1 g' :=
      fun g g' => congrArg _ (funext fun h => (h 0).elim0)
    have := e1.symm.trans ((hX _ _).trans e2)
    simp at this
  · intro η hN
    obtain ⟨hA, hB, hC⟩ := hN
    have h1 : ∃ k, η 1 1 1 (fun _ => Sum.inl 0) = Sum.inl k := by
      have e := hC 1 1 0 1 Fin.elim0 (fun _ => Sum.inl 0)
      rcases h0 : η 1 1 0 (fun _ => Sum.inl 0) with k | k
      · exact ⟨_, by rw [h0] at e; exact e⟩
      · exact (k id).elim0
    have h2 : ∃ k, η 1 1 1 (fun _ => Sum.inr 0) = Sum.inr k := by
      have e := hA 0 1 1 1 Fin.elim0 (fun _ => Sum.inr 0)
      rcases h0 : η 0 1 1 (fun _ => Sum.inr 0) with k | k
      · exact (k Fin.elim0).elim0
      · exact ⟨_, by rw [h0] at e; exact e⟩
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    have e1 := hB 1 0 1 1 Fin.elim0 (fun _ => Sum.inl 0)
    have e2 := hB 1 0 1 1 Fin.elim0 (fun _ => Sum.inr 0)
    rw [hk1] at e1
    rw [hk2] at e2
    have hX : ∀ g g' : (Fin 1 → Fin 0) → Fin 1 ⊕ Fin 1, η 1 0 1 g = η 1 0 1 g' :=
      fun g g' => congrArg _ (funext fun h => (h 0).elim0)
    have := e1.symm.trans ((hX _ _).trans e2)
    simp at this
