import OMAReductions.R_Erdos241_erdos_241_R1_H2_R3

-- Step Erdos241.erdos_241.R1.H2.R3.H1: hypothesis H1 of reduction Erdos241.erdos_241.R1.H2.R3
-- Credit: @survexman
-- H1 := ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ => (1:ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧     ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →     (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →       (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →     N ≤ A.card ^ 3 →     let L := A.card * (Nat.sqrt A.card + 1)     let W := fun z : ℤ => ∑ i ∈ range L, ∑ d ∈ A, ∑ j ∈ range L,       if (z : ZMod N) + i = (d : ZMod N) + j then (1:ℝ) else 0     (∑ a ∈ A, W a) ≤ ε N * (L:ℝ)^2

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R3.H1 := by
  exact OMA.R_Erdos241_erdos_241_R1_H2_R3.sparse_gaps

