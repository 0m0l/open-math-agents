import OMAReductions.R_Erdos954_erdos_954_R1_H2_R2

-- Step Erdos954.erdos_954.R1.H2.R2.H1: hypothesis H1 of reduction Erdos954.erdos_954.R1.H2.R2
-- Credit: @survexman
-- H1 := ∀ (x t : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),     (∀ i j : ℕ, 0 < i → i ≤ j → rosen i + rosen j ≤ x → (i,j) ∈ S) →     Set.InjOn f S →     (solutionCount x - x) ^ (t+1) ≤ 3 ^ (t+1) *       ∑ p ∈ S, (Nat.dist (f p) (rosen p.1 + rosen p.2)) ^ t
-- Proof: the reduction file proves this hypothesis as the public lemma `inverse_bound`.

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R1_H2_R2.H1 :=
  OMA.R_Erdos954_erdos_954_R1_H2_R2.inverse_bound
