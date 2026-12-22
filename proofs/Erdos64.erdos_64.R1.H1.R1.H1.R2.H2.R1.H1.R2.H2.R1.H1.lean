import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R2.H2.R1
-- Credit: @edjez
-- H1 := ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),     G.Connected → (∀ v, G.degree v = 3) →     (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →     (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →     (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →     (¬ ∃ z : V, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v) →     ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →     (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →     ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),       3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

-- The hypotheses are contradictory: no vertex other than r shares its
-- neighbourhood, yet the statement then supplies such a vertex z.
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro V G _ _ r _ _ _ _ _ noTwin z hz twin _
  exact absurd ⟨z, hz, twin⟩ noTwin

