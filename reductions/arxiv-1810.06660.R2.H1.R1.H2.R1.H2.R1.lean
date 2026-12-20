import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R1

-- Reduction arxiv-1810.06660.R2.H1.R1.H2.R1.H2.R1 of step arxiv-1810.06660.R2.H1.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1_H2_R1

/-- Two equally large cliques with an arbitrary positive regular crossing graph. -/
def H1 : Prop := ∀ (n k m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → 0 < m → m ≤ k →
    ∀ e : Fin n ≃ Fin m ⊕ Fin m,
      (∀ a b, a ≠ b → G.Adj (e.symm (.inl a)) (e.symm (.inl b))) →
      (∀ a b, a ≠ b → G.Adj (e.symm (.inr a)) (e.symm (.inr b))) →
      G.lineGraph.Colorable k

/-- The remaining dense graphs have no balanced partition into two cliques. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → 16 ≤ n → n ≤ 2*k → Even n →
    (∀ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
      ¬ ∀ u v, G.Adj u v ↔ f u + f v ∈ S) →
    (∀ (Γ : Type) [Group Γ] (f : Fin n ≃ Γ) (S : Finset Γ),
      (∀ s ∈ S, Even (orderOf s)) → ¬ ∀ u v, G.Adj u v ↔ (f u)⁻¹ * f v ∈ S) →
    (¬ ∃ (m : ℕ) (e : Fin n ≃ Fin m ⊕ Fin m),
      (∀ a b, a ≠ b → G.Adj (e.symm (.inl a)) (e.symm (.inl b))) ∧
      (∀ a b, a ≠ b → G.Adj (e.symm (.inr a)) (e.symm (.inr b)))) →
    G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ n k G _ hreg hn hd he hb hg
  apply Classical.byContradiction
  intro hbad
  apply hbad
  apply h₂ n k G hreg hn hd he hb hg
  rintro ⟨m, e, hl, hr⟩
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_sum] at hc
  exact hbad (h₁ n k m G hreg (by omega) (by omega) e hl hr)

end OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1_H2_R1
