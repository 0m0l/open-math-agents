import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R2 of step opg-seymours-self-minor-conjecture.R3.H2
-- Credit: @para1lel

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R2

open OMA.S_opg_seymours_self_minor_conjecture

/-- Disjoint rays eventually fill every sphere when their number bounds its size. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) → ∀ (o : V) (w : ℕ), 0 < w →
    ∀ r : Fin w → ℕ → V, Function.Injective (fun p : Fin w × ℕ ↦ r p.1 p.2) →
    (∀ i n, G.Adj (r i n) (r i (n+1))) →
    (∃ N, ∀ n ≥ N, {x | G.dist o x = n}.ncard ≤ w) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- In the residual case arbitrarily distant spheres are wider than each finite ray packing. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ o : V, ∃ r : ℕ ↪ V, r 0=o ∧ (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ n, G.dist o (r n)=n) ∧
      ∃ k : ℕ → ℕ, ∃ t : ℕ ↪ V, (∀ i, k i+6≤k (i+1)) ∧
        (∀ i, t i ∉ Set.range r ∧ ¬G.Adj (t i) (r (k i+2))) ∧
        (Pairwise fun i j => ¬G.Adj (t i) (t j)) ∧
        (∀ i j, G.Adj (t i) (r (k j+1)) ↔ i=j)) →
    (∀ (o : V) (w : ℕ), 0 < w → ∀ r : Fin w → ℕ → V,
      Function.Injective (fun p : Fin w × ℕ ↦ r p.1 p.2) →
      (∀ i n, G.Adj (r i n) (r i (n+1))) →
      ∀ N, ∃ n ≥ N, w < {x | G.dist o x = n}.ncard) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H2 := by
  intro h₁ h₂ V _ _ G hc hf hcover hclique hray
  by_contra hn
  apply hn
  apply h₂ V G hc hf hcover hclique hray
  intro o w hw r hi hv N
  by_contra! h
  exact hn (h₁ V G hc hf o w hw r hi hv ⟨N,h⟩)

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R2
