import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elementary route for the case of exactly two disjoint almost independent quarters.

- H1 (guest side): each subcubic graph with an equitable proper 4-coloring splits into two
  independent quarters and one half that induces a matching.
- H2 (host side): the embedding, with such a split of the guest given. The dense half of the host
  must then contain only a matching, so no blow-up lemma for a connected spanning graph is needed.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1

/-- Two balanced independent sets and a half that induces maximum degree at most one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (c : Fin n → Fin 4),
    F.maxDegree ≤ 3 → (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
    (∀ i j : Fin 4, (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1) →
    ∃ d : Fin n → Fin 3,
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) ∧
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) ∧
      (Finset.univ.filter fun v => d v = 2).card = n / 2 ∧
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 ∧
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1

/-- The two-set extremal case, with the split of the guest graph given. -/
def H2 : Prop :=
  ∀ ε₃ : ℝ, 0 < ε₃ → ε₃ ≤ 1 / 8 →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₃ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj] (d : Fin n → Fin 3),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) →
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) →
      (Finset.univ.filter fun v => d v = 2).card = n / 2 →
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 →
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1 →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      (¬ (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2)) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 ε₃ hp hle
  obtain ⟨ε, he, he3, n₀, hn₀⟩ := h2 ε₃ hp hle
  refine ⟨ε, he, he3, n₀, ?_⟩
  intro n hn F H _ _ c hF hc hceq hH _ _ hS2 hS3
  obtain ⟨d, d1, d2, d3, d4, d5⟩ := h1 n F c hF hc hceq
  obtain ⟨f, hf, hfa⟩ := hn₀ n hn F H d hF d1 d2 d3 d4 d5 hH hS2 hS3
  exact ⟨∅, ∅, f, hf, by simp, by simp, fun u v _ _ huv => hfa u v huv, by simp, by simp⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1
