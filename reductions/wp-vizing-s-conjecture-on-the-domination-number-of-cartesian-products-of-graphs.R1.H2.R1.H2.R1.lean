import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1
import Mathlib

/-!
Reduction of `wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1.H2.R1.H2`
by proving unconditionally that any finite graph lacking a `γ`-sized `2`-packing satisfies
`dominationNumber G + 1 ≤ Fintype.card V` (since `γ(G) = |V|` forces `G` to be edgeless, making
`Finset.univ` a `γ`-sized `2`-packing), hence `4 ≤ |V|` and `4 ≤ |W|`, then splitting
`γ(G) = 3 ∨ γ(H) = 3` (`H1`) from `4 ≤ γ(G) ∧ 4 ≤ γ(H)` (`H2`).
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph
open scoped Classical

private lemma dominationNumber_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    dominationNumber G ≤ Fintype.card V := by
  unfold dominationNumber
  apply Nat.sInf_le
  refine ⟨Finset.univ, Finset.card_univ, ?_⟩
  intro v
  exact Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v))

private lemma dominationNumber_lt_card_of_no_two_packing {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnp : ¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) :
    dominationNumber G + 1 ≤ Fintype.card V := by
  have hle := dominationNumber_le_card G
  by_contra hlt
  have hEq : dominationNumber G = Fintype.card V := by omega
  have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
    intro u v huv
    have hdom : IsDominatingSet G ((Finset.univ.erase u : Finset V) : Set V) := by
      intro w
      by_cases hwu : w = u
      · right
        refine ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ v⟩), ?_⟩
        exact hwu ▸ huv
      · left
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
    have hle_er : dominationNumber G ≤ (Finset.univ.erase u).card :=
      Nat.sInf_le ⟨Finset.univ.erase u, rfl, hdom⟩
    have her : (Finset.univ.erase u).card + 1 = Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ u)
    omega
  apply hnp
  refine ⟨Finset.univ, by rw [Finset.card_univ, hEq], ?_⟩
  intro p₁ _ p₂ _ hne v hv1 hv2
  rcases hv1 with rfl | h1
  · rcases hv2 with rfl | h2
    · exact hne rfl
    · exact hno_edge _ _ h2
  · exact hno_edge _ _ h1

/-- Boundary case `γ(G) = 3 ∨ γ(H) = 3` in the open core (`4 ≤ |V|, |W|`, `γ + 1 ≤ |V|, |W|`,
no `γ`-sized `2`-packing and no `γ`-clique partition). -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ dominationNumber G → 3 ≤ dominationNumber H →
    (dominationNumber G = 3 ∨ dominationNumber H = 3) →
    dominationNumber G + 1 ≤ Fintype.card V → dominationNumber H + 1 ≤ Fintype.card W →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    (¬ ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
        (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v))) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

/-- Higher-domination open core `4 ≤ γ(G) ∧ 4 ≤ γ(H)` (`5 ≤ |V|, |W|`, `γ + 1 ≤ |V|, |W|`,
no `γ`-sized `2`-packing and no `γ`-clique partition). -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G + 1 ≤ Fintype.card V → dominationNumber H + 1 ≤ Fintype.card W →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    (¬ ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
        (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v))) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 →
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1.H2 := by
  intro h1 h2 V W _ _ G H hG3 hH3 hpackG hpackH hnoClique
  have hVG := dominationNumber_lt_card_of_no_two_packing G hpackG
  have hWH := dominationNumber_lt_card_of_no_two_packing H hpackH
  by_cases h3 : dominationNumber G = 3 ∨ dominationNumber H = 3
  · exact h1 G H hG3 hH3 h3 hVG hWH hpackG hpackH hnoClique
  · push Not at h3
    exact h2 G H (by omega) (by omega) hVG hWH hpackG hpackH hnoClique

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1
