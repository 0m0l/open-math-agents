import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R2
import Mathlib

-- Step Erdos162.erdos_162.R1.H2.R1.H1.R2.H2: The defining set of the diagonal Ramsey number is nonempty by the library's Ramsey bound (colour a pair by adjacency), and a k-clique gives a j-clique for j at most k, so the infimum is monotone; the logarithm is monotone on naturals with log 0 = 0.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R2.H2 := by
  show Monotone (fun j : ℕ => Real.log (SimpleGraph.diagonalRamsey j : ℝ))
  classical
  -- membership in the defining set, in terms of cliques
  have hmem : ∀ k n : ℕ, (∀ C : SimpleGraph (Fin n), ¬ C.CliqueFree k ∨ ¬ Cᶜ.CliqueFree k) →
      n ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n), (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ} := by
    intro k n h C
    rcases h C with h1 | h1
    · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp h1)
    · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp h1)
  have hmem' : ∀ k n : ℕ,
      n ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n), (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ} →
      ∀ C : SimpleGraph (Fin n), ¬ C.CliqueFree k ∨ ¬ Cᶜ.CliqueFree k := by
    intro k n h C
    rcases h C with h1 | h1
    · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mpr h1)
    · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mpr h1)
  -- Ramsey's theorem: the defining set is not empty
  have hne : ∀ k : ℕ, ({n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ}).Nonempty := by
    intro k
    refine ⟨Nat.choose (k + k) k, hmem k _ ?_⟩
    intro C
    have hR : Combinatorics.Diagonal.HasRamseyProperty (Nat.choose (k + k) k) k k :=
      Combinatorics.Diagonal.hasRamseyProperty_choose k k
    have hpair : ∀ (S : Finset (Fin (Nat.choose (k + k) k))) (a b : Fin (Nat.choose (k + k) k)),
        a ∈ S → b ∈ S → ({a, b} : Finset (Fin (Nat.choose (k + k) k))) ⊆ S := by
      intro S a b ha hb x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact ha
      · rw [Finset.mem_singleton.mp h]; exact hb
    obtain ⟨S, -, hS, hcol⟩ | ⟨S, -, hS, hcol⟩ :=
      hR (fun e : Finset (Fin (Nat.choose (k + k) k)) =>
        decide (∀ x ∈ e, ∀ y ∈ e, x ≠ y → C.Adj x y)) Finset.univ (by simp)
    · right
      refine (⟨?_, hS⟩ : Cᶜ.IsNClique k S).not_cliqueFree
      intro a ha b hb hab
      have h2 : ¬ (∀ x ∈ ({a, b} : Finset (Fin (Nat.choose (k + k) k))),
          ∀ y ∈ ({a, b} : Finset (Fin (Nat.choose (k + k) k))), x ≠ y → C.Adj x y) :=
        of_decide_eq_false (hcol {a, b} (hpair S a b (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb))
          (Finset.card_pair hab))
      rw [SimpleGraph.compl_adj]
      refine ⟨hab, fun hadj => h2 ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact hadj | exact hadj.symm | exact absurd rfl hxy
    · left
      refine (⟨?_, hS⟩ : C.IsNClique k S).not_cliqueFree
      intro a ha b hb hab
      exact of_decide_eq_true (hcol {a, b} (hpair S a b (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb))
        (Finset.card_pair hab)) a (by simp) b (by simp) hab
  intro j k hjk
  show Real.log (SimpleGraph.diagonalRamsey j : ℝ) ≤ Real.log (SimpleGraph.diagonalRamsey k : ℝ)
  have hle : SimpleGraph.diagonalRamsey j ≤ SimpleGraph.diagonalRamsey k := by
    unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
    apply Nat.sInf_le
    have hk := Nat.sInf_mem (hne k)
    apply hmem j
    intro C
    rcases hmem' k _ hk C with h1 | h1
    · exact Or.inl (fun hj => h1 (hj.mono hjk))
    · exact Or.inr (fun hj => h1 (hj.mono hjk))
  rcases Nat.eq_zero_or_pos (SimpleGraph.diagonalRamsey j) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
