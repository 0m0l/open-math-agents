import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1

/-!
# Bounded path decompositions with ordered linkages
-- Credit: @magnusbjorklof

The bags b i have at most k slots, numbered by s. The cut just before
bag j has height w j and ranks r j for vertices in its separator.
For equal heights with no lower intermediate cut we require disjoint
connected sets linking like ranks. Only their ends may meet the exterior.
There is no periodicity assumption on the bags, heights or edges.
-/
open OMA.S_opg_seymours_self_minor_conjecture
namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3

def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
  (∃ (k : ℕ) (b : ℕ → Set V) (w : ℕ → ℕ) (s r : ℕ → V → Fin k),
    (∀ x, ∃ i, x ∈ b i) ∧
    (∀ i j l, i ≤ j → j ≤ l → ∀ x ∈ b i, x ∈ b l → x ∈ b j) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i) ∧
    (∀ i, Set.InjOn (s i) (b i)) ∧
    (∀ i, Set.InjOn (r (i+1)) (b i ∩ b (i+1))) ∧
    (∀ i, w i ≤ k) ∧
    ∀ i j, i < j → w (i+1) = w j → (∀ z, i < z → z ≤ j → w j ≤ w z) →
      ∃ L : Fin k → Set V, (Pairwise fun a d => Disjoint (L a) (L d)) ∧
        ∀ x ∈ b i, x ∈ b (i+1) → ∀ y ∈ b j, y ∈ b (j-1) → r (i+1) x = r j y →
          x ∈ L (r (i+1) x) ∧ y ∈ L (r (i+1) x) ∧
          (G.induce (L (r (i+1) x))).Connected ∧
          ∀ z ∈ L (r (i+1) x), ∀ t, z ∈ b t → (t ≤ i → z = x) ∧ (j ≤ t → z = y)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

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
    (¬ ∃ (level : V → ℕ) (l r : ℕ → V),
      (∀ i, level (l i) = i ∧ level (r i) = i) ∧
      (∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected) ∧
      (∀ i, G.Adj (r i) (l (i+1))) ∧
      ∀ x y, G.Adj x y → level x = level y ∨
        (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
        (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x)) →
    (¬ ∃ (k : ℕ) (b : ℕ → Set V) (w : ℕ → ℕ) (s r : ℕ → V → Fin k),
    (∀ x, ∃ i, x ∈ b i) ∧
    (∀ i j l, i ≤ j → j ≤ l → ∀ x ∈ b i, x ∈ b l → x ∈ b j) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i) ∧
    (∀ i, Set.InjOn (s i) (b i)) ∧
    (∀ i, Set.InjOn (r (i+1)) (b i ∩ b (i+1))) ∧
    (∀ i, w i ≤ k) ∧
    ∀ i j, i < j → w (i+1) = w j → (∀ z, i < z → z ≤ j → w j ≤ w z) →
      ∃ L : Fin k → Set V, (Pairwise fun a d => Disjoint (L a) (L d)) ∧
        ∀ x ∈ b i, x ∈ b (i+1) → ∀ y ∈ b j, y ∈ b (j-1) → r (i+1) x = r j y →
          x ∈ L (r (i+1) x) ∧ y ∈ L (r (i+1) x) ∧
          (G.induce (L (r (i+1) x))).Connected ∧
          ∀ z ∈ L (r (i+1) x), ∀ t, z ∈ b t → (t ≤ i → z = x) ∧ (j ≤ t → z = y)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H2 := by
  intro linked rest V _ _ G conn loc cov cl ray chain
  by_cases h : ∃ (k : ℕ) (b : ℕ → Set V) (w : ℕ → ℕ) (s r : ℕ → V → Fin k),
    (∀ x, ∃ i, x ∈ b i) ∧
    (∀ i j l, i ≤ j → j ≤ l → ∀ x ∈ b i, x ∈ b l → x ∈ b j) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i) ∧
    (∀ i, Set.InjOn (s i) (b i)) ∧
    (∀ i, Set.InjOn (r (i+1)) (b i ∩ b (i+1))) ∧
    (∀ i, w i ≤ k) ∧
    ∀ i j, i < j → w (i+1) = w j → (∀ z, i < z → z ≤ j → w j ≤ w z) →
      ∃ L : Fin k → Set V, (Pairwise fun a d => Disjoint (L a) (L d)) ∧
        ∀ x ∈ b i, x ∈ b (i+1) → ∀ y ∈ b j, y ∈ b (j-1) → r (i+1) x = r j y →
          x ∈ L (r (i+1) x) ∧ y ∈ L (r (i+1) x) ∧
          (G.induce (L (r (i+1) x))).Connected ∧
          ∀ z ∈ L (r (i+1) x), ∀ t, z ∈ b t → (t ≤ i → z = x) ∧ (j ≤ t → z = y)
  · exact linked V G h
  · exact rest V G conn loc cov cl ray chain h

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3
