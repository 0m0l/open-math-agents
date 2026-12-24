import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R1.H1.R1 of step opg-seymours-self-minor-conjecture.R3.H2.R1.H1
-- Credit: @NathanVong

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1

def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (l : ℕ → V),
    (∀ i, (s i).Finite ∧ l i ∈ s i) → StrictMono (fun i => (s i).ncard) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      l j ∈ M (l i)

def H2 : Prop := ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (l r : ℕ → V),
    (∀ i, (s i).Finite ∧ l i ∈ s i ∧ r i ∈ s i) → (∀ i, l i ≠ r i) → StrictMono (fun i => (s i).ncard) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      l j ∈ M (l i) ∧ r j ∈ M (r i)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H1 := by
  classical
  intro one two
  unfold OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H1
  intro V G s l r hs hsize
  by_cases frequent : ∀ n : ℕ, ∃ m, n < m ∧ l m = r m
  · -- Extract a strictly increasing subsequence with a single root.
    choose nextIndex hnext heq using frequent
    let f : ℕ → ℕ := Nat.rec (nextIndex 0) (fun _ prev => nextIndex prev)
    have hf : StrictMono f := strictMono_nat_of_lt_succ (fun n => hnext (f n))
    have same : ∀ n, l (f n) = r (f n) := by
      intro n
      cases n with
      | zero => exact heq 0
      | succ k => exact heq (f k)
    unfold H1 at one
    obtain ⟨i, j, hij, M, hc, hd, ha, hl⟩ :=
      one V G (fun n => s (f n)) (fun n => l (f n))
        (fun n => ⟨(hs (f n)).1, (hs (f n)).2.1⟩) (hsize.comp hf)
    refine ⟨f i, f j, hf hij, M, hc, hd, ha, hl, ?_⟩
    rw [← same i, ← same j]
    exact hl
  · -- Beyond the last coincidence every pair of roots is distinct.
    obtain ⟨N, hN⟩ := not_forall.mp frequent
    let f : ℕ → ℕ := fun n => N + 1 + n
    have hf : StrictMono f := fun _ _ h => Nat.add_lt_add_left h (N + 1)
    have sep : ∀ n, l (f n) ≠ r (f n) := by
      intro n h
      exact hN ⟨f n, Nat.lt_of_succ_le (Nat.le_add_right (N + 1) n), h⟩
    unfold H2 at two
    obtain ⟨i, j, hij, M, hM⟩ :=
      two V G (fun n => s (f n)) (fun n => l (f n)) (fun n => r (f n))
        (fun n => hs (f n)) sep (hsize.comp hf)
    exact ⟨f i, f j, hf hij, M, hM⟩

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1
