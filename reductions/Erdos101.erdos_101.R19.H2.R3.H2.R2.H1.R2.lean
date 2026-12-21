import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2

open EuclideanGeometry
open scoped Classical Finset

-- Three successive fiber counts give cubic density for an unpeelable core.
-- Repeated Cauchy-Schwarz then gives positive octahedron density.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (A B C : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
    let n := A.card + B.card + C.card
    M ≤ n → T ⊆ A ×ˢ B ×ˢ C →
    (((T ×ˢ T).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ T)).card : ℝ) < δ * (n : ℝ)^6 →
    ∃ d : ℕ, (d : ℝ) < ε * n ∧
      ∀ F ⊆ T, F.Nonempty → ∃ t ∈ F,
        (F.filter (fun u => u.1 = t.1 ∧ u.2.1 = t.2.1)).card ≤ d ∨
        (F.filter (fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2)).card ≤ d ∨
        (F.filter (fun u => u.2.2 = t.2.2 ∧ u.1 = t.1)).card ≤ d

-- Geometric core: simultaneous completion of all eight corners is sparse.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ A B C : Finset ℝ²,
    let n := A.card + B.card + C.card
    N ≤ n → Disjoint A B → Disjoint A C → Disjoint B C →
    NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    let T := (A ×ˢ B ×ˢ C).filter (fun t =>
                (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ≠ 0 ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])
    (((T ×ˢ T).filter (fun p =>
      ∀ a ∈ ({p.1.1, p.2.1} : Finset ℝ²),
      ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset ℝ²),
      ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset ℝ²), (a,b,c) ∈ T)).card : ℝ) < δ * (n : ℝ)^6

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2.H1 := by
  intro count geom ε he
  obtain ⟨δ, hd, M, hm⟩ := count ε he
  obtain ⟨N, hn⟩ := geom δ hd
  refine ⟨max M N, ?_⟩
  intro A B C n h hab hac hbc h5
  exact hm A B C _ ((le_max_left _ _).trans h) (Finset.filter_subset _ _)
    (hn A B C ((le_max_right _ _).trans h) hab hac hbc h5)

end OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2
