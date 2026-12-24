import OMAReductions.R_mo_281490_R1

/-!
Split `mo-281490.R1.H2` (`4 ≤ n`) into:
- `H1`: four-dimensional Euclidean Ricci flow uniqueness (`n = 4`).
- `H2`: dimensions at least five (`5 ≤ n`).
-/

namespace OMA.R_mo_281490_R1_H2_R1

open scoped ContDiff
open OMA.S_mo_281490 (E ricci IsCompleteMetric)

/-- Four-dimensional Ricci flow uniqueness (`n = 4`). -/
def H1 : Prop :=
  ∀ (T : ℝ), 0 < T →
    ∀ (g : ℝ → E 4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j : Fin 4,
        ContDiffOn ℝ ∞ (fun q : ℝ × E 4 => g q.1 q.2 i j) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : E 4, (g t x).PosDef) →
      (∀ t ∈ Set.Icc 0 T, IsCompleteMetric (g t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : E 4, ∀ i j : Fin 4,
        HasDerivWithinAt (fun s => g s x i j) (-2 * ricci (g t) x i j) (Set.Icc 0 T) t) →
      (∀ x : E 4, g 0 x = 1) →
      (∃ t ∈ Set.Icc 0 T, ¬ ∃ a : Fin 4 → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i u, 0 < a i u) ∧
        ∀ x : E 4, g t x = Matrix.diagonal (fun i => a i (x i))) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : E 4, g t x = 1

/-- Higher-dimensional Ricci flow uniqueness (`5 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (T : ℝ), 0 < T →
    ∀ (g : ℝ → E n → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j : Fin n,
        ContDiffOn ℝ ∞ (fun q : ℝ × E n => g q.1 q.2 i j) (Set.Icc 0 T ×ˢ Set.univ)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : E n, (g t x).PosDef) →
      (∀ t ∈ Set.Icc 0 T, IsCompleteMetric (g t)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : E n, ∀ i j : Fin n,
        HasDerivWithinAt (fun s => g s x i j) (-2 * ricci (g t) x i j) (Set.Icc 0 T) t) →
      (∀ x : E n, g 0 x = 1) →
      (∃ t ∈ Set.Icc 0 T, ¬ ∃ a : Fin n → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i u, 0 < a i u) ∧
        ∀ x : E n, g t x = Matrix.diagonal (fun i => a i (x i))) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : E n, g t x = 1

theorem main : H1 → H2 → OMA.R_mo_281490_R1.H2 := by
  intro h1 h2 n hn T hT g hs hp hc he h0 hnot
  by_cases hn4 : n = 4
  · subst n
    exact h1 T hT g hs hp hc he h0 hnot
  · exact h2 n (by omega) T hT g hs hp hc he h0 hnot

end OMA.R_mo_281490_R1_H2_R1
