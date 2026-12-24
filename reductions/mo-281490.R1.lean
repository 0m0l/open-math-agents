import OMAStatements.S_mo_281490

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_281490_R1

open scoped ContDiff
open OMA.S_mo_281490 (E partialDir christoffel ricci IsCompleteMetric)

/-- Separated diagonal Ricci flows are stationary, without any completeness or
initial-data hypothesis. The profiles are allowed to vary with the time slice. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : ℝ), 0 < T →
    ∀ (g : ℝ → E n → Matrix (Fin n) (Fin n) ℝ),
      (∀ t ∈ Set.Icc 0 T, ∃ a : Fin n → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i u, 0 < a i u) ∧
        ∀ x : E n, g t x = Matrix.diagonal (fun i => a i (x i))) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : E n, ∀ i j : Fin n,
        HasDerivWithinAt (fun s => g s x i j) (-2 * ricci (g t) x i j) (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : E n, g t x = g 0 x

/-- Open remainder: uniqueness if at least one time slice fails to have
smooth positive separated diagonal profiles. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (T : ℝ), 0 < T →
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

 theorem main : H1 → H2 → type_of% @OMA.S_mo_281490.main := by
  classical
  intro h1 h2 n hn T hT g hs hp hc he h0
  by_cases hsep : ∀ t ∈ Set.Icc 0 T, ∃ a : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i u, 0 < a i u) ∧
      ∀ x : E n, g t x = Matrix.diagonal (fun i => a i (x i))
  · intro t ht x
    exact (h1 n T hT g hsep he t ht x).trans (h0 x)
  · push_neg at hsep
    exact h2 n hn T hT g hs hp hc he h0 (by
      obtain ⟨t, ht, hbad⟩ := hsep
      exact ⟨t, ht, by push_neg; exact hbad⟩)

end OMA.R_mo_281490_R1
