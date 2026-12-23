import Mathlib

namespace OMA.S_mo_386159

private def projection (u x : ℝ × ℝ) : ℝ :=
  u.1 * x.1 + u.2 * x.2

/-- A chord pair is represented by a unit normal and its lesser signed offset.
Reversing the normal and negating the greater offset gives the same pair. -/
private def validPairs {n : ℕ} (d : ℝ) (u : Fin n → ℝ × ℝ) (a : Fin n → ℝ) : Prop :=
  (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = 1 ∧ -1 < a i ∧ a i + d < 1) ∧
  Pairwise (fun i j => (u i, a i) ≠ (u j, a j) ∧
    (u i, a i) ≠ (-u j, -(a j + d)))

/-- Each feasible profile is one convex region. The values 0, 1, and 2 mean
below, between, and above the two chords. A counted region lies in a strip. -/
private noncomputable def regionCount {n : ℕ} (d : ℝ) (u : Fin n → ℝ × ℝ)
    (a : Fin n → ℝ) : ℕ :=
  {s : Fin n → Fin 3 | (∃ i, s i = 1) ∧
    ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 < 1 ∧
      ∀ i, (s i = 0 ∧ projection (u i) x < a i) ∨
        (s i = 1 ∧ a i < projection (u i) x ∧ projection (u i) x < a i + d) ∨
        (s i = 2 ∧ a i + d < projection (u i) x)}.ncard

/-- MathOverflow 386159. By scaling the disk to radius one, the claim
is that the maximum is the same for every relative spacing in (0, 1). -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ,
      ∀ d ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest {k : ℕ | ∃ (u : Fin n → ℝ × ℝ) (a : Fin n → ℝ),
          validPairs d u a ∧ regionCount d u a = k} m := by
  sorry

end OMA.S_mo_386159
