import Mathlib

/-!
# Limiting laws for subsequences with alternating blocks of comparisons

Source: https://mathoverflow.net/questions/210098
Credit: @shingokmg

This states the existence of a nondegenerate limiting law under affine
normalization for each of Stanley's two explicit intermediate regimes.
Block lengths are rounded down and clamped to one at small indices.
A block has `m` comparisons. The first block is increasing, the next
decreasing, and each may share its endpoint with the following block.
-/

open Filter Topology

namespace OMA.S_mo_210098

/-- A subsequence of length `k` with blocks of `m` comparisons. -/
def HasSubsequence {n : ℕ} (w : Equiv.Perm (Fin n)) (m k : ℕ) : Prop :=
  ∃ indices : Fin k ↪o Fin n, ∀ (j : ℕ) (hj : j + 1 < k),
    let a := w (indices ⟨j, by omega⟩)
    let b := w (indices ⟨j + 1, hj⟩)
    if (j / m) % 2 = 0 then a < b else b < a

noncomputable def longest {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (HasSubsequence w m)).sup id

noncomputable def normalizedCDF (blocks : ℕ → ℕ) (center scale : ℕ → ℝ)
    (n : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun w : Equiv.Perm (Fin n) =>
    ((longest w (blocks n) : ℝ) - center n) / scale n ≤ t).card : ℝ) / n.factorial

def IsNondegenerateCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ t, ContinuousWithinAt F (Set.Ici t) t) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧ ∃ t, 0 < F t ∧ F t < 1

def HasLimitingLaw (blocks : ℕ → ℕ) : Prop :=
  ∃ (center scale : ℕ → ℝ) (F : ℝ → ℝ), (∀ n, 0 < scale n) ∧
    IsNondegenerateCDF F ∧
    ∀ t, ContinuousAt F t →
      Tendsto (fun n => normalizedCDF blocks center scale n t) atTop (𝓝 (F t))

theorem main :
    HasLimitingLaw (fun n => max 1 ⌊Real.log (n : ℝ)⌋₊) ∧
      HasLimitingLaw (fun n => max 1 n.sqrt) := by
  sorry

end OMA.S_mo_210098
