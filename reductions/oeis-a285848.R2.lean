import OMAStatements.S_oeis_a285848

/-!
The density of terms crossing the moving cut at twice the prefix length
suffices. A skipped value above a prefix must have a different noncoprime
witness for each larger output, because the corresponding chains are disjoint.
This allows a sieve on intervals between successive output quantiles.
The greedy extension argument is based on the work of @koganei in PR 200822.
-/

namespace OMA.R_oeis_a285848_R2

open OMA.S_oeis_a285848 Filter Finset

/-- Count distinct witnesses for the large outputs and use even inputs
as candidates to fill holes. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA285848 a →
    (∀ i, 0 < i → Odd (a i) ∧ (1 < i → i < a i)) ∧
    (∀ i j, 0 < i → 0 < j → a i = a j → i = j) ∧
    (∀ i m, 0 < i → i < m → (∀ j, 0 < j → j ≤ i → a j ≠ m) →
      ((Icc 1 i).filter (fun j => m < a j)).card ≤
        ((Icc 1 i).filter (fun j => ¬ Nat.Coprime m j)).card) ∧
    (∀ j n, 0 < j → j < n → Even j → Nat.Coprime (a n) j → a j < a n)

/-- A deterministic estimate for the largest and smallest displacements
from a density hypothesis. This step only uses the two counting rules. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, ((∀ i, 0 < i → Odd (a i) ∧ (1 < i → i < a i)) ∧
    (∀ i j, 0 < i → 0 < j → a i = a j → i = j) ∧
    (∀ i m, 0 < i → i < m → (∀ j, 0 < j → j ≤ i → a j ≠ m) →
      ((Icc 1 i).filter (fun j => m < a j)).card ≤
        ((Icc 1 i).filter (fun j => ¬ Nat.Coprime m j)).card) ∧
    (∀ j n, 0 < j → j < n → Even j → Nat.Coprime (a n) j → a j < a n)) →
  Tendsto (fun n : ℕ =>
    ((((Icc 1 n).filter (fun j => 2*n < a j)).card:ℝ) / n)) atTop (nhds 0) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ j, 0 < j → j ≤ n → (a j:ℝ) ≤ (2+ε)*n) ∧
    (∀ j, a j ≤ 2*n → (j:ℝ) ≤ (1+ε)*n)

/-- Only a vanishing fraction of outputs in a prefix cross the cut. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA285848 a →
  Tendsto (fun n : ℕ =>
    ((((Icc 1 n).filter (fun j => 2*n < a j)).card:ℝ) / n)) atTop (nhds 0)

/-- Invert the second prefix estimate to bound delayed outputs. -/
def H4 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, 1 < i → i < a i) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ j, 0 < j → j ≤ n → (a j:ℝ) ≤ (2+ε)*n) ∧
    (∀ j, a j ≤ 2*n → (j:ℝ) ≤ (1+ε)*n)) →
  Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 2 * (n : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a285848.main := by
  intro structureBound sieve density inv a ha
  have h := structureBound a ha
  exact inv a (fun i hi => (h.1 i (by omega)).2 hi) (sieve a h (density a ha))

end OMA.R_oeis_a285848_R2
