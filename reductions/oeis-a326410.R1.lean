import OMAStatements.S_oeis_a326410

-- Reduction oeis-a326410.R1 of A326410: Minesweeper sequence of positive integers arranged on a square spiral on a 2D grid.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a326410_R1

open OMA.S_oeis_a326410

/-- Geometry: the eight surrounding cells can be enumerated, with a linear bound on their labels. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ v : Fin 8 → ℕ,
    Function.Injective v ∧
    (∀ i, 1 ≤ v i) ∧
    (∀ i, v i < 4 * n + 10) ∧
    ∀ m : ℕ, adj m n ↔ ∃ i, v i = m

/-- Number theory: arbitrarily large nonprimes have exactly four primes among their eight neighbours. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ¬ n.Prime ∧ ∀ v : Fin 8 → ℕ,
    Function.Injective v →
    (∀ i, 1 ≤ v i) →
    (∀ i, v i < 4 * n + 10) →
    (∀ m : ℕ, adj m n ↔ ∃ i, v i = m) →
    (Finset.univ.filter fun i => (v i).Prime).card = 4

/-- Finite counting: an enumeration of all adjacent cells computes the Minesweeper value. -/
def H3 : Prop :=
  ∀ n : ℕ, ¬ n.Prime → ∀ v : Fin 8 → ℕ,
    Function.Injective v →
    (∀ i, 1 ≤ v i) →
    (∀ i, v i < 4 * n + 10) →
    (∀ m : ℕ, adj m n ↔ ∃ i, v i = m) →
    a n = ((Finset.univ.filter fun i => (v i).Prime).card : ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a326410.main := by
  intro geometry constellation counting N
  obtain ⟨n, hn, hnp, hc⟩ := constellation N
  obtain ⟨v, hv_injective, hv_positive, hv_small, hv_adj⟩ := geometry n
  refine ⟨n, hn, ?_⟩
  rw [counting n hnp v hv_injective hv_positive hv_small hv_adj,
    hc v hv_injective hv_positive hv_small hv_adj]
  norm_num

end OMA.R_oeis_a326410_R1
