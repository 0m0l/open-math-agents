import Mathlib

/-!
# Hadamard measurements of a linearly varying signal

Source: https://mathoverflow.net/questions/277056
Credit: @romechenko

The row is drawn uniformly from the nonconstant rows of the
Walsh–Hadamard matrix. A linear ramp sampled on the binary grid is a
smooth input and has only n nonzero measurements among those rows.
Its empirical law therefore has an atom at zero whose mass tends to one.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_277056

abbrev Bits (n : ℕ) := Fin n → Bool

def index {n : ℕ} (x : Bits n) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

noncomputable def ramp {n : ℕ} (x : Bits n) : ℝ :=
  (index x : ℝ) / ((2 : ℝ) ^ n - 1)

def character {n : ℕ} (S : Finset (Fin n)) (x : Bits n) : ℝ :=
  (-1 : ℝ) ^ ((S.filter fun i => x i = true).card)

noncomputable def measurement {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  (∑ x : Bits n, character S x * ramp x) / (2 : ℝ) ^ n

noncomputable def zeroFraction (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun S : Finset (Fin n) =>
    S.Nonempty ∧ measurement S = 0).card : ℝ) / ((2 : ℝ) ^ n - 1)

theorem main :
    (∀ (n : ℕ) (i : Fin n),
      measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1))) ∧
    (∀ (n : ℕ) (S : Finset (Fin n)), 2 ≤ S.card → measurement S = 0) ∧
    (∀ n : ℕ, 0 < n → zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1)) ∧
    Tendsto zeroFraction atTop (𝓝 1) := by
  sorry

end OMA.S_mo_277056
