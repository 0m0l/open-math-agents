import Mathlib

/-!
# A370305: relative densities of the two prime-midpoint subsequences

Source: https://oeis.org/A370305
Credit: @retiredrats

Use the midpoint of the two primes bracketing exp(k), as in the explicit formula
in the entry. The count excludes the term k = 1.
-/

namespace OMA.S_oeis_a370305

/-- The arithmetic mean of the primes immediately below and above exp(k). -/
noncomputable def midpoint (k : ℕ) : ℝ :=
  let x := Real.exp (k : ℝ)
  let lo := sSup {p : ℕ | p.Prime ∧ (p : ℝ) < x}
  let hi := sInf {p : ℕ | p.Prime ∧ x < (p : ℝ)}
  ((lo : ℝ) + (hi : ℝ)) / 2

def inSequence (k : ℕ) : Prop :=
  1 < k ∧ |Real.exp (k : ℝ) - midpoint k| < 1

def floorPart (k : ℕ) : Prop :=
  inSequence k ∧ midpoint k = (⌊Real.exp (k : ℝ)⌋ : ℤ)

def ceilPart (k : ℕ) : Prop :=
  inSequence k ∧ midpoint k = (⌈Real.exp (k : ℝ)⌉ : ℤ)

/-- Number of qualifying exponents through n. -/
noncomputable def count (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter P).card

theorem main :
    {k : ℕ | inSequence k}.Infinite ∧
    Filter.Tendsto (fun n : ℕ => (count floorPart n : ℝ) / count inSequence n)
      Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (count ceilPart n : ℝ) / count inSequence n)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a370305
