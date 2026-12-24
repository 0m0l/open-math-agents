import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators

/-!
# Servedio–Tan conjecture: total influence of a monotone function is at most sens(f)^δ

Source: https://www.tu-chemnitz.de/informatik/theoretische-informatik/publications/2013-RANDOM-CNF-sensitivity.pdf
Problem: https://lefttosolve.com/cs/p/monotone-influence-vs-sensitivity
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_monotone_influence_vs_sensitivity

abbrev Cube (n : ℕ) := Fin n → Bool

def sens {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    f (fun j => if j = i then !(x j) else x j) ≠ f x).card

def maxSens {n : ℕ} (f : Cube n → Bool) : ℕ := Finset.univ.sup (sens f)

theorem main : ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (n : ℕ) (f : Cube n → Bool), Monotone f →
    (∑ x : Cube n, (sens f x : ℝ)) / (2 : ℝ)^n ≤ K * (maxSens f : ℝ)^δ := by
  sorry

end OMA.S_monotone_influence_vs_sensitivity
