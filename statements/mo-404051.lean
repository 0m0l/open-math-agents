import Mathlib

/-!
# Word length in the integral Heisenberg group is comparable to |a| + |b| + sqrt |c|
Source: https://mathoverflow.net/questions/404051
The asker wants to estimate the word-metric length of elements of the integral Heisenberg group
(upper unitriangular integer 3x3 matrices), citing Pansu's remark that the Carnot-Caratheodory
metric is a sharp approximation of the word metric.  (The question writes the generators as
Id + e_{1,2} and Id + e_{2,1}; the generators of the Heisenberg group are Id + e_{1,2} and
Id + e_{2,3}, which is what is used here.)
Claim: the word length of the matrix with entries a (position 1,2), b (position 2,3), c (position 1,3)
with respect to the generators and their inverses is, up to a universal multiplicative constant,
equal to |a| + |b| + sqrt |c|; this is the two-sided estimate (a quantitative form of Pansu's
statement) valid for every element.
-/

namespace OMA.S_mo_404051

/-- The upper unitriangular integer matrix with entries `a`, `b`, `c` at positions
(1,2), (2,3), (1,3). -/
def heis (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, a, c; 0, 1, b; 0, 0, 1]

/-- The generators `Id + e_{1,2}`, `Id + e_{2,3}` together with their inverses. -/
def gens : Set (Matrix (Fin 3) (Fin 3) ℤ) :=
  {heis 1 0 0, heis (-1) 0 0, heis 0 1 0, heis 0 (-1) 0}

/-- Word length: the least number of letters from `gens` whose product is `g`. -/
noncomputable def wordLength (g : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  sInf {n | ∃ l : List (Matrix (Fin 3) (Fin 3) ℤ), (∀ x ∈ l, x ∈ gens) ∧ l.length = n ∧ l.prod = g}

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ,
    (|(a : ℝ)| + |(b : ℝ)| + Real.sqrt |(c : ℝ)|) / C ≤ (wordLength (heis a b c) : ℝ) ∧
    (wordLength (heis a b c) : ℝ) ≤ C * (|(a : ℝ)| + |(b : ℝ)| + Real.sqrt |(c : ℝ)|) := by
  sorry

end OMA.S_mo_404051
