import Mathlib

/-!
# Exact distributions of prefix Kolmogorov complexity

Source: https://mathoverflow.net/questions/314767/

This answers the computability alternative in the second question. For any
fixed optimal prefix machine, the exact cumulative distribution of prefix
Kolmogorov complexity cannot be computed uniformly from a finite rational
law and a natural-number threshold. Already the uniform laws on the first
(n+2) unary binary words have this property. The second moment in the
first question is outside the scope of this theorem.
-/

namespace OMA.S_mo_314767

/-- A partial recursive binary machine with prefix-free halting domain. -/
def PrefixMachine (U : List Bool →. List Bool) : Prop :=
  Partrec U ∧ ∀ p q, (U p).Dom → (U q).Dom → p <+: q → p = q

/-- Optimality for program length up to a constant depending on the machine simulated. -/
def Optimal (U : List Bool →. List Bool) : Prop :=
  PrefixMachine U ∧ ∀ V, PrefixMachine V → ∃ c : ℕ, ∀ p x, x ∈ V p →
    ∃ q, x ∈ U q ∧ q.length ≤ p.length + c

/-- The length of a shortest program printing the word on an optimal machine. -/
noncomputable def complexity (U : List Bool →. List Bool) (x : List Bool) : ℕ :=
  sInf {n | ∃ p : List Bool, x ∈ U p ∧ p.length = n}

/-- The unary binary word of length `j`. -/
def word (j : ℕ) : List Bool :=
  List.replicate j true

/-- The actual finite rational law on unary words of lengths zero through `n+1`. -/
noncomputable def law (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFinset (Finset.range (n + 2)) (by simp)).map word

/-- The exact CDF at a natural threshold, multiplied by its known denominator `n+2`. -/
noncomputable def cdfCount (U : List Bool →. List Bool) (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 2), if complexity U (word j) ≤ k then 1 else 0
/-- There is an optimal prefix machine. For each such machine, the exact
CDFs of the finite rational laws above are not uniformly computable. -/
theorem main :
    (∃ U : List Bool →. List Bool, Optimal U) ∧
    ∀ U : List Bool →. List Bool, Optimal U →
      (∀ n k : ℕ, (law n).toOuterMeasure {x | complexity U x ≤ k} =
        (↑(cdfCount U n k) : ENNReal) / ↑(n + 2)) ∧
      ¬ Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2) := by
  sorry

end OMA.S_mo_314767
