import Mathlib

/-!
Source: https://mathoverflow.net/questions/488958

The question mainly asks how to estimate the sum of squared representation
numbers of a positive definite binary form over a reduced residue class,
with an explicit dependence of the main term on the form. That request is
not formalized here. This statement formalizes only one precise intermediate
claim that the asker proposes and asks how to prove: that the contribution
of the nonzero additive characters to the progression sum is at most a
constant times X to the three-quarters power. Equivalently, subtract one
q-th of the full sum from the progression sum. The constants may depend on
the integral positive definite binary form and on the fixed reduced residue
class. Use positive integer summation indices and natural cutoffs, since the
sums are constant between consecutive integers. The representation number
counts all ordered signed integer pairs. Comments on MathOverflow mention
related estimates but do not settle this proposed error bound.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_488958

def positive (a b c : ℤ) : Prop :=
  ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a*x^2+b*x*y+c*y^2

noncomputable def reps (a b c : ℤ) (n : ℕ) : ℕ :=
  {p : ℤ × ℤ | a*p.1^2+b*p.1*p.2+c*p.2^2 = (n:ℤ)}.ncard

noncomputable def total (a b c : ℤ) (X : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 X, (reps a b c n)^2

noncomputable def progression (a b c : ℤ) (q k X : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = k), (reps a b c n)^2

theorem main : ∀ a b c : ℤ, positive a b c → ∀ q k : ℕ,
    0 < q → k < q → k.Coprime q → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
      ∀ X ≥ X₀, |(progression a b c q k X : ℝ) - (total a b c X : ℝ)/q| ≤
        C * (X:ℝ) ^ (3/4:ℝ) := by
  sorry

end OMA.S_mo_488958
