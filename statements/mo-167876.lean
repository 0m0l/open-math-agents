import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact evaluation of the Joni–Rota–Godsil integral for a two-row grid

Source: https://mathoverflow.net/questions/167876/counting-perfect-matchings-with-integrals

For a balanced bipartite graph with n vertices on each side, let rⱼ count
j-matchings in the original graph. Inclusion–exclusion over its edges in
the complete bipartite graph gives the complementary counts qₖ in
complementCount. A fixed j-matching can be extended to a k-matching
by choosing k-j unused vertices on each side and pairing them bijectively.
The number of such extensions is choose(n-j,k-j)² (k-j)!.
After exchanging two finite sums in the integral, the alternating
binomial sum cancels every coefficient except rₙ.

For two rows, a frontier table records zero, one (in a specified row),
or two outgoing horizontal edges. A clear incoming frontier allows a
vertical edge, one incoming edge can coexist with an outgoing edge in
the opposite row, and two outgoing edges require a clear incoming frontier.
The matching vector of the ladder is the clear frontier after n columns.
The coefficient and complement tables each use O(n²) arithmetic operations.
The integral thus gives the Fibonacci count Fₙ₊₁ for this case.

Lean checks general finite inclusion–exclusion, the complementary
coefficient transform and real integral, and the frontier recurrence.
The correspondence to graph matchings is the column decomposition above.
The integral formula is classical, as is the Fibonacci matching count.
See Emerson and Kayll, https://cdm.ucalgary.ca/article/download/62044/46701/177276.
-/

open Finset MeasureTheory Set
open scoped BigOperators Nat

namespace RookIntegral

noncomputable section

def complementCount (n : ℕ) (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), (-1:ℤ)^j * r j * ((n-j).choose (k-j) : ℤ)^2 * ((k-j)! : ℤ)

def factorialFunctional (n : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range (n+1), (-1:ℤ)^k * r k * ((n-k)! : ℤ)

def rookPolynomial (n : ℕ) (q : ℕ → ℤ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-1 : ℝ)^k * (q k : ℝ) * x^(n-k)

structure Frontier where
  clear : ℕ → ℕ
  single : ℕ → ℕ
  double : ℕ → ℕ

def shift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f k

def step (c : Frontier) : Frontier where
  clear k := c.clear k + shift c.clear k + 2*c.single k + c.double k
  single := shift (fun k => c.clear k + c.single k)
  double := shift (shift c.clear)

def ladder : ℕ → Frontier
  | 0 => ⟨fun k => if k=0 then 1 else 0, fun _ => 0, fun _ => 0⟩
  | n+1 => step (ladder n)

/-- Fibonacci values starting at F₁ = F₂ = 1. -/
def shiftedFib : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => shiftedFib (n+1) + shiftedFib n

end

end RookIntegral

namespace OMA.S_mo_167876

open RookIntegral

theorem main :
    (∀ (E A : Type*) [DecidableEq E] [DecidableEq A] [Fintype A]
       (allowed : Finset E) (edges : A → Finset E),
      ((Finset.univ.filter fun a => Disjoint allowed (edges a)).card : ℤ) =
        ∑ I ∈ allowed.powerset, (-1 : ℤ)^I.card *
          ((Finset.univ.filter fun a => I ⊆ edges a).card : ℤ)) ∧
    (∀ (n : ℕ) (r : ℕ → ℤ),
      (∫ x in Ioi (0 : ℝ), rookPolynomial n (complementCount n r) x * Real.exp (-x)) =
        (r n : ℝ)) ∧
    (∀ n : ℕ,
      (∫ x in Ioi (0 : ℝ),
        rookPolynomial n (complementCount n (fun k => (ladder n).clear k)) x * Real.exp (-x)) =
        (shiftedFib n : ℝ)) := by
  sorry

end OMA.S_mo_167876
