import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A numerical search for algebraic structures with certified coverage

Source: https://mathoverflow.net/questions/379055
Credit: @PianothShaveck (astra63-statement-A, gpt-6.3-astra)

The question explicitly proposes coordinate polynomial systems. Here is a
finite rational implementation for arbitrary such input, with a convergence
guarantee. Use one real variable per entry of the operators in fixed bases.
Tensor product multiplies entries and each contracted index gives a finite
sum. Subtract the outputs of the two diagrams entry by entry. Complex entries
are pairs, with product (ac-bd,ad+bc), so both equations are real. Use pinned
variables for any supplied scalars, giving approximations with stated accuracy.

The search covers *all* solutions on each closed box (take increasing boxes for
unrestricted entries). The second guarantee rules out persistent false positives
away from the solution set. Even emptiness is eventually detected on the box,
by taking the empty open set. No simplicity or nonsingularity assumptions.
Costs grow exponentially in the number of real coordinates. The method neither
identifies isomorphism classes nor certifies existence from a single near-zero.
-/

open Filter Topology Set
namespace OMA.S_mo_379055

inductive Term (n : ℕ) where
  | coord : Fin n → Term n
  | lit : ℚ → Term n
  | plus : Term n → Term n → Term n
  | times : Term n → Term n → Term n

variable {n k : ℕ}

def Term.eval (x : Fin n → ℚ) : Term n → ℚ
  | .coord i => x i
  | .lit a => a
  | .plus p q => p.eval x + q.eval x
  | .times p q => p.eval x * q.eval x

def Term.bound (B : ℕ) : Term n → ℚ
  | .coord _ => B + 1
  | .lit a => |a|
  | .plus p q => p.bound B + q.bound B
  | .times p q => 2 * p.bound B * q.bound B

def grid (n B m : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => (Finset.range (2*(B*(m+1))+1)).image
    (fun i : ℕ => (i:ℤ) - ↑(B*(m+1))))

def point (m : ℕ) (z : Fin n → ℤ) (i : Fin n) : ℚ := (z i : ℚ) / (m + 1)

def search (B m : ℕ) (P : List (Term n)) (pin : Fin k → Fin n) (a : Fin k → ℚ) :
    Finset (Fin n → ℤ) :=
  (grid n B m).filter fun z =>
    (∀ p ∈ P, |p.eval (point m z)| ≤ p.bound B / (m + 1)) ∧
    ∀ j, |point m z (pin j) - a j| ≤ 2 / (m + 1)

noncomputable section

def Term.value (x : Fin n → ℝ) : Term n → ℝ
  | .coord i => x i
  | .lit a => a
  | .plus p q => p.value x + q.value x
  | .times p q => p.value x * q.value x

def atGrid (m : ℕ) (z : Fin n → ℤ) (i : Fin n) : ℝ := point m z i

def solutions (B : ℕ) (P : List (Term n)) (pin : Fin k → Fin n) (a : Fin k → ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ i, |x i| ≤ B) ∧ (∀ p ∈ P, p.value x = 0) ∧ ∀ j, x (pin j) = a j}

theorem main : ∀ (n k B : ℕ) (P : List (Term n)) (pin : Fin k → Fin n) (a : Fin k → ℝ)
    (approx : ℕ → Fin k → ℚ),
    (∀ m j, |(approx m j : ℝ) - a j| ≤ 1 / (m + 1 : ℝ)) →
    (∀ m, ∀ x ∈ solutions B P pin a, ∃ z ∈ search B m P pin (approx m),
      ∀ i, |atGrid m z i - x i| ≤ 1 / (m + 1 : ℝ)) ∧
    ∀ U : Set (Fin n → ℝ), IsOpen U → solutions B P pin a ⊆ U →
      ∀ᶠ m in atTop, ∀ z ∈ search B m P pin (approx m), atGrid m z ∈ U := by
  sorry

end
end OMA.S_mo_379055
