import Mathlib
/-! # When is the limit computable in the sense of computable analysis?
Source: https://mathoverflow.net/questions/253561
-/
namespace OMA.S_mo_253561
open Filter
open scoped Topology
noncomputable section
/-- A rational is represented as `(a-b)/(d+1)` by a triple of naturals. -/
abbrev QCode := ℕ × ℕ × ℕ
def value (q : QCode) : ℝ := ((q.1 : ℝ) - q.2.1) / ((q.2.2 : ℝ) + 1)
def err (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
/-- Rational evaluation plus an effective uniform modulus on each compact box:
a standard presentation of Type-2 computability for total real functions. -/
def ComputableReal (g : ℝ → ℝ) : Prop :=
  (∃ a : QCode × ℕ → QCode, Computable a ∧
    ∀ q n, dist (value (a (q,n))) (g (value q)) ≤ err n) ∧
  (∃ m : ℕ × ℕ → ℕ, Computable m ∧ ∀ (R n : ℕ) (x x' : ℝ),
    |x| ≤ R → |x'| ≤ R → dist x x' ≤ err (m (R,n)) → dist (g x) (g x') ≤ err n)
/-- The analogous rational-evaluation and compact-modulus presentation in two variables. -/
def ComputableReal₂ (f : ℝ → ℝ → ℝ) : Prop :=
  (∃ a : QCode × QCode × ℕ → QCode, Computable a ∧
    ∀ p q n, dist (value (a (p,q,n))) (f (value p) (value q)) ≤ err n) ∧
  (∃ m : ℕ × ℕ → ℕ, Computable m ∧ ∀ (R n : ℕ) (x x' y y' : ℝ),
    |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R →
    dist x x' ≤ err (m (R,n)) → dist y y' ≤ err (m (R,n)) →
    dist (f x y) (f x' y') ≤ err n)
/-- A necessary and sufficient existence criterion, failure of automatic existence,
failure of automatic computability even when all limits exist, and a sufficient
effective compact-uniform convergence condition for computability. -/
theorem main :
    (∀ (f : ℝ → ℝ → ℝ) (x : ℝ),
      (∃ L : ℝ, Tendsto (f x) atTop (𝓝 L)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y z : ℝ,
        Y ≤ y → Y ≤ z → dist (f x y) (f x z) < ε) ∧
    (∃ f : ℝ → ℝ → ℝ, ComputableReal₂ f ∧
      ∀ x L : ℝ, ¬ Tendsto (f x) atTop (𝓝 L)) ∧
    (∃ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ), ComputableReal₂ f ∧
      (∀ x, Tendsto (f x) atTop (𝓝 (g x))) ∧ ¬ ComputableReal g) ∧
    (∀ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ), ComputableReal₂ f →
      (∀ x, Tendsto (f x) atTop (𝓝 (g x))) →
      (∃ T : ℕ × ℕ → ℕ, Computable T ∧ ∀ (R n : ℕ) (x y : ℝ),
        |x| ≤ R → (T (R,n) : ℝ) ≤ y → dist (f x y) (g x) ≤ err n) →
      ComputableReal g) := by sorry
end
end OMA.S_mo_253561
