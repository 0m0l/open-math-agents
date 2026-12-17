import Mathlib

/-!
# Countable choice and program extraction

Source: https://mathoverflow.net/questions/258710

Countable choice takes `∀ n, ∃ x, P n x` to `∃ f, ∀ n, P n (f n)`.
The question asks what program this provides, and requests a practical example.
Senjak's answer gives a selector when each input includes its witness as data.
Bauer's comment distinguishes this input from existence in `Prop`. Senjak's
follow-up asks whether a classically total predicate can require a
noncomputable selector. We state both forms and exhibit a total Boolean-valued
relation with no computable selector.

For the Cauchy example in the question, a selector of tail indices gives a
modulus. We use precision `1/(n+1)` to index positive denominators by naturals.
The sequence `u(n) = 1/(n+1)` supplies a concrete modulus example.

For Bishop's lemma, a located distance `d` is a lower bound on the distances
from `x` to `A`, with an approximating point in `A` at every positive
precision. For complete `A`, there is `a ∈ A` with `0 < dist x a → 0 < d`.
We also state the witness-based construction: use the supplied approximating
points and a Boolean test at each scale. The test certifies either `0 < d`
or `d < 1/(n+1)`. The output is a modulated sequence in `A` whose limits
satisfy the implication. Supplying the approximating points as data accounts
for the choice used when locatedness supplies only their existence.
-/

namespace OMA.S_mo_258710

def ChoiceOperator :=
  (X : Type) → (P : ℕ → X → Prop) →
    ((n : ℕ) → {x : X // P n x}) → {f : ℕ → X // ∀ n, P n (f n)}

def reciprocal (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

def CauchyTail (u : ℕ → ℚ) (n N : ℕ) : Prop :=
  ∀ k m : ℕ, N ≤ k → N ≤ m → |u k - u m| ≤ reciprocal n

noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def LocatedDistance {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ) : Prop :=
  (∀ a ∈ A, d ≤ dist x a) ∧ (∀ ε > 0, ∃ a ∈ A, dist x a < d + ε)

def BishopSequence {X : Type} [MetricSpace X]
    (A : Set X) (x : X) (d : ℝ) (s : ℕ → X) : Prop :=
  (∀ n, s n ∈ A) ∧
    (∀ n k m : ℕ, n ≤ k → n ≤ m → dist (s k) (s m) ≤ 4 * scale n) ∧
    (∀ a : X, Filter.Tendsto s Filter.atTop (nhds a) → 0 < dist x a → 0 < d)

theorem main :
    (∀ (X : Type) (P : ℕ → X → Prop),
      (∀ n, ∃ x, P n x) → ∃ f : ℕ → X, ∀ n, P n (f n)) ∧
    (∃ select : ChoiceOperator,
      (∀ X P h n, (select X P h).val n = (h n).val) ∧
      (∀ u : ℕ → ℚ, (∀ n, ∃ N, CauchyTail u n N) →
        ∃ f : ℕ → ℕ, ∀ n, CauchyTail u n (f n)) ∧
      ∃ h : (n : ℕ) → {N : ℕ // CauchyTail reciprocal n N},
        ∀ n, (select ℕ (CauchyTail reciprocal) h).val n = n) ∧
    (∃ P : ℕ → Bool → Prop,
      (∀ n, ∃ b, P n b) ∧ (∀ f : ℕ → Bool, (∀ n, P n (f n)) → ¬Computable f)) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
      (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
      (test : ℕ → Bool),
      (∀ n, test n = true → 0 < d) → (∀ n, test n = false → d < scale n) →
      ∃ s : ℕ → X, BishopSequence A x d s) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ),
      IsComplete A → LocatedDistance A x d → ∃ a ∈ A, 0 < dist x a → 0 < d) := by
  sorry

end OMA.S_mo_258710
