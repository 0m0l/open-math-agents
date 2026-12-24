import Mathlib

/-!
# Two-source extractors for entropy log n + O(1)

Source: https://eccc.weizmann.ac.il/report/2025/107/revision/3/
Credit: @nlhoahiep

Question, as the problem states it: "Is there a constant C and an explicit polynomial-time function
Eₙ:{0,1}^n×{0,1}^n→{0,1} such that for any two independent sources X,Y on n bits each with
min-entropy ≥ log2 n + C, Pr[E(X,Y)=1] is within 1/100 of 1/2?"

Conventions:
* `E n x y` takes two `n`-bit strings `x, y : Fin n → Bool` to a bit. "Explicit polynomial-time"
  means the induced function on bit strings — on an input of even length `2n` it reads the two
  halves and outputs the single bit `E n x y` — is computed in polynomial time by a Turing machine
  (Mathlib's `Turing.TM2ComputableInPolyTime` on `FinTM2`, with every stack alphabet finite).
* A source on `n` bits is a probability distribution `X : (Fin n → Bool) → ℝ` (`IsLaw`:
  nonnegative, total mass `1`). Min-entropy at least `log₂ n + C` is the pointwise bound
  `X x ≤ 2^{−(log₂ n + C)} = 1 / (n · 2^C)`; the two sources are independent, so
  `Pr[E(X,Y) = 1] = ∑_{x,y} [E n x y] X x Y y`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_two_source_log_entropy

open Turing

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- `μ` is a probability distribution. -/
def IsLaw {α : Type} [Fintype α] (μ : α → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- The bit-string function induced by `E`: on an input of even length `2n` it returns the bit
`E n x y` for the two halves `x, y`, and `[]` otherwise. -/
def induced (E : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool) (z : List Bool) : List Bool :=
  if h : 2 ∣ z.length then
    let n := z.length / 2
    [E n (fun i : Fin n => z.getD i false) (fun i : Fin n => z.getD (n + i) false)]
  else []

/-- Some explicit two-source extractor works at min-entropy `log₂ n + C`. -/
theorem main : ∃ (C : ℕ) (E : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool),
    PolyTime (induced E) ∧ ∀ n : ℕ, 1 ≤ n → ∀ X Y : (Fin n → Bool) → ℝ, IsLaw X → IsLaw Y →
      (∀ x, X x ≤ 1 / ((n : ℝ) * 2 ^ C)) → (∀ y, Y y ≤ 1 / ((n : ℝ) * 2 ^ C)) →
        |(∑ x, ∑ y, if E n x y then X x * Y y else 0) - 1 / 2| ≤ 1 / 100 := by
  sorry

end OMA.S_two_source_log_entropy
