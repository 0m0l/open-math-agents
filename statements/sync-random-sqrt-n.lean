import Mathlib

/-!
# Random two-letter automata: reset words of order sqrt(n)

Source: https://arxiv.org/abs/2207.14108
Credit: @nlhoahiep

Question, as the problem states it: "Choose two maps a, b from {1..n} to itself uniformly at random.
Is there a constant C such that the probability that {a, b} has a reset word of length at most
C*sqrt(n) tends to 1?"

Conventions:
* `{1..n}` is `Fin n`. A word over `{a, b}` is a list of maps from `{a, b}`; it is a reset word when
  the composite map it defines is constant. Reading order does not matter for the existence of a
  reset word of a given length (reversing a word reverses the composition), so the word is applied
  left to right.
* The pair `(a, b)` is uniform on the `n^{2n}` pairs of maps; `prob n C` is the fraction of pairs
  with a reset word of length at most `C √n`. The constant `C` is real (and positive).

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_sync_random_sqrt_n

/-- The map defined by a word `w` over `{a, b}` (`false ↦ a`, `true ↦ b`), applied left to right. -/
def run {n : ℕ} (a b : Fin n → Fin n) (w : List Bool) (q : Fin n) : Fin n :=
  w.foldl (fun s c => if c then b s else a s) q

/-- `{a, b}` has a reset word of length at most `ℓ`. -/
def HasShortReset {n : ℕ} (a b : Fin n → Fin n) (ℓ : ℝ) : Prop :=
  ∃ w : List Bool, (w.length : ℝ) ≤ ℓ ∧ ∀ p q, run a b w p = run a b w q

open Classical in
/-- The probability that two uniformly random maps on `n` points have a reset word of length at
most `C √n`. -/
noncomputable def prob (n : ℕ) (C : ℝ) : ℝ :=
  ((Finset.univ.filter fun ab : (Fin n → Fin n) × (Fin n → Fin n) =>
      HasShortReset ab.1 ab.2 (C * Real.sqrt n)).card : ℝ) / (Fintype.card ((Fin n → Fin n) × (Fin n → Fin n)) : ℝ)

/-- For some constant `C`, random pairs of maps have reset words of length `C √n` with
probability tending to `1`. -/
theorem main : ∃ C : ℝ, 0 < C ∧ Filter.Tendsto (fun n : ℕ => prob n C) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_sync_random_sqrt_n
