import FormalConjectures.ErdosProblems.«264»

-- Reduction Erdos264.erdos_264.parts.ii.R2 of Erdős Problem 264 — ii
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the bounded perturbation core by the perturbation bound B = 1 versus B > 1.

namespace OMA.R_Erdos264_erdos_264_parts_ii_R2

/-- H1: the bounded-perturbation tail case with bound B = 1. -/
def H1 : Prop :=
  ∀ (N0 : ℕ) (b : ℕ → ℤ),
    1 < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (1 : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

/-- H2: the bounded-perturbation tail case with B > 1. -/
def H2 : Prop :=
  ∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 < B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

/-- H3: the rational prefix-splitting bridge from bounded tails to the target. -/
def H3 : Prop :=
  (∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))) →
  Erdos264.IsIrrationalitySequence Nat.factorial

theorem main : H1 → H2 → H3 → type_of% @Erdos264.erdos_264.parts.ii := by
  intro h1 h2 h3
  apply h3
  intro B N0 b hB hBN hb
  rcases lt_or_eq_of_le hB with hBgt | hBeq
  · exact h2 B N0 b hBgt hBN hb
  · subst B
    exact h1 N0 b hBN hb

end OMA.R_Erdos264_erdos_264_parts_ii_R2
