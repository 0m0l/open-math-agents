import Mathlib

/-!
# Finite long-run Cesaro average of the random recursive sequence?
Source: https://mathoverflow.net/questions/435206
Credit: @jaredwilder

READING CHOICES:
- The sequence is indexed from zero for Lean: a 0=1 and b 0=0
  correspond exactly to the source's a_1=1 and b_1=0.
- Boolean path w n models the Bernoulli choice at step n: true increments b,
  false resets b. At lambda=0 or 1 only the probability-one path is allowed.
  For interior lambda the path may be arbitrary. This pathwise model is
  stronger than the almost-sure reading but the disproof uses only lambda=0.
- a uses the source's if-then-else recursion with epsilon and gamma.
- A closed-form real-valued limit valid for every lambda,epsilon∈[0,1],
  gamma≥0 is represented by a function F of those parameters.
- main negates the existence of such a universally finite REAL limit.
  It does not deny that an extended-real (+infinity) description or a
  finite limit for some restricted parameters may be possible.
- In fact epsilon=1 makes a_n=n irrespective of any b path; its average
  diverges, so this is a probability-one counterexample on the given range.
-/

namespace OMA.S_mo_435206

def b (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if ω n then b ω n + 1 else 0

noncomputable def a (ε γ : ℝ) (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      if a ε γ ω n - b ω (n + 1) < γ then
        a ε γ ω n + 1
      else
        (1 - ε) * (b ω (n + 1) + 1) + ε * (a ε γ ω n + 1)

noncomputable def average (ε γ : ℝ) (ω : ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, a ε γ ω i) / (N : ℝ)

def Allowed (lam : ℝ) (ω : ℕ → Bool) : Prop :=
  (lam = 0 → ∀ n, ω n = false) ∧ (lam = 1 → ∀ n, ω n = true)

def Params (lam ε γ : ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ γ

theorem main :
    ¬ ∃ F : ℝ → ℝ → ℝ → ℝ,
      ∀ lam ε γ : ℝ, Params lam ε γ →
        ∀ ω : ℕ → Bool, Allowed lam ω →
          Filter.Tendsto (average ε γ ω) Filter.atTop (nhds (F lam ε γ)) := by
  sorry

end OMA.S_mo_435206
