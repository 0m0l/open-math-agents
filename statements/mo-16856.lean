import Mathlib

/-! # Confidence in linear regression results
Source: https://mathoverflow.net/questions/16856 -/

namespace OMA.S_mo_16856

abbrev Data (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
abbrev Interval := ℕ × ℕ

/-- Half-open index intervals containing at least three observations. -/
def Fits {n : ℕ} (d : Data n) (I : Interval) : Prop :=
  I.1 + 3 ≤ I.2 ∧ I.2 ≤ n ∧ ∃ m b : ℝ,
    ∀ t : Fin n, I.1 ≤ t.val → t.val < I.2 → d.2 t = m * d.1 t + b

/-- Probability of observing the specified full data. -/
noncomputable def evidence {n : ℕ} (P : PMF (Data n × Interval)) (d : Data n) : ENNReal :=
  ∑' I : Interval, P (d, I)

/-- Conditional probability of the designated underlying interval given the data. -/
noncomputable def posterior {n : ℕ} (P : PMF (Data n × Interval)) (d : Data n)
    (I : Interval) : ENNReal := P (d, I) / evidence P d

/-- The exact-fit assumptions do not identify a most likely underlying interval:
observationally equivalent models can have different unique posterior maximizers. -/
theorem main :
    ∃ (n : ℕ) (d : Data n) (I J : Interval) (P Q : PMF (Data n × Interval)),
      Function.Injective d.1 ∧ I ≠ J ∧ Fits d I ∧ Fits d J ∧
      (∀ (e : Data n) (K : Interval), P (e, K) ≠ 0 → Fits e K) ∧
      (∀ (e : Data n) (K : Interval), Q (e, K) ≠ 0 → Fits e K) ∧
      (∀ e, evidence P e = evidence Q e) ∧ evidence P d = 1 ∧
      (∀ K, K ≠ I → posterior P d K < posterior P d I) ∧
      (∀ K, K ≠ J → posterior Q d K < posterior Q d J) := by sorry

end OMA.S_mo_16856
