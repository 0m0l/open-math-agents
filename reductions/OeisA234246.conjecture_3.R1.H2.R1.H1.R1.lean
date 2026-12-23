import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1
import Mathlib.Tactic

-- Reduction OeisA234246.conjecture_3.R1.H2.R1.H1.R1 of step
-- OeisA234246.conjecture_3.R1.H2.R1.H1
-- Credit: @EN1AK

/-!
The computations of Oliveira e Silva, Herzog and Pardi (Math. Comp. 83
(2014), Table 4) give least-prime bounds `103`, `331`, and `9781` on the
three finite ranges below.  We isolate those ranges as independently
checkable numerical statements.  Only the genuinely open range beyond
`4 * 10^18` retains the quantitative Goldbach assertion.
-/

namespace OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1

/-- The numerical bound below `5372`. -/
def H1 : Prop :=
  ∀ e : ℕ, 8 ≤ e → e < 5372 → Even e → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = e ∧ p ≤ 103

/-- The numerical bound from `5372` through `156496`. -/
def H2 : Prop :=
  ∀ e : ℕ, 5372 ≤ e → e ≤ 156496 → Even e → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = e ∧ p ≤ 331

/-- The numerical bound through `4 * 10^18`. -/
def H3 : Prop :=
  ∀ e : ℕ, 156496 < e → e ≤ 4000000000000000000 → Even e → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = e ∧ p ≤ 9781

/-- The unresolved quantitative Goldbach assertion beyond the published table. -/
def H4 : Prop :=
  ∀ e : ℕ, 4000000000000000000 < e → Even e →
    ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → 3 ∣ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧
      (p ≤ 128 ∨ 16 * p < e)

private lemma pair_ne_of_three_dvd {e p q : ℕ} (he : 8 ≤ e) (h3 : 3 ∣ e)
    (hp : p.Prime) (hsum : p + q = e) : p ≠ q := by
  intro hpq
  have hd : 3 ∣ 2 * p := by
    rw [← hpq] at hsum
    omega
  have hdp : 3 ∣ p := by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp hd with h | h
    · norm_num at h
    · exact h
  have hp3 : p = 3 := by
    rcases (Nat.dvd_prime hp).mp hdp with h | h
    · norm_num at h
    · exact h.symm
  subst p
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA234246_conjecture_3_R1_H2_R1.H1 := by
  intro hlow hmid hhigh htail e he heven hs h3
  by_cases h5372 : e < 5372
  · obtain ⟨p, q, hp, hq, hsum, hp103⟩ := hlow e he h5372 heven h3
    exact ⟨p, q, hp, hq, pair_ne_of_three_dvd he h3 hp hsum, hsum,
      Or.inl (by omega)⟩
  by_cases h156496 : e ≤ 156496
  · obtain ⟨p, q, hp, hq, hsum, hp331⟩ :=
      hmid e (by omega) h156496 heven h3
    exact ⟨p, q, hp, hq, pair_ne_of_three_dvd he h3 hp hsum, hsum,
      Or.inr (by omega)⟩
  by_cases hlimit : e ≤ 4000000000000000000
  · obtain ⟨p, q, hp, hq, hsum, hp9781⟩ :=
      hhigh e (by omega) hlimit heven h3
    exact ⟨p, q, hp, hq, pair_ne_of_three_dvd he h3 hp hsum, hsum,
      Or.inr (by omega)⟩
  · exact htail e (by omega) heven hs h3

end OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1
