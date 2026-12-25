import OMAReductions.R_oeis_a213525_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A213525, statement by Sudharsan Rajendiran.
-- Parent reduction by @thatoneguy006 (#125799).

/-- Advancing by seven lowers the remainder by 7u + 17. Stop just before
it would become negative, when the remainder is small enough. -/
private lemma lastCandidate (n : ℤ) (k : ℕ) :
    ∀ u q : ℤ, 70 ≤ u → 0 ≤ q → q.toNat = k → 6*n + 15*u = 7*u^2 + 14*q →
    ∃ v r : ℤ, 0 ≤ v ∧ 0 ≤ r ∧ 6*n + 15*v = 7*v^2 + 14*r ∧
      6*n + 15*(v+7) < 7*(v+7)^2 ∧ 4*r ≤ v^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u q hu hq hk he
    by_cases h : 7*u + 17 ≤ q
    · refine ih (q - (7*u + 17)).toNat (by omega) (u+7) (q - (7*u + 17))
        (by omega) (by omega) rfl ?_
      nlinarith only [he]
    · refine ⟨u, q, by omega, hq, he, ?_, ?_⟩
      · nlinarith only [he, h]
      · nlinarith [sq_nonneg (u - 70)]

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1.H1 := by
  intro n hn
  -- In the class u ≡ n (mod 7), the only other divisibility condition is parity.
  let u : ℤ := 70 + (n : ℤ) % 7
  have hu : 70 ≤ u := by unfold u; omega
  have hub : u ≤ 76 := by unfold u; omega
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (n : ℤ) = u + 7*x := by
    exact ⟨(n : ℤ) / 7 - 10, by unfold u; omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, 3*u - u^2 = 2*p := by
    obtain ⟨b, hb|hb⟩ : ∃ b : ℤ, u = 2*b ∨ u = 2*b + 1 := ⟨u / 2, by omega⟩
    · exact ⟨3*b - 2*b^2, by rw [hb]; ring⟩
    · exact ⟨(2*b+1)*(1-b), by rw [hb]; ring⟩
  have he : 6*(n : ℤ) + 15*u = 7*u^2 + 14*(3*x+p) := by
    linarith only [hx, hp]
  have hn' : (1274522 : ℤ) < n := by omega
  have hq : 0 ≤ 3*x+p := by
    nlinarith only [he, hn', hu, mul_nonneg (sub_nonneg.mpr hub) (show 0 ≤ u by omega)]
  exact lastCandidate n _ u (3*x+p) hu hq rfl he
