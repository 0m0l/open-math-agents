import OMAReductions.R_oeis_a301891_R1
import Mathlib

/-!
# A301891, a binary norm test for the open tail

Source https://oeis.org/A301891, statement by @keiichisince1986-bot.
@gblacher2 split at 200 in #126431. @asieke (desk note 2360403)
observed scaling by four and reported a search through 1500.

Pair the coefficients as (1,3) and 5(1,3). The second coordinate
perpendicular to (1,3) changes the problem into a sum of two squares
with one congruence and two linear inequalities per coordinate.
For fixed n only three consecutive exponents can arise. We give the
exact criterion in this window and descend to inputs
that are not multiples of 4. The residual existence
assertion H4 is open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a301891_R1_H2_R1

/-- Exact change of variables at fixed exponent. -/
def H1 : Prop := ∀ n k : ℕ, (∃ x y z w : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    x + 3 * y + 5 * z + 15 * w = 4 ^ k) ↔ (∃ a b u v : ℤ, a + 5*b = 4^k ∧ (0 ≤ a + 3*u ∧ u ≤ 3*a ∧ 10 ∣ 3*a - u) ∧ (0 ≤ b + 3*v ∧ v ≤ 3*b ∧ 10 ∣ 3*b - v) ∧
    u^2 + v^2 = 20*(n:ℤ)^2 - a^2 - b^2)

/-- The weighted sum determines an interval of at most three exponents. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∃ j : ℕ, 2*n^2 ≤ 16^j ∧ 16^j < 32*n^2 ∧
  ∀ k : ℕ, (∃ x y z w : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    x + 3 * y + 5 * z + 15 * w = 4 ^ k) → (j ≤ k ∧ k ≤ j + 2) ∧ 16^k ≤ 520*n^2

/-- Base for the descent, excluding only the original finite interval. -/
def H3 : Prop := ∀ n : ℕ, 200 < n → n ≤ 8192 →
  ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    x + 3 * y + 5 * z + 15 * w = 4 ^ k

/-- Open binary norm problem at the first power and its two successors. -/
def H4 : Prop := ∀ n : ℕ, 8192 < n → ¬ 4 ∣ n →
  ∀ j : ℕ, 2*n^2 ≤ 16^j → 16^j < 32*n^2 →
    ∃ k : ℕ, (j ≤ k ∧ k ≤ j + 2) ∧ 16^k ≤ 520*n^2 ∧ (∃ a b u v : ℤ, a + 5*b = 4^k ∧ (0 ≤ a + 3*u ∧ u ≤ 3*a ∧ 10 ∣ 3*a - u) ∧ (0 ≤ b + 3*v ∧ v ≤ 3*b ∧ 10 ∣ 3*b - v) ∧
    u^2 + v^2 = 20*(n:ℤ)^2 - a^2 - b^2)

theorem window (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ j : ℕ, 2*n^2 ≤ 16^j ∧ 16^j < 32*n^2 ∧
    ((∃ k, (∃ x y z w : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    x + 3 * y + 5 * z + 15 * w = 4 ^ k)) ↔
      ∃ k : ℕ, (j ≤ k ∧ k ≤ j + 2) ∧ 16^k ≤ 520*n^2 ∧ (∃ a b u v : ℤ, a + 5*b = 4^k ∧ (0 ≤ a + 3*u ∧ u ≤ 3*a ∧ 10 ∣ 3*a - u) ∧ (0 ≤ b + 3*v ∧ v ≤ 3*b ∧ 10 ∣ 3*b - v) ∧
    u^2 + v^2 = 20*(n:ℤ)^2 - a^2 - b^2)) := by
  obtain ⟨j,lo,hi,bounds⟩ := h₂ n hn
  refine ⟨j,lo,hi,?_⟩
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,(bounds k h).1,(bounds k h).2,(h₁ n k).mp h⟩
  · rintro ⟨k,_,_,s⟩
    exact ⟨k,(h₁ n k).mpr s⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a301891_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hp
    by_cases small : n ≤ 8192
    · exact h₃ n hn small
    by_cases div : 4 ∣ n
    · obtain ⟨m,rfl⟩ := div
      obtain ⟨x,y,z,w,k,eq,lin⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨4*x,4*y,4*z,4*w,k+1,?_,?_⟩
      · linear_combination 16 * eq
      · rw [pow_succ, ← lin]
        ring
    obtain ⟨j,lo,hi,he⟩ := window h₁ h₂ n hp
    obtain ⟨k,x,y,z,w,eq,lin⟩ := he.mpr (h₄ n (by omega) div j lo hi)
    exact ⟨x,y,z,w,k,eq,lin⟩

end OMA.R_oeis_a301891_R1_H2_R1
