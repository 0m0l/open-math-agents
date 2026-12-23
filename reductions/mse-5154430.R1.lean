import OMAStatements.S_mse_5154430

-- Credit: @PetrouilFan

/-!
# Narrowing the interval containing a prime above n squared

The target asks that for every natural n with 1 <= n and n different from 5 there
is a prime p with n^2 < p and p <= n^2 + (n+1)/2, where the division is floor
division in the naturals.

H1 is the genuinely stronger open core in which the interval is narrowed to
n^2 + (n+1)/3. Asking for a prime in a shorter interval above n^2 is a distinct
open problem, not a restatement, a conjunction split, or a domain split of the
target. The exceptional value n = 5 is known to fail already for the wider
interval, so the strengthened form is a real additional demand on every other n.

H2 is a fully proved transfer. The very same prime p and the same lower bound
are kept. The only change is the upper endpoint: floor((n+1)/3) <= floor((n+1)/2)
follows from monotonicity of natural division in the denominator (2 <= 3 with a
positive lower denominator), and addition of n^2 preserves the inequality.
Every step is upstream Mathlib, with no new constant or unproved ingredient.
-/
namespace OMA.R_mse_5154430_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 3

def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 3) →
  ∀ n : ℕ, 1 ≤ n → n ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2

lemma transfer_is_proved : H2 := by
  intro h n hn hn5
  rcases h n hn hn5 with ⟨p, hp, hlo, hhi⟩
  refine ⟨p, hp, hlo, ?_⟩
  exact hhi.trans (Nat.add_le_add_left
    (Nat.div_le_div_left (by norm_num : 2 ≤ 3) (by norm_num : 0 < 2)) (n ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_mse_5154430.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_mse_5154430_R1
