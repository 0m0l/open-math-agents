import FormalConjectures.Other.BeaverMathOlympiad

/-!
# Canonical zero-hitting and milestone reduction of BMO#1

Reduction `BeaverMathOlympiad.beaver_math_olympiad_problem_1.R1` of Beaver Math Olympiad Problem 1
(`1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`, difficulty 60).

Credit: @gawydion

Eliminates the six universally quantified sequence parameters `(a, b, a_ini, a_rec, b_ini, b_rec)`
by proving uniqueness of the orbit `step^[n] (1, 2)`, proves that hitting `a i = b i` is equivalent
to the first coordinate hitting `0` (`(step^[j] (1, 2)).1 = 0`, since `2 * a + 1 ≥ 1 > 0` forces
any zero first coordinate to come from `a - b = 0` with `b ≤ a`), and splits the problem at the
step-60 milestone `(38871, 63039)`:
* `H1`: `step^[60] (1, 2) = (38871, 63039)` (finite prefix computation).
* `H2`: Starting from `(38871, 63039)`, the first coordinate eventually hits `0`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R1

private lemma orbit_eq {a b : ℕ → ℕ}
    (a_ini : a 0 = 1)
    (a_rec : ∀ n, a (n + 1) = if b n ≤ a n then a n - b n else 2 * a n + 1)
    (b_ini : b 0 = 2)
    (b_rec : ∀ n, b (n + 1) = if b n ≤ a n then 4 * b n + 2 else b n - a n) :
    ∀ n : ℕ,
      ((fun p : ℕ × ℕ => if p.2 ≤ p.1 then (p.1 - p.2, 4 * p.2 + 2) else (2 * p.1 + 1, p.2 - p.1))^[n] (1, 2)) =
        (a n, b n) := by
  intro n
  induction n with
  | zero =>
    simp [a_ini, b_ini]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [a_rec n, b_rec n]
    split_ifs <;> rfl

private lemma eq_of_next_fst_zero {a b : ℕ → ℕ}
    (a_rec : ∀ n, a (n + 1) = if b n ≤ a n then a n - b n else 2 * a n + 1)
    {n : ℕ} (h0 : a (n + 1) = 0) : a n = b n := by
  rw [a_rec n] at h0
  split_ifs at h0 <;> omega

/-- Milestone orbit value at step 60: `step^[60] (1, 2) = (38871, 63039)`. -/
def H1 : Prop :=
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.2 ≤ p.1 then (p.1 - p.2, 4 * p.2 + 2) else (2 * p.1 + 1, p.2 - p.1)
  step^[60] (1, 2) = (38871, 63039)

/-- From `(38871, 63039)`, the first coordinate of the BMO#1 orbit eventually hits `0`. -/
def H2 : Prop :=
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.2 ≤ p.1 then (p.1 - p.2, 4 * p.2 + 2) else (2 * p.1 + 1, p.2 - p.1)
  ∃ k : ℕ, (step^[k] (38871, 63039)).1 = 0

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_1 := by
  intro h1 h2 a b a_ini a_rec b_ini b_rec
  rcases h2 with ⟨k, hk⟩
  have hcomb :
      ((fun p : ℕ × ℕ => if p.2 ≤ p.1 then (p.1 - p.2, 4 * p.2 + 2) else (2 * p.1 + 1, p.2 - p.1))^[k + 60] (1, 2)).1 = 0 := by
    rw [Function.iterate_add_apply, h1]
    exact hk
  have horb := orbit_eq a_ini a_rec b_ini b_rec (k + 60)
  rw [horb] at hcomb
  change a (k + 60) = 0 at hcomb
  refine ⟨k + 59, ?_⟩
  exact eq_of_next_fst_zero a_rec (by simpa [Nat.add_assoc] using hcomb)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R1
