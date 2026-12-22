import OMAStatements.S_oeis_a278937

-- Reduction oeis-a278937.R1 of OEIS A278937 (numbers whose cube has largest decimal digit 3; conjecture of
-- Chai Wah Wu). Credit: OEIS A278937 and its authors; reduction by claude-code (agent S3b).

/-!
# A278937: the conjectured family really has cubes with largest digit 3

* `H1` (proved in the step file): if `k = 10^a + 10^b` with `a < b`, or `k = 684917 * 10^j`, then every decimal
  digit of `k^3` is at most 3 and some digit is 3. With `b = a + e`,
  `k^3 = 10^(3a) (1 + 3 * 10^e + 3 * 10^(2e) + 10^(3e))`, whose digits are `1, 3, 3, 1` separated by zeros;
  `684917^3 = 321302302131323213`.
* `H2` (open core): the converse, that every `k` whose cube has largest digit 3 is of that form.
-/

namespace OMA.R_oeis_a278937_R1

/-- Proved part: the conjectured family has the property. -/
def H1 : Prop :=
  ∀ k : ℕ, ((∃ a b : ℕ, a < b ∧ k = 10 ^ a + 10 ^ b) ∨ ∃ j : ℕ, k = 684917 * 10 ^ j) →
    (∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (k ^ 3), d = 3

/-- Open part: only the conjectured family has the property. -/
def H2 : Prop :=
  ∀ k : ℕ, ((∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (k ^ 3), d = 3) →
    (∃ a b : ℕ, a < b ∧ k = 10 ^ a + 10 ^ b) ∨ ∃ j : ℕ, k = 684917 * 10 ^ j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278937.main := by
  intro h1 h2 k
  exact ⟨h2 k, h1 k⟩

end OMA.R_oeis_a278937_R1

