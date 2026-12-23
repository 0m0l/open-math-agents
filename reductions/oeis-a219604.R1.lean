import OMAStatements.S_oeis_a219604

/-!
# Reduction of OEIS A219604 (every odd m > 9 other than 77 is p + 4q with p, q prime)

`OMA.S_oeis_a219604.main` states the conjecture of the entry. We split the range:

* `H1`: every odd m with 9 < m, m ≠ 77 and m ≤ 2·20000 + 1 is p + 4q with p, q prime. This
  is a finite computation; the step proof checks it in the Lean kernel (one witness q per m, tested
  against a bitset prime sieve).
* `H2`: the same for every larger odd m. This is the open part of the conjecture; the entry gives no
  proof, only data, and the statement file reports a brute-force check only below m = 40000.
-/

namespace OMA.R_oeis_a219604_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 9 < m → m ≠ 77 → m ≤ 2 * 20000 + 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

/-- The open tail. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 9 < m → m ≠ 77 → 2 * 20000 + 1 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219604.main := by
  intro h1 h2 m hm he0 he1
  by_cases h : m ≤ 2 * 20000 + 1
  · exact h1 m hm he0 he1 h
  · exact h2 m hm he0 he1 (by omega)

end OMA.R_oeis_a219604_R1
