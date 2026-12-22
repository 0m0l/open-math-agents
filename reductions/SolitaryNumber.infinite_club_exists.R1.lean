import FormalConjectures.Wikipedia.SolitaryNumber

-- Reduction SolitaryNumber.infinite_club_exists.R1 of Existence of an infinite club.
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduced-Fraction Abundancy Reduction (`SolitaryNumber.infinite_club_exists`)

Eliminates the `Friendly` equivalence relation and reduces existence of an infinite abundancy
club to the reduced-fraction divisor-sum equation `σ(b * k) = a * k`:
- `H1` (provable club witness): if `{m : ℕ | 0 < m ∧ σ 1 m * b = a * m}` is infinite with `0 < b`,
  picking any element `n` yields an infinite club `{m | Friendly m n}`.
- `H2` (provable multiple pullback): if `{k : ℕ | 0 < k ∧ σ 1 (b * k) = a * k}` is infinite
  with `0 < b`, its image under `k ↦ b * k` shows `{m | 0 < m ∧ σ 1 m * b = a * m}` is infinite.
- `H3` (equivalent open core): there exist coprime integers `0 < b < a` with infinitely many
  positive `k` satisfying `σ 1 (b * k) = a * k`.
-/

namespace OMA.R_SolitaryNumber_infinite_club_exists_R1

def H1 : Prop :=
  ∀ a b : ℕ, 0 < b →
    {m : ℕ | 0 < m ∧ ArithmeticFunction.sigma 1 m * b = a * m}.Infinite →
    ∃ n : ℕ, 0 < n ∧ {m : ℕ | SolitaryNumber.Friendly m n}.Infinite

def H2 : Prop :=
  ∀ a b : ℕ, 0 < b →
    {k : ℕ | 0 < k ∧ ArithmeticFunction.sigma 1 (b * k) = a * k}.Infinite →
    {m : ℕ | 0 < m ∧ ArithmeticFunction.sigma 1 m * b = a * m}.Infinite

def H3 : Prop :=
  ∃ a b : ℕ, 0 < b ∧ b < a ∧ Nat.Coprime a b ∧
    {k : ℕ | 0 < k ∧ ArithmeticFunction.sigma 1 (b * k) = a * k}.Infinite

theorem main : H1 → H2 → H3 → type_of% @SolitaryNumber.infinite_club_exists := by
  rintro hclub hmul ⟨a, b, hb, _, _, hinf⟩
  exact hclub a b hb (hmul a b hb hinf)

end OMA.R_SolitaryNumber_infinite_club_exists_R1
