import OMAStatements.S_oeis_a361534

-- Reduction oeis-a361534.R2 of A361534: Let h,i,j be the latest 3 terms in the sequence, starting with a(1)=1, a(2)=2, a(3)=3. Let R = rad(h*i*j), where rad is A007947, a
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split into existence, permutation, and prime order, separating the two conjuncts that R1 combines.

namespace OMA.R_oeis_a361534_R2

open OMA.S_oeis_a361534

/-- H1: existence of a sequence starting 1, 2, 3 and following the greedy rule. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))

/-- H2: every sequence following the greedy rule is a permutation of the positive integers. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    Set.BijOn a Set.univ (Set.Ioi 0)

/-- H3: every sequence following the greedy rule lists the primes in increasing order. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a361534.main := by
  rintro ⟨a, h0, h1, h2, hrec⟩ hperm horder
  exact ⟨a, h0, h1, h2, hrec, hperm a h0 h1 h2 hrec, horder a h0 h1 h2 hrec⟩

end OMA.R_oeis_a361534_R2
