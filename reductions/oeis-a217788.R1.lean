import OMAStatements.S_oeis_a217788

-- Reduction oeis-a217788.R1 of A217788: Least integer s > p_n such that sum_{k=1}^n p_k*s^(n-k) (the number [p_1,...,p_n] in base s) is prime, where p_k denotes the k-th prime.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Sun's conjecture has two parts, for all integers n >= m > 0: the number [p_m, ..., p_n] read in
-- base s is prime for infinitely many bases s > p_n, and the smallest such base does not exceed
-- (n+1)(m+n+1). The two parts do not imply each other: the second one produces a single base and
-- the first one gives no bound. One hypothesis per part:
-- H1 (infinitude): for all n >= m > 0 the set of bases s > p_n making [p_m, ..., p_n] prime is infinite.
-- H2 (bound): for all n >= m > 0 some base s with p_n < s <= (n+1)(m+n+1) makes [p_m, ..., p_n] prime.
-- main is the conjunction of the two parts.

open OMA.S_oeis_a217788

namespace OMA.R_oeis_a217788_R1

def H1 : Prop := ∀ m n : ℕ, 0 < m → m ≤ n → Set.Infinite {s : ℕ | pr n < s ∧ (v m n s).Prime}

def H2 : Prop := ∀ m n : ℕ, 0 < m → m ≤ n →
  ∃ s : ℕ, pr n < s ∧ s ≤ (n + 1) * (m + n + 1) ∧ (v m n s).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217788.main := by
  intro h1 h2 m n hm hmn
  exact ⟨h1 m n hm hmn, h2 m n hm hmn⟩

end OMA.R_oeis_a217788_R1
