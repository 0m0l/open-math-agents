import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2

/-!
Split the divisible-by-four large-deficit problem
`Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H2` (`2 ≤ a ≤ m - 4`, odd `q ≥ 9`,
`2^(m-1) < 2^a * q < 2^m`) by separating three infinite large-prime families
that admit exact `q`-independent or sub-linear Sylow-tower bounds across all `m`:

* `H1`: large-prime squares `q = p^2` with `p` prime and `2^a < p`;
* `H2`: super-increasing squarefree odd prime chains `q = ps.prod` with
  `ps.length ≥ 2`, `p_0 > 2^a`, and each `p_i > 2^a * p_0 * ... * p_{i-1}`;
* `H3`: large single primes `q = p` with `p ≥ 9` and `2^a < p`;
* `H4`: all remaining pairs `(a, q)`.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1

/-- Large-prime squares `2^a * p^2` with `p > 2^a`. -/
def H1 : Prop :=
  ∀ a p m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → p.Prime → 2 ^ a < p →
    2 ^ (m - 1) < 2 ^ a * p ^ 2 → 2 ^ a * p ^ 2 < 2 ^ m →
    Erdos1160.g (2 ^ a * p ^ 2) ≤ Erdos1160.g (2 ^ m)

/-- Super-increasing squarefree odd prime chains `2^a * ps.prod` of length at least `2`. -/
def H2 : Prop :=
  ∀ a m : ℕ, ∀ ps : List ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 →
    2 ≤ ps.length → (∀ p ∈ ps, p.Prime) →
    (∀ i : Fin ps.length, 2 ^ a * (ps.take i.1).prod < ps[i]) →
    2 ^ (m - 1) < 2 ^ a * ps.prod → 2 ^ a * ps.prod < 2 ^ m →
    Erdos1160.g (2 ^ a * ps.prod) ≤ Erdos1160.g (2 ^ m)

/-- Large single primes `2^a * p` with `p ≥ 9` and `p > 2^a`. -/
def H3 : Prop :=
  ∀ a p m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → p.Prime → 9 ≤ p → 2 ^ a < p →
    2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Remaining divisible-by-four orders in `(2^(m-1), 2^m)`. -/
def H4 : Prop :=
  ∀ a q m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    (¬ ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ q = p ^ 2) →
    (¬ ∃ ps : List ℕ, 2 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime) ∧
      (∀ i : Fin ps.length, 2 ^ a * (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    (¬ (q.Prime ∧ 2 ^ a < q)) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    Erdos1160.g (2 ^ a * q) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 a q m hm ha ham hodd hq9 hlo hhi
  by_cases c1 : ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ q = p ^ 2
  · rcases c1 with ⟨p, hp, hgt, rfl⟩
    exact h1 a p m hm ha ham hp hgt hlo hhi
  · by_cases c2 : ∃ ps : List ℕ, 2 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime) ∧
        (∀ i : Fin ps.length, 2 ^ a * (ps.take i.1).prod < ps[i]) ∧ q = ps.prod
    · rcases c2 with ⟨ps, hlen, hpr, hsi, rfl⟩
      exact h2 a m ps hm ha ham hlen hpr hsi hlo hhi
    · by_cases c3 : q.Prime ∧ 2 ^ a < q
      · exact h3 a q m hm ha ham c3.1 hq9 c3.2 hlo hhi
      · exact h4 a q m hm ha ham hodd hq9 c1 c2 c3 hlo hhi

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1
