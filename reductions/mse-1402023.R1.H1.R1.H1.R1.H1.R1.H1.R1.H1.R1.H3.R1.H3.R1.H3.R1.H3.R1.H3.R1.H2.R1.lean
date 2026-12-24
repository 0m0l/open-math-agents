import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Half-exponent `t = 487`. Here `2 ^ 974 - 1 = 3 * 4871 * M * P * Q` with `M` of 98 bits, `P` of
388 bits and `Q` of 475 bits, and the filter value of this factorization is `64225`, not `1` modulo
`2 ^ 16`. So the leaf follows from the primality of the three large factors. `P - 1 = 2 * 487 * 5953 * C`
with `C` an unfactored composite of 110 digits, so `P` has no Lucas certificate yet: it is `H1`.
`H2` collects the two large primes that have complete Lucas certificate chains. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The 388-bit factor of `2 ^ 487 - 1` or `2 ^ 487 + 1` is prime. -/
def H1 : Prop :=
  Nat.Prime 586707256835938183351163074135744551682040291061952064486697351139689683584197041592347032684987014285885660198730427

/-- The 98-bit and 475-bit factors of `2 ^ 974 - 1` are prime. -/
def H2 : Prop :=
  Nat.Prime 227020551154913939039124941009 ∧
    Nat.Prime 82033219963138371097689272308258116841679442057301643873942124991182012434598644913857356023840478815121709542915222280972560231358838127531337

/-- The filter hypothesis fails once the factorization of `2 ^ (2 * t) - 1` is given as an
explicit list of primes; the binomial coefficients are computed as descending factorials. -/
theorem filter_false (t : ℕ) (l : List ℕ) (hprod : l.prod = 2 ^ (2 * t) - 1)
    (hp : ∀ p ∈ l, p.Prime)
    (hc : (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm]
  simp only [← Nat.primeFactorsList_count_eq, ← hperm.count_eq,
    Nat.choose_eq_descFactorial_div_factorial]
  exact hc

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨hM, hQ⟩ := h2
  intro t ht hlt hto htp hmc
  have key : ∀ l : List ℕ, l.prod = 2 ^ (2 * t) - 1 → (∀ p ∈ l, p.Prime) →
      (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
          2 ^ min 16 (2 * t + 1) ≠ 1 →
      (let A := 2 ^ t - 1
      let B := (2 ^ t + 1) / 3
      let poly (p e r : ℕ) :=
        1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
      let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
      let r := (2 * t + 2) / 3
      product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
      (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1) := by
    intro l e1 e2 e3 _ _ _ _ _ hf
    exact absurd hf (filter_false t l e1 e2 e3)
  have h487 : t = 487 := by omega
  subst h487
  have p3 : Nat.Prime 3 := by norm_num
  have p4871 : Nat.Prime 4871 := by norm_num
  exact key [3, 4871, 227020551154913939039124941009, 586707256835938183351163074135744551682040291061952064486697351139689683584197041592347032684987014285885660198730427, 82033219963138371097689272308258116841679442057301643873942124991182012434598644913857356023840478815121709542915222280972560231358838127531337]
    (by decide +kernel)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [p3, p4871, hM, h1, hQ])
    (by decide +kernel)

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
