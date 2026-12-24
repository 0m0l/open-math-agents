import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H2.R1.H2.R1:
cubic Cayley threshold and `q^a * p^b` (`5 ≤ q`, `p > q^a`) elimination for odd `minFac ≠ 3`

Splits `OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1.H2` (odd non-prime-power
orders `n < 2 ^ m` with least prime factor ≠ `3`, including `n = 1`) into:
- `H1`: small orders satisfying `14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3`, eliminated
  unconditionally by the `(Nat.log 2 n)`-generator Cayley permutation bound against Higman
  (including `n = 1`);
- `H2`: all two-prime-power orders `n = q ^ a * p ^ b` (`q, p` primes, `5 ≤ q`, `1 ≤ a`,
  `1 ≤ b`, `q ^ a < p`), eliminated by Sylow normality (`P ◁ G`), central-series `p`-group
  bounds, and semidirect automorphism counting against Higman (covering every odd semiprime
  `q * p`, every `q * p ^ b` with `5 ≤ q < p`, and all `q ^ a * p ^ b` with `p > q ^ a`);
- `H3`: remaining odd non-prime-power orders with `minFac ≠ 3`.
-/

-- Credit: @josephabickel, @Narden91

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H2_R1

/-- Small orders below the cubic Cayley threshold against `g (2 ^ (m - 2))`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m),
    14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- All two-prime-power orders `q ^ a * p ^ b < 2 ^ m` with primes `5 ≤ q` and `q ^ a < p`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q p a b : ℕ, q.Prime → p.Prime → 5 ≤ q → 1 ≤ a → 1 ≤ b → q ^ a < p →
    q ^ a * p ^ b < 2 ^ m →
      g (q ^ a * p ^ b) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Remaining odd non-prime-power orders with `minFac ≠ 3` above the cubic threshold. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 1 → n.minFac ≠ 3 →
    (m - 2) ^ 3 < 14 * n * (Nat.log 2 n + 1) ^ 2 →
    (∀ q p a b : ℕ, q.Prime → p.Prime → 5 ≤ q → 1 ≤ a → 1 ≤ b → q ^ a < p → n ≠ q ^ a * p ^ b) →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
  intro n hn hnp hpp hodd hmin
  by_cases hsmall : 14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3
  · exact hm1 n hn hsmall
  by_cases htwo : ∃ q p a b : ℕ, q.Prime ∧ p.Prime ∧ 5 ≤ q ∧ 1 ≤ a ∧ 1 ≤ b ∧ q ^ a < p ∧ n = q ^ a * p ^ b
  · rcases htwo with ⟨q, p, a, b, hq, hp, hq5, ha, hb, hlt, rfl⟩
    exact hm2 q p a b hq hp hq5 ha hb hlt (Finset.mem_Ico.mp hn).2
  exact hm3 n hn hnp hpp hodd hmin (by omega)
    (fun q p a b hq hp hq5 ha hb hlt hneq => htwo ⟨q, p, a, b, hq, hp, hq5, ha, hb, hlt, hneq⟩)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H2_R1
