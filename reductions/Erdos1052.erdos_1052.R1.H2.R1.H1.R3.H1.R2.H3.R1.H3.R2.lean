import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3
-- Credit: @tsik2011-dev

/-!
# Odd-Support Abundancy Sandwich, Quadratic Core Ceiling, and Off-Diagonal Ledger (`R2`)

For `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H3`, we prove unconditionally inside this
reduction:
1. `simple_complement_factorization_one`: every odd prime factor of `n` outside `S` satisfies
   `n.factorization p = 1`.
2. `abundancy_split_simple_repeated`: the odd unitary abundancy product factors into simple odd
   primes `(1 + p⁻¹)` times repeated odd primes `(1 + (z ^ v_z(n))⁻¹)`.
3. `repeated_square_ceiling`: the repeated-prime abundancy product is bounded above by
   `∏ z ∈ S, (1 + (z ^ 2)⁻¹)`.
4. `off_diag_unitary_dvd`: every prime power `q ^ v_q(n)` (`q ∈ n.primeFactors`) divides the
   off-diagonal unitary factor product `∏ p ∈ n.primeFactors.erase q, (1 + p ^ v_p(n))`.

We split the remaining proof into:
- `H1`: Support inclusion `S ⊆ n.primeFactors.erase 2`, `2 ≤ n.factorization z`, and strict rational
  odd-abundancy sandwich `(4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + (p ^ v_p(n))⁻¹) < 2`.
- `H2`: Off-diagonal local `q`-adic valuation ledger
  `n.factorization q ≤ ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q`.
- `H3`: Uniform bound `padicValNat 2 n ≤ A₁` equipped with all of these invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2

open scoped BigOperators

/-- Repeated odd prime support `S ⊆ n.primeFactors.erase 2`, exponent lower bound `2 ≤ v_z(n)`,
and exact rational odd-abundancy sandwich `[4/3, 2)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S ⊆ n.primeFactors.erase 2 ∧
    (∀ z ∈ S, 2 ≤ n.factorization z) ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ∧
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2

/-- Off-diagonal local `q`-adic valuation ledger from unitary balance divisibility. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ q ∈ n.primeFactors,
    q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) →
    n.factorization q ≤ ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q

/-- Uniform bound `padicValNat 2 n ≤ A₁` equipped with the simple-repeated abundancy split,
quadratic reciprocal ceiling, and off-diagonal `q`-adic valuation ledger. -/
def H3 : Prop :=
  ∀ K M : ℕ, ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    S.card ≤ K →
    (∃ w ∈ S, w ≤ M) →
    S ⊆ n.primeFactors.erase 2 →
    (∀ z ∈ S, 2 ≤ n.factorization z) →
    (4 / 3 : ℚ) ≤
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
        (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) →
    (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
      (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) < 2 →
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹) →
    (∀ q ∈ S, n.factorization q ≤
      ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q) →
    padicValNat 2 n ≤ A₁

theorem simple_complement_factorization_one {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ (n.primeFactors.erase 2) \ S) :
    n.factorization p = 1 := by
  obtain ⟨hpE, hpnotS⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpE
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
  have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd
  have hnot2 : ¬ 2 ≤ n.factorization p := by
    intro h2
    have hsq : p ^ 2 ∣ n := (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)
    exact hpnotS ((hS p).mpr ⟨hpp, hp2, hsq⟩)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot2)) h1

theorem abundancy_split_simple_repeated {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsub : S ⊆ n.primeFactors.erase 2) :
    (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
      (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) =
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hsimp : (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) =
      ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [simple_complement_factorization_one hn0 hS hp, pow_one]
  rw [hsimp]
  exact Finset.prod_sdiff hsub

theorem repeated_square_ceiling {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge2 : ∀ z ∈ S, 2 ≤ n.factorization z) :
    ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ z ∈ S, (1 + ((z : ℚ) ^ 2)⁻¹) := by
  refine Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)
  have hzpr : z.Prime := ((hS z).mp hz).1
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hzpr.one_lt.le
  have hz2_pos : (0 : ℚ) < (z : ℚ) ^ 2 := by
    have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hzpr.pos
    positivity
  have hpow_le : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z :=
    pow_le_pow_right₀ hz1 (hge2 z hz)
  have hinv : ((z : ℚ) ^ n.factorization z)⁻¹ ≤ ((z : ℚ) ^ 2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hz2_pos hpow_le
  linarith

theorem off_diag_unitary_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {q : ℕ} (hq : q ∈ n.primeFactors) :
    q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have hq_pow : q ^ n.factorization q ∣ 2 * n :=
    (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
  rw [← hsum, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hq] at hq_pow
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
    exact hr.not_dvd_one ((Nat.dvd_add_left hr1).mp hr2)
  exact hcop.dvd_of_dvd_mul_left hq_pow

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 K M
  obtain ⟨A₁, hA₁⟩ := h3 K M
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 hsum2 hw2 hdiv hcard hmin => ?_⟩
  obtain ⟨hS_sub, hge2, h43, hlt2⟩ := h1 n hn ha1 S hS
  have hsplit := abundancy_split_simple_repeated hn.2.ne' hS hS_sub
  have h43_split : (4 / 3 : ℚ) ≤
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
        (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) := by
    rw [hsplit]
    exact h43
  have hlt2_split : (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + (p : ℚ)⁻¹)) *
      (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) < 2 := by
    rw [hsplit]
    exact hlt2
  have hsq_ceil := repeated_square_ceiling hS hge2
  have hledg : ∀ q ∈ S, n.factorization q ≤
      ∑ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p).factorization q := by
    intro q hq
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp (hS_sub hq)).2
    exact h2 n hn.2.ne' q hq_pf (off_diag_unitary_dvd hn hq_pf)
  exact hA₁ n hn hnsq S hS hnot hseed ha1 hsum2 hw2 hdiv hcard hmin hS_sub hge2
    h43_split hlt2_split hsq_ceil hledg

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2
