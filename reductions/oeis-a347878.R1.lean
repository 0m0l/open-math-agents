import OMAStatements.S_oeis_a347878
/-!
# Reduction R1 for OEIS A347878 (A342923 as a subsequence of A347878)
Source: https://oeis.org/A347878 and https://oeis.org/A347870
For every positive integer `n` divisible by `4`, every prime power factor contributes an even
summand `(n / p) * v_p(n)` to the arithmetic derivative `D(n) = arithDeriv n`:
- at `p = 2`, `4 ∣ n` implies `2 ∣ n / 2`;
- at odd primes `p ∣ n`, coprimality of `2` and `p` together with `2 ∣ n` implies `2 ∣ n / p`.
Hence `4 ∣ n → Even (arithDeriv n)`. The following two cases of the conjecture
cover the first eight terms listed in OEIS A342923.
1. Suppose `inA342923 k` and `4 ∣ k`. Membership gives `A342925 k = k + 3 * arithDeriv k`.
   Both `k` and `arithDeriv k` are even, so `A342925 k` is even.
2. All odd `k` with `4 ∣ σ(k)`: `A342925 k = arithDeriv (σ(k))` is directly even.
What remains are the two genuinely open regimes (the first of which contains `k = 2m` for any odd
perfect number `m`, as noted in OEIS A347870):
- `H1`: no `k ≡ 2 (mod 4)` belongs to A342923;
- `H2`: no odd `k` with `4 ∤ σ(k)` belongs to A342923.
-/
namespace OMA.R_oeis_a347878_R1
open OMA.S_oeis_a347878
/-- Open regime 1: numbers congruent to `2` modulo `4` (including twice any odd perfect number)
never satisfy `D(σ(k)) = k + 3 * D(k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 4 = 2 → ¬ inA342923 k
/-- Open regime 2: odd numbers whose sum of divisors is not divisible by `4`
never satisfy `D(σ(k)) = k + 3 * D(k)`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ (4 ∣ ArithmeticFunction.sigma 1 k) → ¬ inA342923 k
lemma even_arithDeriv_of_four_dvd {n : ℕ} (hn : 4 ∣ n) : Even (arithDeriv n) := by
  rw [even_iff_two_dvd]
  unfold arithDeriv
  refine Finset.dvd_sum fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  apply dvd_mul_of_dvd_left
  by_cases hp2 : p = 2
  · subst hp2
    omega
  · obtain ⟨q, hq⟩ := hp_dvd
    have hq_eq : n / p = q := by
      rw [hq, Nat.mul_div_cancel_left q hp_prime.pos]
    rw [hq_eq]
    have h2n : 2 ∣ p * q := dvd_trans (by decide : 2 ∣ 4) (hq ▸ hn)
    have hcop : Nat.Coprime 2 p :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr fun h2p =>
        hp2 ((hp_prime.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)).symm
    exact hcop.dvd_of_dvd_mul_left h2n
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347878.main := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with heven | hodd
  · by_cases h4 : 4 ∣ k
    · refine ⟨hk.1, ?_⟩
      rw [hk.2]
      obtain ⟨a, ha⟩ := heven
      obtain ⟨b, hb⟩ := even_arithDeriv_of_four_dvd h4
      exact ⟨a + 3 * b, by omega⟩
    · obtain ⟨a, ha⟩ := heven
      have hmod : k % 4 = 2 := by omega
      exact (h1 k hmod hk).elim
  · by_cases hsig : 4 ∣ ArithmeticFunction.sigma 1 k
    · exact ⟨hk.1, even_arithDeriv_of_four_dvd hsig⟩
    · exact (h2 k hodd hsig hk).elim
end OMA.R_oeis_a347878_R1
