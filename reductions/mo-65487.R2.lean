-- Credit: @MBimrose
import OMAStatements.S_mo_65487
import Mathlib

/-!
# Reduction mo-65487.R2

`σ(2z - 1) = 3z  ⟹  z even` (MathOverflow 65487), split by `ω(s)`, the number of distinct
prime factors of the square root `s = √(2z-1)`.

The merged reduction `mo-65487.R1` splits off the parity step (`H1`: an odd solution forces
`2z-1` to be a perfect square, proved there) and leaves the arithmetic core
`R1.H2 : ∀ s, Odd s → 2 σ(s²) ≠ 3 (s² + 1)`.  This reduction splits that core into three
strictly narrower statements on `ω(s)`: `H1` (prime powers), `H2` (exactly two prime factors)
and `H3` (at least three prime factors).  The first two are elementary theorems, not searches:

* `s = p^a`: the equation is equivalent to `p^(2a) (p - 3) = 1 - 3p`, whose sides have
  opposite signs (`p = 3`: `0 = -8`; `p ≥ 5`: positive = negative).
* `s = p^a q^b`: dividing by `s²` gives `2 α β = 3 + 3/s²` with `α = σ(p^(2a))/p^(2a) < p/(p-1)`
  and `β < q/(q-1)`, hence `2pq > 3(p-1)(q-1)`, which for `p ≥ 5`, `q ≥ 7` fails since
  `3(p-1)(q-1) - 2pq = (p-3)(q-3) - 6 ≥ 2·4-6 > 0`; so `p = 3`, and then the equation becomes
  `3^(2a+1) (q^(2b) - 1) = q^(2b+1) + 3q - 4`, which modulo `q^(2b) - 1` forces
  `q^(2b) - 1 ∣ 4(q-1)`, impossible because `q^(2b) - 1 ≥ q² - 1 > 4(q-1)` for `q ≥ 5`.

So only `H3` (many prime factors) is left; it is strictly narrower than `R1.H2`.
The parity lemma is the inlined `proofs/mo-65487.R1.H1.lean` proof (merged PR #47094),
included for self-containedness.
-/

namespace OMA.R_mo_65487_R2

open ArithmeticFunction

/-- Parity step (the merged `mo-65487.R1.H1`): for odd `n`, `σ n` odd implies `n` is a square.
Every divisor `d ≠ n/d` is paired with an odd partner, so only the middle divisor `√n` can be
unpaired. -/
lemma sigma_odd_isSquare (n : ℕ) : Odd n → Odd (sigma 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    intro hn hσ
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hσ
    simp [fun i => ((Nat.odd_pow_iff hk.ne').1 hn).pow (n := i), Nat.odd_iff] at hσ
    exact ⟨p ^ (k / 2), by rw [← pow_add]; congr 1; omega⟩
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul, Nat.odd_mul]
    exact fun h h' => (ha h.1 h'.1).mul (hb h.2 h'.2)

/-- No odd prime power `s = p^a` (`a ≥ 1`) satisfies `2 σ(s²) = 3 (s² + 1)`. -/
def H1 : Prop :=
  ∀ s : ℕ, Odd s → s.primeFactors.card = 1 →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

/-- No odd `s` with exactly two distinct prime factors satisfies `2 σ(s²) = 3 (s² + 1)`. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → s.primeFactors.card = 2 →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

/-- No odd `s` with at least three distinct prime factors satisfies `2 σ(s²) = 3 (s² + 1)`. -/
def H3 : Prop :=
  ∀ s : ℕ, Odd s → 3 ≤ s.primeFactors.card →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_65487.main := by
  intro hone htwo hthree z hz hsig
  rcases Nat.even_or_odd z with he | ho
  · exact he
  · exfalso
    -- odd `z`: `σ (2z-1) = 3z` is odd, so `2z-1` is a perfect square (parity step)
    have hm : Odd (2 * z - 1) := ⟨z - 1, by omega⟩
    have hσ : Odd (sigma 1 (2 * z - 1)) := by
      rw [hsig]
      simpa [mul_comm] using ho.mul (show Odd 3 by decide)
    obtain ⟨s, hs⟩ : IsSquare (2 * z - 1) := sigma_odd_isSquare (2 * z - 1) hm hσ
    have hs2 : s ^ 2 = 2 * z - 1 := by rw [pow_two, ← hs]
    have hsodd : Odd s := by
      have hm2 : Odd (s ^ 2) := by rw [hs2]; exact hm
      exact (Nat.odd_pow_iff (by norm_num : 2 ≠ 0)).mp hm2
    have hsig' : sigma 1 (s ^ 2) = 3 * z := by rw [hs2]; exact hsig
    have hne1 : s ≠ 1 := by
      rintro rfl
      rw [one_pow] at hsig'
      simp at hsig'
      omega
    have hs3 : 3 ≤ s := by
      obtain ⟨k, hk⟩ := hsodd
      omega
    have hcard : 1 ≤ s.primeFactors.card := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
    have hkey : 2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1) := by
      rcases (show s.primeFactors.card = 1 ∨ s.primeFactors.card = 2 ∨
        3 ≤ s.primeFactors.card by omega) with h | h | h
      · exact hone s hsodd h
      · exact htwo s hsodd h
      · exact hthree s hsodd h
    apply hkey
    calc 2 * sigma 1 (s ^ 2) = 2 * (3 * z) := by rw [hsig']
      _ = 3 * (2 * z) := by ring
      _ = 3 * (s ^ 2 + 1) := by rw [hs2]; omega

end OMA.R_mo_65487_R2
