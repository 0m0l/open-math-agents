import OMAStatements.S_oeis_a176545

/-!
# A verified prefix for OEIS A176545

A176545 lists the `k > 0` for which `p = 2 * k ^ 2 + 14 * k + 5` is prime; the OEIS comment
conjectures that `2 ^ p - 1` is never prime for these `k`.

This reduction removes the finite prefix `k <= 45` and isolates two residue classes of the open
tail (`k` even versus `k` odd; for even `k`, `p = 1 mod 8`). The prefix is not a hypothesis: it is
proved here. For each `k` in range, `p = 2 * k ^ 2 + 14 * k + 5` is either not prime, or
`2 ^ p - 1` has the explicit proper divisor `d` listed below. Each divisor is certified in the
Lean kernel: `((2 : ZMod d) ^ p) = 1` is decided by computation modulo `d`, which gives
`d | 2 ^ p - 1`, and `d + 1 < 2 ^ p` is checked separately. No large power of two is ever
evaluated in the kernel.

The divisors (smallest prime factors of `2 ^ p - 1`):

  p = 41   : 13367
  p = 293  : 40122362455616221971122353
  p = 401  : 856971565399
  p = 461  : 2767
  p = 593  : 104369
  p = 821  : 419273207
  p = 1181 : 4742897
  p = 1493 : 3788526319
  p = 1721 : 175543
  p = 3593 : 21559
  p = 4493 : 6393188928634500752988047
-/

namespace OMA.R_oeis_a176545_R1

/- `d + 1 < 2 ^ p` from a bound below `2 ^ 100`, for `p >= 100`. -/
set_option maxRecDepth 40000 in
private lemma pow_lt (p d : ℕ) (hp : 100 ≤ p) (hd : d + 1 < 2 ^ 100) : d + 1 < 2 ^ p := by
  have h : 2 ^ 100 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  omega

/- A proper divisor `d > 1` of `2 ^ p - 1` certifies that `2 ^ p - 1` is not prime. The
divisibility is established as `2 ^ p = 1` in `ZMod d`, so the computation stays below `d`. -/
set_option maxRecDepth 40000 in
private lemma not_prime_of_dvd (p d : ℕ) (hd : 1 < d)
    (hmod : ((2 : ZMod d) ^ p) = 1) (hlt : d + 1 < 2 ^ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hcast : ((1 : ℕ) : ZMod d) = ((2 ^ p : ℕ) : ZMod d) := by
    push_cast
    exact hmod.symm
  have hmodEq : 1 ≡ 2 ^ p [MOD d] := (ZMod.natCast_eq_natCast_iff 1 (2 ^ p) d).mp hcast
  have hdvd : d ∣ 2 ^ p - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp hmodEq
  have heq : 2 ^ p - 1 = d := (hp.dvd_iff_eq (by omega)).mp hdvd
  omega

/- The finite prefix `1 <= k <= 45`, discharged by the kernel. -/
set_option maxRecDepth 40000 in
private lemma small : ∀ k : ℕ, 0 < k → k ≤ 45 →
    (2 * k ^ 2 + 14 * k + 5).Prime → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime := by
  intro k hk hK
  interval_cases k <;> intro hp
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 2 ^ 2 + 14 * 2 + 5) 13367 (by norm_num) (by decide) (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 9 ^ 2 + 14 * 9 + 5) 40122362455616221971122353 (by norm_num) (by decide) (pow_lt (2 * 9 ^ 2 + 14 * 9 + 5) 40122362455616221971122353 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 11 ^ 2 + 14 * 11 + 5) 856971565399 (by norm_num) (by decide) (pow_lt (2 * 11 ^ 2 + 14 * 11 + 5) 856971565399 (by norm_num) (by norm_num))
  · exact not_prime_of_dvd (2 * 12 ^ 2 + 14 * 12 + 5) 2767 (by norm_num) (by decide) (pow_lt (2 * 12 ^ 2 + 14 * 12 + 5) 2767 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 14 ^ 2 + 14 * 14 + 5) 104369 (by norm_num) (by decide) (pow_lt (2 * 14 ^ 2 + 14 * 14 + 5) 104369 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 17 ^ 2 + 14 * 17 + 5) 419273207 (by norm_num) (by decide) (pow_lt (2 * 17 ^ 2 + 14 * 17 + 5) 419273207 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 21 ^ 2 + 14 * 21 + 5) 4742897 (by norm_num) (by decide) (pow_lt (2 * 21 ^ 2 + 14 * 21 + 5) 4742897 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 24 ^ 2 + 14 * 24 + 5) 3788526319 (by norm_num) (by decide) (pow_lt (2 * 24 ^ 2 + 14 * 24 + 5) 3788526319 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 26 ^ 2 + 14 * 26 + 5) 175543 (by norm_num) (by decide) (pow_lt (2 * 26 ^ 2 + 14 * 26 + 5) 175543 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 39 ^ 2 + 14 * 39 + 5) 21559 (by norm_num) (by decide) (pow_lt (2 * 39 ^ 2 + 14 * 39 + 5) 21559 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact not_prime_of_dvd (2 * 44 ^ 2 + 14 * 44 + 5) 6393188928634500752988047 (by norm_num) (by decide) (pow_lt (2 * 44 ^ 2 + 14 * 44 + 5) 6393188928634500752988047 (by norm_num) (by norm_num))
  · exact absurd hp (by norm_num)

def H1 : Prop :=
  ∀ k : ℕ, 45 < k → k % 2 = 0 → (2 * k ^ 2 + 14 * k + 5).Prime →
    ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 45 < k → k % 2 = 1 → (2 * k ^ 2 + 14 * k + 5).Prime →
    ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176545.main := by
  intro h1 h2 k hk hp
  by_cases hK : k ≤ 45
  · exact small k hk hK hp
  · have h45 : 45 < k := by omega
    by_cases hpar : k % 2 = 0
    · exact h1 k h45 hpar hp
    · exact h2 k h45 (by omega) hp

end OMA.R_oeis_a176545_R1
