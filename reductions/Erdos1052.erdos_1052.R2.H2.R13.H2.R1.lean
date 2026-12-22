import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R13.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R13.H2

/-!
# Exact 3-Adic Ledger and Unconditional Mod-3 / Mod-8 Odd-Exponent Classification (`R2.H2.R13.H2.R1`)

Starting from `OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H2` (`3 ∣ c ∨ 3 ∈ S`), we classify all
solutions by `3 ∣ c`, the parity of `a`, and the set `Q2 := {q ∈ c.primeFactors | q % 3 = 2}`:

1. **`H1` (Ternary cores `3 ∣ c`)**: remaining case when `3` divides the odd powerful core `c`.
2. **`H2` (`¬ 3 ∣ c`, `Even a`, exact `3`-adic ledger)**: since `¬ 3 ∣ 2 ^ a + 1` for even `a`,
   the `3`-adic valuation balance forces `uc.factorization 3 + ∑ p ∈ S.erase 3, v_3(1 + p) = 1`.
   Hence **all odd powerful cores `c` with `9 ∣ uc` are unconditionally impossible for even `a`**.
3. **Unconditional Odd-Exponent Elimination (`Odd a`, `¬ 3 ∣ c`)**:
   - The `3`-adic ledger forces `v_3(2 ^ a + 1) = 1`, `¬ 3 ∣ uc` (killing every `c` having a
     prime `q ≡ 2 (mod 3)` with odd exponent `v_q(c)`), and `p ≡ 1 (mod 3)` for every `p ∈ S.erase 3`.
   - When **`Q2 = ∅`** (all `q ∈ c.primeFactors` satisfy `q ≡ 1 (mod 3)`), every odd solution
     forces `a ≡ 1 (mod 6)`, forces `Odd v_2(1 + q ^ v_q(c))` for every `q ∣ c`, and forces
     `(2 ^ a + 1) / 3 ≡ 3 (mod 8)` to have a prime factor `q ∣ c` with `q ≡ 19 (mod 24)` and
     **even** `v_q(c)` (`H3`). In particular, **every odd powerful core whose prime factors all lie
     in `{1, 7, 13} (mod 24)`, or `19 (mod 24)` with odd exponent, has NO odd-`a` solutions at all**.
   - When **`Q2.Nonempty`**, every odd solution forces `a % 6 = 1 ∨ a % 6 = 5` (and forces
     `a % 6 = 1` whenever all `q ∈ Q2` satisfy `q % 8 = 5 ∨ q % 8 = 7`, such as `c = 5^4`),
     even `v_q(c)` for all `q ∈ Q2`, `Odd (v_2 + ∑_{r ∈ Q2} v_r)` on all `1 + q ^ v_q(c)` and `1 + p`,
     and a prime `r ≡ 3 (mod 8)` dividing `(2 ^ a + 1) / 3` with either `r ∣ c` or
     `r ∈ S.erase 3`, `r ≡ 19 (mod 24)`, and `Odd (∑_{q ∈ Q2} v_q(1 + r))` (`H4`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H2_R1

/-- Ternary-core completions (`3 ∣ c`): finiteness of exponents `5 ≤ a` for odd powerful cores
divisible by `3`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → 3 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Non-ternary even-exponent completions (`¬ 3 ∣ c`, `Even a`, `v_3(uc) ≤ 1`): every solution
has `3 ∈ S` and consumes the unique factor of `3` in `uc * ∏_{p ∈ S \ {3}} (1 + p)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 ≤ 1 →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             5 ≤ a ∧ Even a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               3 ∈ S ∧
               uc.factorization 3 + ∑ p ∈ S.erase 3, (1 + p).factorization 3 = 1 ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Residual odd-`a` completions when every prime divisor of `c` satisfies `q ≡ 1 (mod 3)`:
forces `a ≡ 1 (mod 6)`, odd `v_2(1 + q ^ v_q(c))` on all `q ∣ c`, and some `q ∣ (2^a + 1)/3`
dividing `c` with `q ≡ 19 (mod 24)` and even `v_q(c)`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q ∧ q % 3 = 1 ∧
      Odd ((1 + q ^ c.factorization q).factorization 2)) →
    (∃ q ∈ c.primeFactors, q % 24 = 19 ∧ Even (c.factorization q)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ a % 6 = 1 ∧
             (∃ q ∈ c.primeFactors, q % 24 = 19 ∧ Even (c.factorization q) ∧
               q ∣ (2 ^ a + 1) / 3) ∧
             ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               3 ∈ S ∧
               (∀ p ∈ S.erase 3, p % 3 = 1 ∧ Odd ((1 + p).factorization 2)) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Residual odd-`a` completions when `c` has at least one prime `q ≡ 2 (mod 3)` (`Q2`): forces
even `v_q(c)` for `q ∈ Q2`, mod-3 parity invariants, `a % 6 ∈ {1, 5}` (`a % 6 = 1` when all
`q ∈ Q2` are `5` or `7 mod 8`), and a `3 (mod 8)` prime divisor `r ∣ (2^a + 1)/3` in `c` or `S`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) →
    (∃ q ∈ c.primeFactors, q % 3 = 2) →
    (∀ q ∈ c.primeFactors,
      Odd ((1 + q ^ c.factorization q).factorization 2 +
        ∑ r ∈ c.primeFactors.filter (fun r => r % 3 = 2),
          (1 + q ^ c.factorization q).factorization r)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
             5 ≤ a ∧ (a % 6 = 1 ∨ a % 6 = 5) ∧
             ((∀ q ∈ Q2, q % 8 = 5 ∨ q % 8 = 7) → a % 6 = 1) ∧
             ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               3 ∈ S ∧
               (∀ p ∈ S.erase 3, p % 3 = 1 ∧
                 Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r)) ∧
               (∃ r : ℕ, r.Prime ∧ r ∣ (2 ^ a + 1) / 3 ∧ r % 8 = 3 ∧
                 (r ∈ c.primeFactors ∨
                   (r ∈ S.erase 3 ∧ r % 24 = 19 ∧
                     Odd (∑ q ∈ Q2, (1 + r).factorization q)))) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

open Finset

lemma three_adic_ledger {a c : ℕ} {S : Finset ℕ} (ha : 5 ≤ a) (hc_odd : Odd c)
    (h3c : ¬ 3 ∣ c) (h3S : 3 ∈ S) (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (2 ^ a + 1).factorization 3 +
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 +
      ∑ p ∈ S.erase 3, (1 + p).factorization 3 = 1 := by
  let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hu_eq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * uc :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (by omega) hc_odd
  have heq' : ((1 + 2 ^ a) * uc) * ((1 + 3) * ∏ p ∈ S.erase 3, (1 + p)) =
      (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by
    have h1 := heq
    rw [hu_eq, ← Finset.mul_prod_erase S (fun p => 1 + p) h3S,
      ← Finset.mul_prod_erase S (fun p => p) h3S] at h1
    calc
      ((1 + 2 ^ a) * uc) * ((1 + 3) * ∏ p ∈ S.erase 3, (1 + p))
          = (1 + 2 ^ a) * uc * ((1 + 3) * ∏ p ∈ S.erase 3, (1 + p)) := rfl
      _ = 2 * (2 ^ a * c) * (3 * ∏ p ∈ S.erase 3, p) := h1
      _ = (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by ring
  have hc_pos : 0 < c := Odd.pos hc_odd
  have huc_nz : uc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hprod1_nz : (∏ p ∈ S.erase 3, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hprodS_nz : (∏ p ∈ S.erase 3, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p (Finset.mem_of_mem_erase hp)).1.ne_zero
  have hS_fac : (∏ p ∈ S.erase 3, (1 + p)).factorization 3 =
      ∑ p ∈ S.erase 3, (1 + p).factorization 3 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hlhs_fac : (((1 + 2 ^ a) * uc) * ((1 + 3) * ∏ p ∈ S.erase 3, (1 + p))).factorization 3 =
      (2 ^ a + 1).factorization 3 + uc.factorization 3 +
        ∑ p ∈ S.erase 3, (1 + p).factorization 3 := by
    have h4 : (1 + 3 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) huc_nz)
        (mul_ne_zero (by positivity) hprod1_nz),
      Finsupp.add_apply, Nat.factorization_mul (by positivity) huc_nz, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hprod1_nz, Finsupp.add_apply,
      h4, zero_add, hS_fac, add_comm 1 (2 ^ a)]
  have h3_not_2a1 : ¬ 3 ∣ 2 ^ (a + 1) := by
    intro hd
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by decide)
  have h3_not_prod : ¬ 3 ∣ ∏ p ∈ S.erase 3, p := by
    intro hd
    obtain ⟨p, hp, h3p⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod
      Nat.prime_three hd
    have hpP := (hSp p (Finset.mem_of_mem_erase hp)).1
    have hp_ne3 := (Finset.mem_erase.mp hp).1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp h3p
    exact hp_ne3 this.symm
  have hrhs_fac : ((2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p)).factorization 3 = 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hc_pos.ne')
        (mul_ne_zero (by decide) hprodS_nz),
      Finsupp.add_apply, Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.add_apply,
      Nat.factorization_mul (by decide) hprodS_nz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3_not_2a1,
      Nat.factorization_eq_zero_of_not_dvd h3c,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd h3_not_prod]
    omega
  rw [← hlhs_fac, heq', hrhs_fac]

lemma pow_mod_eq_one {x m : ℕ} (hm : 1 < m) (hx : x % m = 1) (k : ℕ) : x ^ k % m = 1 := by
  rw [Nat.pow_mod, hx, one_pow, Nat.mod_eq_of_lt hm]

lemma two_pow_even_mod_three {a : ℕ} (ha : Even a) : 2 ^ a % 3 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [← two_mul, pow_mul]
  exact pow_mod_eq_one (by decide) (by decide) k

lemma two_pow_even_add_one_mod_three {a : ℕ} (ha : Even a) : (2 ^ a + 1) % 3 = 2 := by
  have := two_pow_even_mod_three ha
  omega

lemma mod_nine_pow_two (a : ℕ) :
    (a % 6 = 1 → (2 ^ a + 1) % 9 = 3) ∧
    (a % 6 = 3 → (2 ^ a + 1) % 9 = 0) ∧
    (a % 6 = 5 → (2 ^ a + 1) % 9 = 6) := by
  have h6 : ∀ n : ℕ, 2 ^ (6 * n) % 9 = 1 := fun n => by
    rw [pow_mul]
    exact pow_mod_eq_one (by decide) (by decide) n
  have hdiv : 2 ^ a % 9 = 2 ^ (a % 6) % 9 := by
    have ha : a = 6 * (a / 6) + a % 6 := (Nat.div_add_mod a 6).symm
    conv_lhs => rw [ha, pow_add, Nat.mul_mod, h6 (a / 6), one_mul, Nat.mod_mod]
  refine ⟨fun h1 => ?_, fun h3 => ?_, fun h5 => ?_⟩
  · have h2 : 2 ^ a % 9 = 2 := by rw [hdiv, h1]; decide
    omega
  · have h2 : 2 ^ a % 9 = 8 := by rw [hdiv, h3]; decide
    omega
  · have h2 : 2 ^ a % 9 = 5 := by rw [hdiv, h5]; decide
    omega

lemma odd_and_factorization_three_eq_one {a : ℕ} (ha_odd : Odd a)
    (hf : (2 ^ a + 1).factorization 3 = 1) : a % 6 = 1 ∨ a % 6 = 5 := by
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
  by_contra h
  have h3 : a % 6 = 3 := by omega
  have h9 : 9 ∣ 2 ^ a + 1 := Nat.dvd_of_mod_eq_zero ((mod_nine_pow_two a).2.1 h3)
  have hle : 2 ≤ (2 ^ a + 1).factorization 3 := by
    have hd : 3 ^ 2 ∣ 2 ^ a + 1 := by simpa using h9
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp hd
  omega

lemma div_three_mod_three_eq_one_imp {a : ℕ} (ha15 : a % 6 = 1 ∨ a % 6 = 5)
    (hm : ((2 ^ a + 1) / 3) % 3 = 1) : a % 6 = 1 := by
  rcases ha15 with h1 | h5
  · exact h1
  · have hmod9 : (2 ^ a + 1) % 9 = 6 := (mod_nine_pow_two a).2.2 h5
    have h3 : 3 ∣ 2 ^ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmul : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' h3
    omega

lemma div_three_mod_eight_eq_three {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : Odd a) :
    ((2 ^ a + 1) / 3) % 8 = 3 := by
  have h3_dvd : 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := ha_odd
    have hm2 : 2 ^ (2 * k + 1) % 3 = 2 :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd (by decide) k
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm2])
  have h8_dvd : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha3
    simpa using this
  have h8_mod : 2 ^ a % 8 = 0 := Nat.mod_eq_zero_of_dvd h8_dvd
  have hmod8 : (2 ^ a + 1) % 8 = 1 := by omega
  have hmul : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' h3_dvd
  omega

lemma uc_no_three_props {c : ℕ} (_hc_odd : Odd c) (h3c : ¬ 3 ∣ c)
    (huc3 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 = 0) :
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) ∧
    (∀ q ∈ c.primeFactors, (1 + q ^ c.factorization q) % 3 = 2) := by
  have h_not_dvd : ¬ 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    intro hd
    have h1 : 1 ≤ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three
        (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity) hd
    omega
  have h_even : ∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q) := by
    intro q hq hq2
    by_contra h_odd
    have ho : Odd (c.factorization q) := Nat.not_even_iff_odd.mp h_odd
    obtain ⟨k, hk⟩ := ho
    have hpow : q ^ c.factorization q % 3 = 2 := by
      rw [hk]
      exact OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd hq2 k
    have h3q : 3 ∣ 1 + q ^ c.factorization q := Nat.dvd_of_mod_eq_zero (by omega)
    exact h_not_dvd (h3q.trans (Finset.dvd_prod_of_mem _ hq))
  have h_mod : ∀ q ∈ c.primeFactors, (1 + q ^ c.factorization q) % 3 = 2 := by
    intro q hq
    have hqc := (Nat.mem_primeFactors.mp hq).2.1
    have hq_ne3 : q % 3 ≠ 0 := fun h0 => h3c ((Nat.dvd_of_mod_eq_zero h0).trans hqc)
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq1 | hq2
    · have hp1 : q ^ c.factorization q % 3 = 1 := pow_mod_eq_one (by decide) hq1 _
      omega
    · obtain ⟨k, hk⟩ := h_even q hq hq2
      have hk2 : c.factorization q = 2 * k := by omega
      have hsq : q ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hq2]
      have hp1 : q ^ c.factorization q % 3 = 1 := by
        rw [hk2, pow_mul]
        exact pow_mod_eq_one (by decide) hsq k
      omega
  exact ⟨h_even, h_mod⟩

lemma prod_mod_three_eq_two_pow {F Q2 : Finset ℕ} {e : ℕ → ℕ}
    (hF : ∀ r ∈ F, (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2)) :
    (∏ r ∈ F, r ^ e r) % 3 = (2 ^ (∑ r ∈ F ∩ insert 2 Q2, e r)) % 3 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ r ∈ s, (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2) :=
      fun r hr => hF r (Finset.mem_insert_of_mem hr)
    have ihs := ih hs
    rw [Finset.prod_insert hx, Nat.mul_mod, ihs]
    rcases hF x (Finset.mem_insert_self x s) with ⟨hx1, hxn⟩ | ⟨hx2, hxin⟩
    · have hxp : x ^ e x % 3 = 1 := pow_mod_eq_one (by decide) hx1 (e x)
      have hcap : insert x s ∩ insert 2 Q2 = s ∩ insert 2 Q2 := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · exact (hxn (Finset.mem_insert.mpr hrq)).elim
          · exact ⟨hr, hrq⟩
        · rintro ⟨hr, hrq⟩
          exact ⟨Or.inr hr, hrq⟩
      rw [hcap, hxp, one_mul, Nat.mod_mod]
    · have hxp : x ^ e x % 3 = 2 ^ e x % 3 := by rw [Nat.pow_mod, hx2]
      have hx_not_mem : x ∉ s ∩ insert 2 Q2 := fun hmem => hx (Finset.mem_inter.mp hmem).1
      have hcap : insert x s ∩ insert 2 Q2 = insert x (s ∩ insert 2 Q2) := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hrq⟩
        · rintro (rfl | ⟨hr, hrq⟩)
          · exact ⟨Or.inl rfl, Finset.mem_insert.mp hxin⟩
          · exact ⟨Or.inr hr, hrq⟩
      rw [hcap, Finset.sum_insert hx_not_mem, pow_add, hxp, ← Nat.mul_mod]

lemma dvd_rhs_mod_three_eq_two_pow {a c x : ℕ} {S : Finset ℕ}
    (hx_nz : x ≠ 0) (hc_odd : Odd c) (h3c : ¬ 3 ∣ c)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hS3 : ∀ p ∈ S.erase 3, p % 3 = 1)
    (hd : x ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hx3 : ¬ 3 ∣ x) :
    let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
    x % 3 = (2 ^ (x.factorization 2 + ∑ r ∈ Q2, x.factorization r)) % 3 := by
  intro Q2
  have h2_not_Q2 : 2 ∉ Q2 := by
    intro h2
    have h2c := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h2).1).2.1
    obtain ⟨k, hk⟩ := hc_odd
    omega
  have h_all : ∀ r ∈ x.primeFactors,
      (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2) := by
    intro r hr
    have hrP := (Nat.mem_primeFactors.mp hr).1
    have hrx := (Nat.mem_primeFactors.mp hr).2.1
    have hr_ne3 : r ≠ 3 := fun h => hx3 (h ▸ hrx)
    have hr_rhs : r ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      have hr1 := hrx.trans hd
      simpa [mul_assoc, mul_left_comm, mul_comm, pow_succ] using hr1
    rcases hrP.dvd_mul.mp hr_rhs with hr2a | hrcS
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
        (hrP.dvd_of_dvd_pow hr2a)
      subst hr2
      exact Or.inr ⟨by decide, Finset.mem_insert_self 2 Q2⟩
    · rcases hrP.dvd_mul.mp hrcS with hrc | hrS
      · have hr_in_c : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrc, (Odd.pos hc_odd).ne'⟩
        have hr_ne3' : r % 3 ≠ 0 := fun h0 => h3c ((Nat.dvd_of_mod_eq_zero h0).trans hrc)
        rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
        · left
          refine ⟨hr1, fun hin => ?_⟩
          rcases Finset.mem_insert.mp hin with rfl | hinQ
          · exact absurd hr1 (by decide)
          · exact absurd (Finset.mem_filter.mp hinQ).2 (by omega)
        · exact Or.inr ⟨hr2, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr_in_c, hr2⟩)⟩
      · obtain ⟨p, hpS, hrp⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hrP hrS
        have hp_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrP (hSp p hpS).1).mp hrp
        subst hp_eq
        have hr1 : r % 3 = 1 := hS3 r (Finset.mem_erase.mpr ⟨hr_ne3, hpS⟩)
        left
        refine ⟨hr1, fun hin => ?_⟩
        rcases Finset.mem_insert.mp hin with rfl | hinQ
        · exact absurd hr1 (by decide)
        · exact absurd (Finset.mem_filter.mp hinQ).2 (by omega)
  have hprod := prod_mod_three_eq_two_pow (e := fun r => x.factorization r) h_all
  have hself : ∏ r ∈ x.primeFactors, r ^ x.factorization r = x :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hx_nz
  rw [hself] at hprod
  rw [hprod]
  have hsum : ∑ r ∈ x.primeFactors ∩ insert 2 Q2, x.factorization r =
      x.factorization 2 + ∑ r ∈ Q2, x.factorization r := by
    have hsub : ∑ r ∈ x.primeFactors ∩ insert 2 Q2, x.factorization r =
        ∑ r ∈ insert 2 Q2, x.factorization r := by
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro r hrs hnot
      have hrnot : r ∉ x.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hm => hnot (Finset.mem_inter.mpr ⟨hm, hrs⟩)
      exact Finsupp.notMem_support_iff.mp hrnot
    rw [hsub, Finset.sum_insert h2_not_Q2]
  rw [hsum]

lemma two_pow_mod_three_two_implies_odd {k : ℕ} (hk : 2 ^ k % 3 = 2) : Odd k := by
  by_contra h_even
  have := two_pow_even_mod_three (Nat.not_odd_iff_even.mp h_even)
  omega

lemma prime_dvd_two_pow_odd_add_one_mod_eight {r a : ℕ} (hr : r.Prime) (ha : Odd a)
    (hrd : r ∣ 2 ^ a + 1) : r % 8 = 1 ∨ r % 8 = 3 := by
  have ha_pos : 0 < a := Odd.pos ha
  have h2a_odd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero ha_pos.ne').add_one
  have hr2 : r ≠ 2 := fun h => by
    rw [h] at hrd
    obtain ⟨m, hm⟩ := h2a_odd
    omega
  obtain ⟨k, hk⟩ := ha
  have : Fact r.Prime := ⟨hr⟩
  have hsq : IsSquare (-2 : ZMod r) := by
    refine ⟨(2 : ZMod r) ^ (k + 1), ?_⟩
    have hz : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) r).mpr hrd
    have hpow : (2 : ZMod r) ^ a = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    calc
      (-2 : ZMod r) = 2 * (-1) := by ring
      _ = 2 * (2 : ZMod r) ^ a := by rw [hpow]
      _ = (2 : ZMod r) ^ (2 * k + 2) := by rw [hk]; ring
      _ = (2 : ZMod r) ^ (k + 1) * (2 : ZMod r) ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  exact (ZMod.exists_sq_eq_neg_two_iff hr2).mp hsq

lemma exists_prime_mod_eight_eq_three_of_mod_eight_eq_three {M : ℕ}
    (hM_nz : M ≠ 0) (hM8 : M % 8 = 3)
    (hM_primes : ∀ r ∈ M.primeFactors, r % 8 = 1 ∨ r % 8 = 3) :
    ∃ r ∈ M.primeFactors, r % 8 = 3 := by
  by_contra hnone
  have h_all1 : ∀ r ∈ M.primeFactors, r % 8 = 1 := fun r hr =>
    (hM_primes r hr).resolve_right (fun h3 => hnone ⟨r, hr, h3⟩)
  have hprod1 : (∏ r ∈ M.primeFactors, r ^ M.factorization r) % 8 = 1 := by
    have hs : ∀ s : Finset ℕ, (∀ r ∈ s, r % 8 = 1) →
        (∏ r ∈ s, r ^ M.factorization r) % 8 = 1 := by
      intro s hs1
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih =>
        rw [Finset.prod_insert hx, Nat.mul_mod, ih (fun r hr => hs1 r (Finset.mem_insert_of_mem hr))]
        have hxp : x ^ M.factorization x % 8 = 1 :=
          pow_mod_eq_one (by decide) (hs1 x (Finset.mem_insert_self x t)) _
        rw [hxp]
    exact hs M.primeFactors h_all1
  rw [OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hM_nz] at hprod1
  omega

lemma factorization_two_of_mod_eight_eq_four {n : ℕ} (hn : n % 8 = 4) :
    n.factorization 2 = 2 := by
  have hnz : n ≠ 0 := by omega
  have h4 : 2 ^ 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have h8 : ¬ 2 ^ 3 ∣ n := fun h => by
    have : n % 8 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hle : 2 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hnz).mp h4
  have hlt : ¬ 3 ≤ n.factorization 2 := fun h =>
    h8 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hnz).mpr h)
  omega

lemma odd_pow_mod_eight_eq_three {q k : ℕ} (hq : q % 8 = 3) (hk : Odd k) :
    (q ^ k) % 8 = 3 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : q ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hq]
  have hm1 : q ^ (2 * m) % 8 = 1 := by
    rw [pow_mul]
    exact pow_mod_eq_one (by decide) hsq m
  rw [pow_add, pow_one, Nat.mul_mod, hm1, hq]

lemma erase_three_mod_three_of_ledger {a c : ℕ} {S : Finset ℕ}
    (ha_od : Odd a) (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hled : (2 ^ a + 1).factorization 3 +
      (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 +
      ∑ p ∈ S.erase 3, (1 + p).factorization 3 = 1) :
    ∀ p ∈ S.erase 3, p % 3 = 1 := by
  obtain ⟨k, rfl⟩ := ha_od
  have hm2 : 2 ^ (2 * k + 1) % 3 = 2 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd (by decide) k
  have h3_dvd : 3 ∣ 2 ^ (2 * k + 1) + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2a_pos : 1 ≤ (2 ^ (2 * k + 1) + 1).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3_dvd
  intro p hp
  have hpP := (hSp p (Finset.mem_of_mem_erase hp)).1
  have hp_ne3 := (Finset.mem_erase.mp hp).1
  have hfp0 : (1 + p).factorization 3 = 0 := by
    have := Finset.single_le_sum (f := fun x => (1 + x).factorization 3)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hnd : ¬ 3 ∣ 1 + p := fun hd => by
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) hd
    omega
  have hp0 : p % 3 ≠ 0 := fun h0 =>
    hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp2 : p % 3 ≠ 2 := fun h2 => hnd (Nat.dvd_of_mod_eq_zero (by omega))
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H2 := by
  intro h1 h2 h3 h4 c hc_odd hc_pow
  by_cases h3c : 3 ∣ c
  · refine (h1 c hc_odd h3c hc_pow).subset ?_
    rintro a ⟨ha5, S, hS4, hSIcc, hSp, _, hbud, heq⟩
    exact ⟨ha5, S, hS4, hSIcc, hSp, hbud, heq⟩
  · have hc_pos : 0 < c := Odd.pos hc_odd
    let P_ev : ℕ → Prop := fun a =>
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ Even a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (3 ∣ c ∨ 3 ∈ S) ∧
        ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p
    let P_od : ℕ → Prop := fun a =>
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ Odd a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ (3 ∣ c ∨ 3 ∈ S) ∧
        ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p
    have hev_fin : {a : ℕ | P_ev a}.Finite := by
      by_cases hex : ∃ a, P_ev a
      · obtain ⟨a0, ha05, _, S0, _, _, hS0p, hS03, _, heq0⟩ := hex
        have h3S0 : 3 ∈ S0 := hS03.resolve_left h3c
        have hled0 := three_adic_ledger ha05 hc_odd h3c h3S0 hS0p heq0
        have huc_le1 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 ≤ 1 := by
          omega
        refine (h2 c hc_odd h3c hc_pow huc_le1).subset ?_
        rintro a ⟨ha5, ha_ev, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩
        have h3S : 3 ∈ S := hS3.resolve_left h3c
        have hled := three_adic_ledger ha5 hc_odd h3c h3S hSp heq
        have h2a_mod : (2 ^ a + 1) % 3 = 2 := two_pow_even_add_one_mod_three ha_ev
        have h2a_fac : (2 ^ a + 1).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
        rw [h2a_fac, zero_add] at hled
        exact ⟨ha5, ha_ev, S, hS4, hSIcc, hSp, h3S, hled, hbud, heq⟩
      · exact Set.finite_empty.subset fun a ha => (hex ⟨a, ha⟩).elim
    have hod_fin : {a : ℕ | P_od a}.Finite := by
      by_cases hex : ∃ a, P_od a
      · obtain ⟨a0, ha05, ha0_od, S0, _, _, hS0p, hS03, _, heq0⟩ := hex
        have h3S0 : 3 ∈ S0 := hS03.resolve_left h3c
        have hled0 := three_adic_ledger ha05 hc_odd h3c h3S0 hS0p heq0
        have hm2_0 : 2 ^ a0 % 3 = 2 := by
          obtain ⟨k, rfl⟩ := ha0_od
          exact OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd (by decide) k
        have h3_dvd_0 : 3 ∣ 2 ^ a0 + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        have h2a_pos0 : 1 ≤ (2 ^ a0 + 1).factorization 3 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3_dvd_0
        have huc3_zero : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 3 = 0 := by
          omega
        obtain ⟨hQ2_even, h_uc_mod⟩ := uc_no_three_props hc_odd h3c huc3_zero
        have hS0_mod : ∀ p ∈ S0.erase 3, p % 3 = 1 :=
          erase_three_mod_three_of_ledger ha0_od hS0p hled0
        have hu0_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (a := a0) (c := c) (by omega) hc_odd
        let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
        have huc_odd_exp : ∀ q ∈ c.primeFactors,
            Odd ((1 + q ^ c.factorization q).factorization 2 +
              ∑ r ∈ Q2, (1 + q ^ c.factorization q).factorization r) := by
          intro q hq
          have hdvd_uc : 1 + q ^ c.factorization q ∣
              ∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t) := Finset.dvd_prod_of_mem _ hq
          have hdvd_rhs : 1 + q ^ c.factorization q ∣ (2 * (2 ^ a0 * c)) * ∏ p ∈ S0, p := by
            have hd1 : ∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t) ∣
                ∏ t ∈ (2 ^ a0 * c).primeFactors, (1 + t ^ (2 ^ a0 * c).factorization t) := by
              rw [hu0_eq]
              exact dvd_mul_left _ _
            exact hdvd_uc.trans (hd1.trans ((dvd_mul_right _ _).trans heq0.dvd))
          have hm := h_uc_mod q hq
          have hnd3 : ¬ 3 ∣ 1 + q ^ c.factorization q := fun hd => by
            have := Nat.mod_eq_zero_of_dvd hd
            omega
          have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hS0p hS0_mod hdvd_rhs hnd3
          rw [hm] at hpow
          exact two_pow_mod_three_two_implies_odd hpow.symm
        by_cases hQ2_empty : Q2 = ∅
        · have hc_q1 : ∀ q ∈ c.primeFactors, q % 3 = 1 := by
            intro q hq
            have hqc := (Nat.mem_primeFactors.mp hq).2.1
            have hq0 : q % 3 ≠ 0 := fun h0 => h3c ((Nat.dvd_of_mod_eq_zero h0).trans hqc)
            have hq2 : q % 3 ≠ 2 := fun h2 => by
              have hin : q ∈ Q2 := Finset.mem_filter.mpr ⟨hq, h2⟩
              rw [hQ2_empty] at hin
              exact absurd hin (Finset.notMem_empty q)
            omega
          have hc_h3 : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q ∧ q % 3 = 1 ∧
              Odd ((1 + q ^ c.factorization q).factorization 2) := by
            intro q hq
            have ho := huc_odd_exp q hq
            rw [hQ2_empty, Finset.sum_empty, add_zero] at ho
            exact ⟨hc_pow q hq, hc_q1 q hq, ho⟩
          have hc_19 : ∃ q ∈ c.primeFactors, q % 24 = 19 ∧ Even (c.factorization q) := by
            let M0 := (2 ^ a0 + 1) / 3
            have hM0_mul : 3 * M0 = 2 ^ a0 + 1 := Nat.mul_div_cancel' h3_dvd_0
            have hM0_pos : 0 < 2 ^ a0 + 1 := by positivity
            have hM0_nz : M0 ≠ 0 := fun h => by rw [h, mul_zero] at hM0_mul; omega
            have hM0_8 : M0 % 8 = 3 := div_three_mod_eight_eq_three (by omega) ha0_od
            have hM0_dvd : M0 ∣ 2 ^ a0 + 1 := ⟨3, by linarith⟩
            have hM0_primes : ∀ r ∈ M0.primeFactors, r % 8 = 1 ∨ r % 8 = 3 := fun r hr =>
              prime_dvd_two_pow_odd_add_one_mod_eight (Nat.mem_primeFactors.mp hr).1 ha0_od
                ((Nat.mem_primeFactors.mp hr).2.1.trans hM0_dvd)
            obtain ⟨r, hrM, hr8⟩ := exists_prime_mod_eight_eq_three_of_mod_eight_eq_three hM0_nz hM0_8 hM0_primes
            have hrP := (Nat.mem_primeFactors.mp hrM).1
            have hrM_dvd := (Nat.mem_primeFactors.mp hrM).2.1
            have hr_rhs : r ∣ (2 ^ (a0 + 1) * c) * (3 * ∏ p ∈ S0.erase 3, p) := by
              have hdiv : 2 ^ a0 + 1 ∣ (2 ^ (a0 + 1) * c) * (3 * ∏ p ∈ S0.erase 3, p) := by
                have h2a1 : 2 ^ a0 + 1 ∣ ∏ q ∈ (2 ^ a0 * c).primeFactors,
                    (1 + q ^ (2 ^ a0 * c).factorization q) := by
                  rw [hu0_eq, add_comm 1 (2 ^ a0)]
                  exact dvd_mul_right _ _
                have heq0' : (∏ q ∈ (2 ^ a0 * c).primeFactors,
                    (1 + q ^ (2 ^ a0 * c).factorization q)) * ∏ p ∈ S0, (1 + p) =
                    (2 ^ (a0 + 1) * c) * (3 * ∏ p ∈ S0.erase 3, p) := by
                  rw [heq0, ← Finset.mul_prod_erase S0 (fun p => p) h3S0]
                  ring
                exact h2a1.trans ((dvd_mul_right _ _).trans heq0'.dvd)
              exact hrM_dvd.trans (hM0_dvd.trans hdiv)
            have hr_not3 : ¬ 3 ∣ M0 := fun hd => by
              have h9 : 9 ∣ 2 ^ a0 + 1 := by
                obtain ⟨t, ht⟩ := hd
                exact ⟨t, by linarith⟩
              have hle : 2 ≤ (2 ^ a0 + 1).factorization 3 :=
                (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp
                  (by simpa using h9)
              omega
            have hr_ne3 : r ≠ 3 := fun h => hr_not3 (h ▸ hrM_dvd)
            have hr_odd : r ≠ 2 := fun h => by rw [h] at hr8; omega
            rcases hrP.dvd_mul.mp hr_rhs with hr2c | hr3S
            · rcases hrP.dvd_mul.mp hr2c with hr2a | hrc
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
                  (hrP.dvd_of_dvd_pow hr2a)) hr_odd
              · have hrc_mem : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrc, hc_pos.ne'⟩
                have hr1 : r % 3 = 1 := hc_q1 r hrc_mem
                have hr24 : r % 24 = 19 := by omega
                have h_even_exp : Even (c.factorization r) := by
                  by_contra h_odd_exp
                  have hpow8 : r ^ c.factorization r % 8 = 3 :=
                    odd_pow_mod_eight_eq_three hr8 (Nat.not_even_iff_odd.mp h_odd_exp)
                  have hvf2 : (1 + r ^ c.factorization r).factorization 2 = 2 :=
                    factorization_two_of_mod_eight_eq_four (by omega)
                  have h_odd_v2 := (hc_h3 r hrc_mem).2.2
                  rw [hvf2] at h_odd_v2
                  exact absurd h_odd_v2 (by decide)
                exact ⟨r, hrc_mem, hr24, h_even_exp⟩
            · rcases hrP.dvd_mul.mp hr3S with hr3 | hrS
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_three).mp hr3) hr_ne3
              · obtain ⟨p, hpS, hrp⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hrP hrS
                have hpeq : r = p := (Nat.prime_dvd_prime_iff_eq hrP
                  (hS0p p (Finset.mem_of_mem_erase hpS)).1).mp hrp
                subst hpeq
                have hv2 : (1 + r).factorization 2 = 2 :=
                  factorization_two_of_mod_eight_eq_four (by omega)
                have hdvd_1r : 1 + r ∣ (2 * (2 ^ a0 * c)) * ∏ p ∈ S0, p :=
                  (Finset.dvd_prod_of_mem (fun p => 1 + p)
                    (Finset.mem_of_mem_erase hpS)).trans ((dvd_mul_left _ _).trans heq0.dvd)
                have hnd3 : ¬ 3 ∣ 1 + r := by
                  have := hS0_mod r hpS
                  omega
                have h1r3 : (1 + r) % 3 = 2 := by
                  have := hS0_mod r hpS
                  omega
                have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hS0p hS0_mod hdvd_1r hnd3
                rw [h1r3] at hpow
                have hodd_sum := two_pow_mod_three_two_implies_odd hpow.symm
                change Odd ((1 + r).factorization 2 + ∑ t ∈ Q2, (1 + r).factorization t) at hodd_sum
                rw [hQ2_empty, Finset.sum_empty, add_zero, hv2] at hodd_sum
                exact absurd hodd_sum (by decide)
          refine (h3 c hc_odd hc_h3 hc_19).subset ?_
          rintro a ⟨ha5, ha_od, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩
          have h3S : 3 ∈ S := hS3.resolve_left h3c
          have hled := three_adic_ledger ha5 hc_odd h3c h3S hSp heq
          have hm2 : 2 ^ a % 3 = 2 := by
            obtain ⟨k, hk⟩ := ha_od
            rw [hk]
            exact OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd (by decide) k
          have h3_dvd : 3 ∣ 2 ^ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          have h2a_pos : 1 ≤ (2 ^ a + 1).factorization 3 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3_dvd
          have h2a_fac1 : (2 ^ a + 1).factorization 3 = 1 := by omega
          have ha15 : a % 6 = 1 ∨ a % 6 = 5 := odd_and_factorization_three_eq_one ha_od h2a_fac1
          have hS_mod : ∀ p ∈ S.erase 3, p % 3 = 1 :=
            erase_three_mod_three_of_ledger ha_od hSp hled
          let M := (2 ^ a + 1) / 3
          have hM_mul : 3 * M = 2 ^ a + 1 := Nat.mul_div_cancel' h3_dvd
          have hM_pos : 0 < 2 ^ a + 1 := by positivity
          have hM_nz : M ≠ 0 := fun h => by rw [h, mul_zero] at hM_mul; omega
          have hM_dvd : M ∣ 2 ^ a + 1 := ⟨3, by linarith⟩
          have hu_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (a := a) (c := c) (by omega) hc_odd
          have hM_rhs : M ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
            have h2a1 : 2 ^ a + 1 ∣ ∏ q ∈ (2 ^ a * c).primeFactors,
                (1 + q ^ (2 ^ a * c).factorization q) := by
              rw [hu_eq, add_comm 1 (2 ^ a)]
              exact dvd_mul_right _ _
            exact hM_dvd.trans (h2a1.trans ((dvd_mul_right _ _).trans heq.dvd))
          have hM_not3 : ¬ 3 ∣ M := fun hd => by
            have h9 : 9 ∣ 2 ^ a + 1 := by
              obtain ⟨t, ht⟩ := hd
              exact ⟨t, by linarith⟩
            have hle : 2 ≤ (2 ^ a + 1).factorization 3 :=
              (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp
                (by simpa using h9)
            omega
          have hM_mod3 : M % 3 = 1 := by
            have hpow := dvd_rhs_mod_three_eq_two_pow hM_nz hc_odd h3c hSp hS_mod hM_rhs hM_not3
            change M % 3 = 2 ^ (M.factorization 2 + ∑ r ∈ Q2, M.factorization r) % 3 at hpow
            have hf2 : M.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
              have : 2 ∣ 2 ^ a + 1 := h.trans hM_dvd
              have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
              omega)
            have hsum0 : ∑ r ∈ Q2, M.factorization r = 0 := by rw [hQ2_empty, Finset.sum_empty]
            rw [hf2, hsum0, zero_add] at hpow
            simpa using hpow
          have ha61 : a % 6 = 1 := div_three_mod_three_eq_one_imp ha15 hM_mod3
          have hM8 : M % 8 = 3 := div_three_mod_eight_eq_three (by omega) ha_od
          have hM_primes : ∀ r ∈ M.primeFactors, r % 8 = 1 ∨ r % 8 = 3 := fun r hr =>
            prime_dvd_two_pow_odd_add_one_mod_eight (Nat.mem_primeFactors.mp hr).1 ha_od
              ((Nat.mem_primeFactors.mp hr).2.1.trans hM_dvd)
          obtain ⟨r, hrM, hr8⟩ := exists_prime_mod_eight_eq_three_of_mod_eight_eq_three hM_nz hM8 hM_primes
          have hrP := (Nat.mem_primeFactors.mp hrM).1
          have hrM_dvd := (Nat.mem_primeFactors.mp hrM).2.1
          have hr_ne3 : r ≠ 3 := fun h => hM_not3 (h ▸ hrM_dvd)
          have hr_odd : r ≠ 2 := fun h => by rw [h] at hr8; omega
          have hr_rhs : r ∣ (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by
            have h1 : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by
              rw [← Finset.mul_prod_erase S (fun p => p) h3S]
              ring
            exact hrM_dvd.trans (hM_rhs.trans h1.dvd)
          have hS_props : ∀ p ∈ S.erase 3, p % 3 = 1 ∧ Odd ((1 + p).factorization 2) := by
            intro p hp
            have hp_m3 := hS_mod p hp
            have hdvd_1p : 1 + p ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s :=
              (Finset.dvd_prod_of_mem (fun s => 1 + s)
                (Finset.mem_of_mem_erase hp)).trans ((dvd_mul_left _ _).trans heq.dvd)
            have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hSp hS_mod hdvd_1p
              (fun h => by omega)
            have hm_1p : (1 + p) % 3 = 2 := by omega
            rw [hm_1p] at hpow
            have ho := two_pow_mod_three_two_implies_odd hpow.symm
            change Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r) at ho
            rw [hQ2_empty, Finset.sum_empty, add_zero] at ho
            exact ⟨hp_m3, ho⟩
          have hr_c : ∃ q ∈ c.primeFactors, q % 24 = 19 ∧ Even (c.factorization q) ∧
              q ∣ (2 ^ a + 1) / 3 := by
            rcases hrP.dvd_mul.mp hr_rhs with hr2c | hr3S
            · rcases hrP.dvd_mul.mp hr2c with hr2a | hrc
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
                  (hrP.dvd_of_dvd_pow hr2a)) hr_odd
              · have hrc_mem : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrc, hc_pos.ne'⟩
                have hr1 : r % 3 = 1 := hc_q1 r hrc_mem
                have hr24 : r % 24 = 19 := by omega
                have h_even_exp : Even (c.factorization r) := by
                  by_contra h_odd_exp
                  have hpow8 : r ^ c.factorization r % 8 = 3 :=
                    odd_pow_mod_eight_eq_three hr8 (Nat.not_even_iff_odd.mp h_odd_exp)
                  have hv2 := factorization_two_of_mod_eight_eq_four (n := 1 + r ^ c.factorization r) (by omega)
                  have ho := (hc_h3 r hrc_mem).2.2
                  rw [hv2] at ho
                  exact absurd ho (by decide)
                exact ⟨r, hrc_mem, hr24, h_even_exp, hrM_dvd⟩
            · rcases hrP.dvd_mul.mp hr3S with hr3 | hrS
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_three).mp hr3) hr_ne3
              · obtain ⟨p, hpS, hrp⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hrP hrS
                have hpeq : r = p := (Nat.prime_dvd_prime_iff_eq hrP
                  (hSp p (Finset.mem_of_mem_erase hpS)).1).mp hrp
                subst hpeq
                have hv2 := factorization_two_of_mod_eight_eq_four (n := 1 + r) (by omega)
                have ho := (hS_props r hpS).2
                rw [hv2] at ho
                exact absurd ho (by decide)
          exact ⟨ha5, ha61, hr_c, S, hS4, hSIcc, hSp, h3S, hS_props, hbud, heq⟩
        · have hQ2_ex : ∃ q ∈ c.primeFactors, q % 3 = 2 := by
            obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hQ2_empty
            exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
          refine (h4 c hc_odd h3c hc_pow hQ2_even hQ2_ex huc_odd_exp).subset ?_
          rintro a ⟨ha5, ha_od, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩
          have h3S : 3 ∈ S := hS3.resolve_left h3c
          have hled := three_adic_ledger ha5 hc_odd h3c h3S hSp heq
          have hm2 : 2 ^ a % 3 = 2 := by
            obtain ⟨k, hk⟩ := ha_od
            rw [hk]
            exact OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd (by decide) k
          have h3_dvd : 3 ∣ 2 ^ a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          have h2a_pos : 1 ≤ (2 ^ a + 1).factorization 3 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3_dvd
          have h2a_fac1 : (2 ^ a + 1).factorization 3 = 1 := by omega
          have ha15 : a % 6 = 1 ∨ a % 6 = 5 := odd_and_factorization_three_eq_one ha_od h2a_fac1
          have hS_mod : ∀ p ∈ S.erase 3, p % 3 = 1 :=
            erase_three_mod_three_of_ledger ha_od hSp hled
          let M := (2 ^ a + 1) / 3
          have hM_mul : 3 * M = 2 ^ a + 1 := Nat.mul_div_cancel' h3_dvd
          have hM_pos : 0 < 2 ^ a + 1 := by positivity
          have hM_nz : M ≠ 0 := fun h => by rw [h, mul_zero] at hM_mul; omega
          have hM_dvd : M ∣ 2 ^ a + 1 := ⟨3, by linarith⟩
          have hu_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (a := a) (c := c) (by omega) hc_odd
          have hM_rhs : M ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
            have h2a1 : 2 ^ a + 1 ∣ ∏ q ∈ (2 ^ a * c).primeFactors,
                (1 + q ^ (2 ^ a * c).factorization q) := by
              rw [hu_eq, add_comm 1 (2 ^ a)]
              exact dvd_mul_right _ _
            exact hM_dvd.trans (h2a1.trans ((dvd_mul_right _ _).trans heq.dvd))
          have hM_not3 : ¬ 3 ∣ M := fun hd => by
            have h9 : 9 ∣ 2 ^ a + 1 := by
              obtain ⟨t, ht⟩ := hd
              exact ⟨t, by linarith⟩
            have hle : 2 ≤ (2 ^ a + 1).factorization 3 :=
              (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp
                (by simpa using h9)
            omega
          have hQ2_all57 : (∀ q ∈ Q2, q % 8 = 5 ∨ q % 8 = 7) → a % 6 = 1 := by
            intro hq57
            have hM_Q2_zero : ∀ q ∈ Q2, M.factorization q = 0 := by
              intro q hq
              refine Nat.factorization_eq_zero_of_not_dvd fun hqd => ?_
              have hqP := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
              have hq13 := prime_dvd_two_pow_odd_add_one_mod_eight hqP ha_od (hqd.trans hM_dvd)
              have := hq57 q hq
              omega
            have hM_mod3 : M % 3 = 1 := by
              have hpow := dvd_rhs_mod_three_eq_two_pow hM_nz hc_odd h3c hSp hS_mod hM_rhs hM_not3
              change M % 3 = 2 ^ (M.factorization 2 + ∑ r ∈ Q2, M.factorization r) % 3 at hpow
              have hf2 : M.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => by
                have : 2 ∣ 2 ^ a + 1 := h.trans hM_dvd
                have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
                omega)
              have hsum0 : ∑ r ∈ Q2, M.factorization r = 0 := Finset.sum_eq_zero hM_Q2_zero
              rw [hf2, hsum0, zero_add] at hpow
              simpa using hpow
            exact div_three_mod_three_eq_one_imp ha15 hM_mod3
          have hS_props : ∀ p ∈ S.erase 3, p % 3 = 1 ∧
              Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r) := by
            intro p hp
            have hp_m3 := hS_mod p hp
            have hdvd_1p : 1 + p ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s :=
              (Finset.dvd_prod_of_mem (fun s => 1 + s)
                (Finset.mem_of_mem_erase hp)).trans ((dvd_mul_left _ _).trans heq.dvd)
            have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hSp hS_mod hdvd_1p
              (fun h => by omega)
            have hm_1p : (1 + p) % 3 = 2 := by omega
            rw [hm_1p] at hpow
            exact ⟨hp_m3, two_pow_mod_three_two_implies_odd hpow.symm⟩
          have hr_ex : ∃ r : ℕ, r.Prime ∧ r ∣ (2 ^ a + 1) / 3 ∧ r % 8 = 3 ∧
              (r ∈ c.primeFactors ∨
                (r ∈ S.erase 3 ∧ r % 24 = 19 ∧ Odd (∑ q ∈ Q2, (1 + r).factorization q))) := by
            have hM8 : M % 8 = 3 := div_three_mod_eight_eq_three (by omega) ha_od
            have hM_primes : ∀ r ∈ M.primeFactors, r % 8 = 1 ∨ r % 8 = 3 := fun r hr =>
              prime_dvd_two_pow_odd_add_one_mod_eight (Nat.mem_primeFactors.mp hr).1 ha_od
                ((Nat.mem_primeFactors.mp hr).2.1.trans hM_dvd)
            obtain ⟨r, hrM, hr8⟩ := exists_prime_mod_eight_eq_three_of_mod_eight_eq_three hM_nz hM8 hM_primes
            have hrP := (Nat.mem_primeFactors.mp hrM).1
            have hrM_dvd := (Nat.mem_primeFactors.mp hrM).2.1
            have hr_ne3 : r ≠ 3 := fun h => hM_not3 (h ▸ hrM_dvd)
            have hr_odd : r ≠ 2 := fun h => by rw [h] at hr8; omega
            have hr_rhs : r ∣ (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by
              have h1 : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = (2 ^ (a + 1) * c) * (3 * ∏ p ∈ S.erase 3, p) := by
                rw [← Finset.mul_prod_erase S (fun p => p) h3S]
                ring
              exact hrM_dvd.trans (hM_rhs.trans h1.dvd)
            refine ⟨r, hrP, hrM_dvd, hr8, ?_⟩
            rcases hrP.dvd_mul.mp hr_rhs with hr2c | hr3S
            · rcases hrP.dvd_mul.mp hr2c with hr2a | hrc
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
                  (hrP.dvd_of_dvd_pow hr2a)) hr_odd
              · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hrP, hrc, hc_pos.ne'⟩)
            · rcases hrP.dvd_mul.mp hr3S with hr3 | hrS
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_three).mp hr3) hr_ne3
              · obtain ⟨p, hpS, hrp⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hrP hrS
                have hpeq : r = p := (Nat.prime_dvd_prime_iff_eq hrP
                  (hSp p (Finset.mem_of_mem_erase hpS)).1).mp hrp
                subst hpeq
                have hr1 := (hS_props r hpS).1
                have hrodd := (hS_props r hpS).2
                have hv2 : (1 + r).factorization 2 = 2 :=
                  factorization_two_of_mod_eight_eq_four (by omega)
                rw [hv2] at hrodd
                have hsum_odd : Odd (∑ q ∈ Q2, (1 + r).factorization q) := by
                  obtain ⟨t, ht⟩ := hrodd
                  refine ⟨t - 1, ?_⟩
                  omega
                exact Or.inr ⟨hpS, by omega, hsum_odd⟩
          exact ⟨ha5, ha15, hQ2_all57, S, hS4, hSIcc, hSp, h3S, hS_props, hr_ex, hbud, heq⟩
      · exact Set.finite_empty.subset fun a ha => (hex ⟨a, ha⟩).elim
    refine (hev_fin.union hod_fin).subset ?_
    rintro a ⟨ha5, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩
    rcases Nat.even_or_odd a with ha_ev | ha_od
    · exact Or.inl ⟨ha5, ha_ev, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩
    · exact Or.inr ⟨ha5, ha_od, S, hS4, hSIcc, hSp, hS3, hbud, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H2_R1
