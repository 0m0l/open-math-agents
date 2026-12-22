import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R4
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R10.H2.R4.H3.R1 of step Erdos1052.erdos_1052.R10.H2.R4.H3

/-!
# `3`-Adic Dichotomy, Mod-30 Rigidity, and Rational LP Euler-Product Floors (`R10.H2.R4.H3.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H3` (bounding `padicValNat 2 n` for unitary perfect
numbers coprime to `5` with `5 ≤ padicValNat 2 n`, `padicValNat 2 n % 4 ≠ 2`, and odd prime powers
restricted to `{1, 3, 7} (mod 10)`) along the exact `3`-adic valuation `n.factorization 3` and the
parity of `padicValNat 2 n`, while unconditionally raising the `2`-adic lower bound in every branch
via rational linear-programming Euler-product certificates.

Unconditionally proved below:
1. Exact `2`-adic valuation conservation `val_two_balance`, exact `3`-adic valuation conservation
   `val_three_balance` (when `3 ∣ n`), and exclusion `n.factorization 3 % 4 ≠ 2` (since
   `3 ^ (4k + 2) ≡ 9 (mod 10)`, killing `n.factorization 3 = 2`).
2. Unified rational LP Euler-product method: for any cutoff `C > 0` and ratio `r = 1 + 1/C`,
   every prime power `q = p ^ e` satisfies `(1 + 1/q) / r ^ v_2(1 + q) ≤ C(q + 1) / (q(C + k))`
   whenever `2 ^ k ∣ 1 + q` (by Bernoulli inequality), which is `≤ 1` for all `q ≥ C` and all
   `q < C` with `C ≤ k * q`. Only a small explicit finite set `H` of primes `< C` contributes `> 1`.
3. Applying this certificate across all four branches unconditionally proves:
   - `H1` (`¬ 3 ∣ n`, `¬ 5 ∣ n`): `4 ∣ padicValNat 2 n`, all odd prime powers lie in
     `{1, 7, 13} (mod 30)`, and `C = 1000` (`|H| = 44`) forces `300 ≤ padicValNat 2 n`.
   - `H2` (`n.factorization 3 = 1`, `padicValNat 2 n % 2 = 1`, `¬ 5 ∣ n`): `padicValNat 2 n % 6 ≠ 3`,
     all odd prime powers `p ∉ {2, 3}` lie in `{1, 7, 13} (mod 30)`, and `C = 300` (`|H| = 15`)
     forces `35 ≤ padicValNat 2 n`.
   - `H3` (`n.factorization 3 = 1`, `4 ∣ padicValNat 2 n`, `¬ 5 ∣ n`): there is a unique prime
     `q ∉ {2, 3}` with `v_3(1 + q ^ v_q) = 1` and `q ^ v_q % 30 ∈ {11, 17, 23}`, all other odd
     prime powers `p ∉ {2, 3, q}` lie in `{1, 7, 13} (mod 30)`, and `C = 100` (`|H| = 7`) forces
     `16 ≤ padicValNat 2 n`.
   - `H4` (`3 ≤ n.factorization 3`, `¬ 5 ∣ n`): `n.factorization 3 % 4 ≠ 2`, exact `3`-adic and
     `2`-adic valuation conservation hold, and `C = 200` (`|H| = 24`) forces `40 ≤ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R4_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R10_H2_R4

/-- Branch `¬ 3 ∣ n, ¬ 5 ∣ n`: `4 ∣ padicValNat 2 n`, `{1, 7, 13} (mod 30)` odd prime powers,
exact `2`-adic conservation, and LP Euler-product floor `300 ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    4 ∣ padicValNat 2 n →
    300 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 30 = 1 ∨
        p ^ n.factorization p % 30 = 7 ∨
        p ^ n.factorization p % 30 = 13) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₁

/-- Branch `n.factorization 3 = 1, Odd (padicValNat 2 n), ¬ 5 ∣ n`: `padicValNat 2 n % 6 ≠ 3`,
`{1, 7, 13} (mod 30)` odd prime powers outside `{2, 3}`, exact `2`-adic conservation, and
LP Euler-product floor `35 ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 → ¬ 5 ∣ n →
    padicValNat 2 n % 2 = 1 →
    padicValNat 2 n % 6 ≠ 3 →
    35 ≤ padicValNat 2 n →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3,
      p ^ n.factorization p % 30 = 1 ∨
        p ^ n.factorization p % 30 = 7 ∨
        p ^ n.factorization p % 30 = 13) →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n - 1 →
    padicValNat 2 n ≤ A₂

/-- Branch `n.factorization 3 = 1, 4 ∣ padicValNat 2 n, ¬ 5 ∣ n`: unique `3`-adic carrier
`q ∉ {2, 3}` with `q ^ v_q % 30 ∈ {11, 17, 23}`, all remaining odd prime powers in
`{1, 7, 13} (mod 30)`, exact `2`-adic conservation, and LP floor `16 ≤ padicValNat 2 n`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 → ¬ 5 ∣ n →
    4 ∣ padicValNat 2 n →
    16 ≤ padicValNat 2 n →
    (∃ q ∈ (n.primeFactors.erase 2).erase 3,
      (1 + q ^ n.factorization q).factorization 3 = 1 ∧
      (q ^ n.factorization q % 30 = 11 ∨
        q ^ n.factorization q % 30 = 17 ∨
        q ^ n.factorization q % 30 = 23) ∧
      ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase q,
        p ^ n.factorization p % 30 = 1 ∨
          p ^ n.factorization p % 30 = 7 ∨
          p ^ n.factorization p % 30 = 13) →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n - 1 →
    padicValNat 2 n ≤ A₃

/-- Branch `3 ≤ n.factorization 3, ¬ 5 ∣ n`: `n.factorization 3 % 4 ≠ 2`, exact `3`-adic and
`2`-adic valuation conservation, `{1, 3, 7} (mod 10)` rigidity, and LP floor `40 ≤ padicValNat 2 n`. -/
def H4 : Prop :=
  ∃ A₄ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 3 → ¬ 5 ∣ n →
    n.factorization 3 % 4 ≠ 2 →
    padicValNat 2 n % 4 ≠ 2 →
    40 ≤ padicValNat 2 n →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) →
    padicValNat 2 n ≤ A₄

section Proof

private lemma two_mem_primeFactors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), h.2.ne'⟩

private lemma val_two_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors h ha5
  have hprod := prod_eq_two_mul h
  have hnz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by positivity
  have hf := congrArg (fun x => x.factorization 2) hprod
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_def n Nat.prime_two] at hf
  rw [← Finset.add_sum_erase _ _ h2mem] at hf
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add] at hf
  omega

private lemma val_three_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (h3 : 3 ∣ n) :
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors h ha5
  have hp3 : Nat.Prime 3 := by decide
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩⟩
  have hprod := prod_eq_two_mul h
  have hnz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by positivity
  have hf := congrArg (fun x => x.factorization 3) hprod
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at hf
  rw [← Finset.add_sum_erase _ _ h2mem, ← Finset.add_sum_erase _ _ h3mem] at hf
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hf3_zero : (1 + 3 ^ n.factorization 3).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have he_pos : 0 < n.factorization 3 := hp3.factorization_pos_of_dvd hn0 h3
    have hpow : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 he_pos.ne'
    exact hp3.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  rw [hf2, hf3_zero, zero_add] at hf
  exact hf.symm

private lemma prod_odd_inv_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) =
      (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors h ha5
  have hS : (∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ))) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hR : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hterm : ∀ p ∈ n.primeFactors.erase 2,
      ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) =
        ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hpos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by exact_mod_cast pow_pos hpp.pos _
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  rw [← Finset.mul_prod_erase _ _ h2mem] at hS hR
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hf2] at hS hR
  have h1p : (1 : ℚ) + ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≠ 0 := by positivity
  have h2p : ((2 ^ padicValNat 2 n : ℕ) : ℚ) ≠ 0 := by positivity
  have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hS' : ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)) =
      (2 * (n : ℚ)) / ((1 : ℚ) + ((2 ^ padicValNat 2 n : ℕ) : ℚ)) :=
    eq_div_of_mul_eq h1p (by rw [mul_comm]; exact hS)
  have hR' : ∏ p ∈ n.primeFactors.erase 2, ((p ^ n.factorization p : ℕ) : ℚ) =
      (n : ℚ) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) :=
    eq_div_of_mul_eq h2p (by rw [mul_comm]; exact hR)
  rw [hS', hR']
  push_cast
  field_simp
  ring

private lemma two_pow_div_mono {a b : ℕ} (hab : a ≤ b) :
    ((2 : ℚ) ^ a) / ((2 : ℚ) ^ a + 1) ≤ ((2 : ℚ) ^ b) / ((2 : ℚ) ^ b + 1) := by
  have ha : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
  have hb : (0 : ℚ) < (2 : ℚ) ^ b + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  have hpow : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b := pow_le_pow_right₀ (by norm_num) hab
  nlinarith

private lemma four_pow_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma sixtyfour_pow_mod_nine (k : ℕ) : 64 ^ k % 9 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma eightyone_pow_mod_ten (k : ℕ) : 81 ^ k % 10 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma three_dvd_one_add_two_pow_odd {a : ℕ} (ha : a % 2 = 1) : 3 ∣ 1 + 2 ^ a := by
  let k := a / 2
  have hae : a = 2 * k + 1 := by have := Nat.div_add_mod a 2; omega
  rw [hae, pow_add, pow_mul]
  refine Nat.dvd_of_mod_eq_zero ?_
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by simpa using four_pow_mod_three k
  rw [Nat.add_mod, Nat.mul_mod, h4]
  decide

private lemma not_three_dvd_one_add_two_pow_even {a : ℕ} (ha : a % 2 = 0) : ¬ 3 ∣ 1 + 2 ^ a := by
  let k := a / 2
  have hae : a = 2 * k := by have := Nat.div_add_mod a 2; omega
  rw [hae, pow_mul]
  intro hd
  have h0 : (1 + (2 ^ 2) ^ k) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by simpa using four_pow_mod_three k
  rw [Nat.add_mod, h4] at h0
  omega

private lemma nine_dvd_one_add_two_pow_mod6 {a : ℕ} (ha : a % 6 = 3) : 9 ∣ 1 + 2 ^ a := by
  let k := a / 6
  have hae : a = 6 * k + 3 := by have := Nat.div_add_mod a 6; omega
  rw [hae, pow_add, pow_mul]
  refine Nat.dvd_of_mod_eq_zero ?_
  have h64 : (2 ^ 6) ^ k % 9 = 1 := by simpa using sixtyfour_pow_mod_nine k
  rw [Nat.add_mod, Nat.mul_mod, h64]
  decide

private lemma three_pow_mod_ten_eq_nine {e : ℕ} (he : e % 4 = 2) : 3 ^ e % 10 = 9 := by
  let k := e / 4
  have hee : e = 4 * k + 2 := by have := Nat.div_add_mod e 4; omega
  rw [hee, pow_add, pow_mul]
  have h81 : (3 ^ 4) ^ k % 10 = 1 := by simpa using eightyone_pow_mod_ten k
  rw [Nat.mul_mod, h81]
  decide

private lemma unique_of_sum_eq_one {T : Finset ℕ} {f : ℕ → ℕ} (hsum : ∑ p ∈ T, f p = 1) :
    ∃ q ∈ T, f q = 1 ∧ ∀ p ∈ T.erase q, f p = 0 := by
  have hex : ∃ q ∈ T, f q ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ p ∈ T, f p = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨q, hqT, hq0⟩ := hex
  have hsplit := Finset.add_sum_erase T f hqT
  rw [hsum] at hsplit
  have hfq : f q = 1 := by omega
  have hrest : ∑ p ∈ T.erase q, f p = 0 := by omega
  refine ⟨q, hqT, hfq, ?_⟩
  intro p hp
  exact (Finset.sum_eq_zero_iff.mp hrest) p hp

private lemma seven_le_of_not_dvd_35 {n p : ℕ} (h3 : p ≠ 3) (h5 : ¬ 5 ∣ n)
    (hp : p ∈ n.primeFactors.erase 2) : 7 ≤ p := by
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hp5 : p ≠ 5 := by
    intro h
    subst h
    exact h5 (Nat.dvd_of_mem_primeFactors hpm)
  have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
  have hp6 : p ≠ 6 := fun h => by subst h; exact absurd hpp (by decide)
  have h2le : 2 ≤ p := hpp.two_le
  omega

private lemma prime_not_dvd_lt {p d : ℕ} (hp : p.Prime) (hd1 : 1 < d) (hdlt : d < p) : ¬ d ∣ p := by
  intro hd
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

private lemma prime_mem_lt32 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hplt : p < 32) :
    p ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have h2 : p % 2 ≠ 0 := fun h => prime_not_dvd_lt hp (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h3 : p % 3 ≠ 0 := fun h => prime_not_dvd_lt hp (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h5 : p % 5 ≠ 0 := fun h => prime_not_dvd_lt hp (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero h)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  interval_cases p <;> omega

private lemma pow_two_k2_dvd (m : ℕ) :
    2 ^ (if 64 ∣ m then 6 else if 32 ∣ m then 5 else if 16 ∣ m then 4
      else if 8 ∣ m then 3 else if 4 ∣ m then 2 else if 2 ∣ m then 1 else 0) ∣ m := by
  split_ifs <;> first | assumption | exact one_dvd m

private lemma inv_ratio_le_of_pow_dvd {C q k : ℕ} (hC : 0 < C) (hq : 0 < q)
    (hk : 2 ^ k ∣ 1 + q) :
    ((1 : ℚ) + (q : ℚ)⁻¹) / ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + q).factorization 2) ≤
      ((C * (q + 1) : ℕ) : ℚ) / ((q * (C + k) : ℕ) : ℚ) := by
  have hk_le : k ≤ (1 + q).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hk
  have hC0 : (0 : ℚ) < C := by exact_mod_cast hC
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have h1r : (1 : ℚ) ≤ 1 + (C : ℚ)⁻¹ := by
    have : (0 : ℚ) ≤ (C : ℚ)⁻¹ := by positivity
    linarith
  have hpow : ((1 : ℚ) + (C : ℚ)⁻¹) ^ k ≤ ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + q).factorization 2) :=
    pow_le_pow_right₀ h1r hk_le
  have hbern : (1 : ℚ) + (k : ℚ) * (C : ℚ)⁻¹ ≤ ((1 : ℚ) + (C : ℚ)⁻¹) ^ k :=
    one_add_mul_le_pow (by linarith [inv_nonneg.mpr hC0.le]) k
  have hden_le : (1 : ℚ) + (k : ℚ) * (C : ℚ)⁻¹ ≤
      ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + q).factorization 2) := hbern.trans hpow
  have hden_pos : (0 : ℚ) < 1 + (k : ℚ) * (C : ℚ)⁻¹ := by positivity
  have hstep : ((1 : ℚ) + (q : ℚ)⁻¹) / ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + q).factorization 2) ≤
      ((1 : ℚ) + (q : ℚ)⁻¹) / ((1 : ℚ) + (k : ℚ) * (C : ℚ)⁻¹) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine hstep.trans_eq ?_
  push_cast
  field_simp

private lemma inv_ratio_le_one_of_mul_ge {C q k : ℕ} (hC : 0 < C) (hq : 0 < q)
    (hk : 2 ^ k ∣ 1 + q) (hge : C ≤ k * q) :
    ((1 : ℚ) + (q : ℚ)⁻¹) / ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + q).factorization 2) ≤ 1 := by
  refine (inv_ratio_le_of_pow_dvd hC hq hk).trans ?_
  have hden : (0 : ℚ) < ((q * (C + k) : ℕ) : ℚ) := by positivity
  rw [div_le_one hden]
  exact_mod_cast (by nlinarith : C * (q + 1) ≤ q * (C + k))

private lemma prod_le_of_lp_cap {T H : Finset ℕ} {f M : ℕ → ℚ} {w : ℕ → ℕ} {r : ℚ}
    (hr : 0 < r) (hf0 : ∀ p ∈ T, 0 ≤ f p) (hM1 : ∀ p ∈ H, 1 ≤ M p)
    (hcap : ∀ p ∈ T, f p / r ^ w p ≤ if p ∈ H then M p else 1) :
    ∏ p ∈ T, f p ≤ (∏ p ∈ H, M p) * r ^ (∑ p ∈ T, w p) := by
  have hrpow : 0 < r ^ (∑ p ∈ T, w p) := pow_pos hr _
  rw [← div_le_iff₀ hrpow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  have h1 : ∏ p ∈ T, (f p / r ^ w p) ≤ ∏ p ∈ T, (if p ∈ H then M p else 1) :=
    Finset.prod_le_prod (fun p hp => div_nonneg (hf0 p hp) (pow_nonneg hr.le _)) hcap
  have h2 : ∏ p ∈ T, (if p ∈ H then M p else 1) = ∏ p ∈ T ∩ H, M p := by
    rw [Finset.prod_ite_mem]
  have h3 : ∏ p ∈ T ∩ H, M p ≤ ∏ p ∈ H, M p := by
    have hsplit := Finset.prod_sdiff (f := M) (Finset.inter_subset_right : T ∩ H ⊆ H)
    have hge1 : (1 : ℚ) ≤ ∏ p ∈ H \ (T ∩ H), M p :=
      Finset.one_le_prod (fun p hp => hM1 p (Finset.mem_sdiff.mp hp).1)
    have hnn : (0 : ℚ) ≤ ∏ p ∈ T ∩ H, M p :=
      Finset.prod_nonneg (fun p hp => by linarith [hM1 p (Finset.mem_inter.mp hp).2])
    nlinarith
  exact h1.trans (h2.le.trans h3)

private lemma nat_ratio_le_ratio {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hb' hd']
  exact_mod_cast h

private lemma lp_pointwise_mod30 {n p C Kmax : ℕ} {H : Finset ℕ}
    (hC : 0 < C) (hC1024 : C ≤ 1024)
    (hK : ∀ x : ℕ, x < C → x / 30 < Kmax)
    (hp : p ∈ n.primeFactors.erase 2) (hp7 : 7 ≤ p)
    (hmod : p ^ n.factorization p % 30 = 1 ∨ p ^ n.factorization p % 30 = 7 ∨
      p ^ n.factorization p % 30 = 13)
    (hdec1 : ∀ k ∈ Finset.range Kmax, ∀ r ∈ ([1, 7, 13] : List ℕ),
      let x := 30 * k + r
      7 ≤ x → x < C → x ∉ H →
      (∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d ∣ x ∧ d < x) ∨
      C ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x)
    (hdec2 : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ∀ e ∈ ([2, 3] : List ℕ),
      x ^ e < C → (x ^ e % 30 = 1 ∨ x ^ e % 30 = 7 ∨ x ^ e % 30 = 13) →
      (x ∈ H ∧
        (let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
         let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
           else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
         (C * (x ^ e + 1)) * (qe * (C + ke)) ≤ (C * (qe + 1)) * (x ^ e * (C + kx)))) ∨
      C ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e)
    (hM1 : ∀ x ∈ H,
      let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
      let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
        else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
      (1 : ℚ) ≤ ((C * (qe + 1) : ℕ) : ℚ) / ((qe * (C + ke) : ℕ) : ℚ)) :
    ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) /
        ((1 : ℚ) + (C : ℚ)⁻¹) ^ ((1 + p ^ n.factorization p).factorization 2) ≤
      if p ∈ H then
        let qe := if p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 then p else p * p
        let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
          else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
        ((C * (qe + 1) : ℕ) : ℚ) / ((qe * (C + ke) : ℕ) : ℚ)
      else 1 := by
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hpm).2.2
  have he_pos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
  set e := n.factorization p
  set q := p ^ e
  have hq_pos : 0 < q := pow_pos hpp.pos e
  have hq_odd : 2 ∣ 1 + q := by
    have : Odd q := (hpp.odd_of_ne_two hp2).pow
    rw [add_comm, ← even_iff_two_dvd]
    exact this.add_one
  have hone_le_rhs : (1 : ℚ) ≤
      if p ∈ H then
        let qe := if p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 then p else p * p
        let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
          else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
        ((C * (qe + 1) : ℕ) : ℚ) / ((qe * (C + ke) : ℕ) : ℚ)
      else 1 := by
    by_cases hpH : p ∈ H
    · rw [if_pos hpH]
      exact hM1 p hpH
    · rw [if_neg hpH]
  by_cases hqC : C ≤ q
  · exact (inv_ratio_le_one_of_mul_ge (k := 1) hC hq_pos (by simpa using hq_odd) (by omega)).trans hone_le_rhs
  · push Not at hqC
    by_cases he1 : e = 1
    · have hqp : q = p := by simp [q, he1]
      rw [hqp] at hmod hqC hq_pos ⊢
      by_cases hpH : p ∈ H
      · rw [if_pos hpH]
        have hqe : (if p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 then p else p * p) = p := if_pos hmod
        dsimp only
        rw [hqe]
        exact inv_ratio_le_of_pow_dvd hC hq_pos (pow_two_k2_dvd (1 + p))
      · rw [if_neg hpH]
        have hk_mem : p / 30 ∈ Finset.range Kmax := Finset.mem_range.mpr (hK p hqC)
        have hr_mem : p % 30 ∈ ([1, 7, 13] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hmod
        have hp_eq : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
        have hres := hdec1 (p / 30) hk_mem (p % 30) hr_mem
        dsimp only at hres
        rw [hp_eq] at hres
        rcases hres hp7 hqC hpH with ⟨d, hdmem, hddvd, hdlt⟩ | hge
        · exfalso
          have hd1 : 1 < d := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
            rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          exact prime_not_dvd_lt hpp hd1 hdlt hddvd
        · exact inv_ratio_le_one_of_mul_ge hC hq_pos (pow_two_k2_dvd (1 + p)) hge
    · have he2 : 2 ≤ e := by omega
      have hp2lt : p ^ 2 < C := lt_of_le_of_lt (Nat.pow_le_pow_right hpp.pos he2) hqC
      have hp_lt32 : p < 32 := by nlinarith
      have hp_mem : p ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) :=
        prime_mem_lt32 hpp hp7 hp_lt32
      have he_lt4 : e < 4 := by
        by_contra hge
        push Not at hge
        have : 7 ^ 4 ≤ p ^ e := (Nat.pow_le_pow_left hp7 4).trans (Nat.pow_le_pow_right (by omega) hge)
        omega
      have he_mem : e ∈ ([2, 3] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      rcases hdec2 p hp_mem e he_mem hqC hmod with ⟨hpH, hnat⟩ | hge
      · rw [if_pos hpH]
        refine (inv_ratio_le_of_pow_dvd hC hq_pos (pow_two_k2_dvd (1 + q))).trans ?_
        dsimp only at hnat ⊢
        have hqe_pos : 0 < (if p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 13 then p else p * p) := by
          split_ifs <;> positivity
        exact nat_ratio_le_ratio (by positivity) (by positivity) hnat
      · exact (inv_ratio_le_one_of_mul_ge hC hq_pos (pow_two_k2_dvd (1 + q)) hge).trans hone_le_rhs

private lemma branch1_a_ge_300 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hdiv4 : 4 ∣ padicValNat 2 n)
    (hmod30 : ∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 30 = 1 ∨
        p ^ n.factorization p % 30 = 7 ∨
        p ^ n.factorization p % 30 = 13) :
    300 ≤ padicValNat 2 n := by
  let H0 : Finset ℕ := {7, 11, 13, 19, 29, 31, 37, 43, 61, 67, 73}
  let H1s : Finset ℕ := {97, 103, 127, 151, 157, 163, 181, 193, 211, 241, 277}
  let H2s : Finset ℕ := {283, 307, 313, 331, 337, 373, 397, 421, 433, 457, 541}
  let H3s : Finset ℕ := {577, 601, 613, 661, 673, 733, 757, 853, 877, 937, 997}
  let H : Finset ℕ := (H0 ∪ H1s) ∪ (H2s ∪ H3s)
  let HL : List ℕ := [7, 11, 13, 19, 29, 31, 37, 43, 61, 67, 73,
    97, 103, 127, 151, 157, 163, 181, 193, 211, 241, 277,
    283, 307, 313, 331, 337, 373, 397, 421, 433, 457, 541,
    577, 601, 613, 661, 673, 733, 757, 853, 877, 937, 997]
  have hHL : ∀ x : ℕ, x ∈ H ↔ x ∈ HL := by
    intro x
    simp only [H, H0, H1s, H2s, H3s, HL, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  let M : ℕ → ℚ := fun x =>
    let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
    let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
      else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
    ((1000 * (qe + 1) : ℕ) : ℚ) / ((qe * (1000 + ke) : ℕ) : ℚ)
  have hdec1L : ∀ k ∈ Finset.range 34, ∀ r ∈ ([1, 7, 13] : List ℕ),
      let x := 30 * k + r
      7 ≤ x → x < 1000 → x ∉ HL →
      (∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d ∣ x ∧ d < x) ∨
      1000 ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x := by
    decide
  have hdec1 : ∀ k ∈ Finset.range 34, ∀ r ∈ ([1, 7, 13] : List ℕ),
      let x := 30 * k + r
      7 ≤ x → x < 1000 → x ∉ H →
      (∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d ∣ x ∧ d < x) ∨
      1000 ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x :=
    fun k hk r hr h7 hlt hnH => hdec1L k hk r hr h7 hlt (fun hL => hnH ((hHL _).mpr hL))
  have hdec2L : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ∀ e ∈ ([2, 3] : List ℕ),
      x ^ e < 1000 → (x ^ e % 30 = 1 ∨ x ^ e % 30 = 7 ∨ x ^ e % 30 = 13) →
      (x ∈ HL ∧
        (let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
         let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
           else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
         (1000 * (x ^ e + 1)) * (qe * (1000 + ke)) ≤ (1000 * (qe + 1)) * (x ^ e * (1000 + kx)))) ∨
      1000 ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e := by
    decide
  have hdec2 : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ∀ e ∈ ([2, 3] : List ℕ),
      x ^ e < 1000 → (x ^ e % 30 = 1 ∨ x ^ e % 30 = 7 ∨ x ^ e % 30 = 13) →
      (x ∈ H ∧
        (let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
         let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
           else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
         (1000 * (x ^ e + 1)) * (qe * (1000 + ke)) ≤ (1000 * (qe + 1)) * (x ^ e * (1000 + kx)))) ∨
      1000 ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e := by
    intro x hx e he hlt hm
    rcases hdec2L x hx e he hlt hm with ⟨hxL, hnat⟩ | hge
    · exact Or.inl ⟨(hHL x).mpr hxL, hnat⟩
    · exact Or.inr hge
  have hM1_natL : ∀ x ∈ HL,
      let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
      let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
        else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
      0 < qe ∧ qe * (1000 + ke) ≤ 1000 * (qe + 1) := by decide
  have hM1 : ∀ x ∈ H, 1 ≤ M x := by
    intro x hx
    obtain ⟨hq0, hle⟩ := hM1_natL x ((hHL x).mp hx)
    dsimp only [M]
    rw [one_le_div (by positivity)]
    exact_mod_cast hle
  have hprod_le : ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤
      (∏ x ∈ H, M x) * ((1 : ℚ) + (1000 : ℚ)⁻¹) ^ (padicValNat 2 n + 1) := by
    rw [← val_two_balance h ha5]
    refine prod_le_of_lp_cap (by norm_num) (fun _ _ => by positivity) hM1 ?_
    intro p hp
    have hp3 : p ≠ 3 := fun hp3' => by
      subst hp3'
      exact h3 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    exact lp_pointwise_mod30 (C := 1000) (Kmax := 34) (by norm_num) (by norm_num) (fun _ hx => by omega)
      hp (seven_le_of_not_dvd_35 hp3 h5 hp) (hmod30 p hp) hdec1 hdec2 hM1
  have hH0 : ∏ x ∈ H0, M x ≤ 8667 / 6250 := by norm_num [H0, M]
  have hH1 : ∏ x ∈ H1s, M x ≤ 104919 / 100000 := by norm_num [H1s, M]
  have hH2 : ∏ x ∈ H2s, M x ≤ 127 / 125 := by norm_num [H2s, M]
  have hH3 : ∏ x ∈ H3s, M x ≤ 10041 / 10000 := by norm_num [H3s, M]
  have hdisj01 : Disjoint H0 H1s := by decide
  have hdisj23 : Disjoint H2s H3s := by decide
  have hdisj0123 : Disjoint (H0 ∪ H1s) (H2s ∪ H3s) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩,
       Finset.disjoint_union_right.mpr ⟨by decide, by decide⟩⟩
  have hH_ub : ∏ x ∈ H, M x ≤ (8667 / 6250 : ℚ) * (104919 / 100000) * (127 / 125) * (10041 / 10000) := by
    dsimp only [H]
    rw [Finset.prod_union hdisj0123, Finset.prod_union hdisj01, Finset.prod_union hdisj23]
    have hp1 : 0 ≤ ∏ x ∈ H1s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    have hp2 : 0 ≤ ∏ x ∈ H2s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    have hp3 : 0 ≤ ∏ x ∈ H3s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    have h01 : (∏ x ∈ H0, M x) * (∏ x ∈ H1s, M x) ≤ (8667 / 6250 : ℚ) * (104919 / 100000) :=
      mul_le_mul hH0 hH1 hp1 (by norm_num)
    have h23 : (∏ x ∈ H2s, M x) * (∏ x ∈ H3s, M x) ≤ (127 / 125 : ℚ) * (10041 / 10000) :=
      mul_le_mul hH2 hH3 hp3 (by norm_num)
    have := mul_le_mul h01 h23 (mul_nonneg hp2 hp3) (by norm_num)
    linarith
  rw [prod_odd_inv_eq h ha5] at hprod_le
  have hkey : (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) ≤
      ((8667 / 6250 : ℚ) * (104919 / 100000) * (127 / 125) * (10041 / 10000)) *
        ((1001 / 1000 : ℚ) ^ (padicValNat 2 n + 1)) := by
    have hr_eq : (1 : ℚ) + (1000 : ℚ)⁻¹ = 1001 / 1000 := by norm_num
    rw [hr_eq] at hprod_le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hH_ub (by positivity))
  have ha8 : 8 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := hdiv4; omega
  have ha16 : 16 ≤ padicValNat 2 n := by
    by_contra hlt
    push Not at hlt
    have hlhs : (512 / 257 : ℚ) ≤ (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
      have hm := two_pow_div_mono ha8
      have h512 : (2 : ℚ) * ((2 : ℚ) ^ 8 / ((2 : ℚ) ^ 8 + 1)) = 512 / 257 := by norm_num
      linarith [show (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) =
        2 * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by ring]
    have hpow17 : (1001 / 1000 : ℚ) ^ (padicValNat 2 n + 1) ≤ (1001 / 1000 : ℚ) ^ 17 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp17 : (1001 / 1000 : ℚ) ^ 17 ≤ 50857 / 50000 := by norm_num
    have h1 := hlhs.trans hkey
    have h2 : (1001 / 1000 : ℚ) ^ (padicValNat 2 n + 1) ≤ 50857 / 50000 := hpow17.trans hp17
    nlinarith
  by_contra hlt
  push Not at hlt
  have ha296 : padicValNat 2 n ≤ 296 := by obtain ⟨k, hk⟩ := hdiv4; omega
  have hlhs : (131072 / 65537 : ℚ) ≤ (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
    have hm := two_pow_div_mono ha16
    have h65 : (2 : ℚ) * ((2 : ℚ) ^ 16 / ((2 : ℚ) ^ 16 + 1)) = 131072 / 65537 := by norm_num
    linarith [show (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) =
      2 * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by ring]
  have hpow297 : (1001 / 1000 : ℚ) ^ (padicValNat 2 n + 1) ≤ (1001 / 1000 : ℚ) ^ 297 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp11 : (1001 / 1000 : ℚ) ^ 11 ≤ 50553 / 50000 := by norm_num
  have hp99 : (1001 / 1000 : ℚ) ^ 99 ≤ 55203 / 50000 := by
    have : ((1001 / 1000 : ℚ) ^ 11) ^ 9 ≤ (50553 / 50000 : ℚ) ^ 9 := pow_le_pow_left₀ (by norm_num) hp11 9
    have h9 : (50553 / 50000 : ℚ) ^ 9 ≤ 55203 / 50000 := by norm_num
    simpa [← pow_mul] using this.trans h9
  have hp297 : (1001 / 1000 : ℚ) ^ 297 ≤ 6729 / 5000 := by
    have : ((1001 / 1000 : ℚ) ^ 99) ^ 3 ≤ (55203 / 50000 : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp99 3
    have h3p : (55203 / 50000 : ℚ) ^ 3 ≤ 6729 / 5000 := by norm_num
    simpa [← pow_mul] using this.trans h3p
  have h1 := hlhs.trans hkey
  have h2 := hpow297.trans hp297
  nlinarith

private lemma prod_erase3_inv_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (hv3 : n.factorization 3 = 1) :
    ∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) =
      (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hp3 : Nat.Prime 3 := by decide
  have h3dvd : 3 ∣ n := (hp3.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3dvd, hn0⟩⟩
  have hprod := prod_odd_inv_eq h ha5
  rw [← Finset.mul_prod_erase _ _ h3mem, hv3] at hprod
  have h43 : (1 : ℚ) + ((3 ^ 1 : ℕ) : ℚ)⁻¹ = 4 / 3 := by norm_num
  rw [h43] at hprod
  have hres : ∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) =
      (3 / 4 : ℚ) * ((2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
    linarith
  rw [hres]
  field_simp
  norm_num

private lemma val_two_erase3_of_v3_eq_one {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (hv3 : n.factorization 3 = 1) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n - 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hp3 : Nat.Prime 3 := by decide
  have h3dvd : 3 ∣ n := (hp3.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3dvd, hn0⟩⟩
  have hbal := val_two_balance h ha5
  rw [← Finset.add_sum_erase _ _ h3mem, hv3] at hbal
  have hf4 : (1 + 3 ^ 1).factorization 2 = 2 := by
    have : (1 + 3 ^ 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [hf4] at hbal
  omega

private lemma branch2a_a_ge_35 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (hv3 : n.factorization 3 = 1) (h5 : ¬ 5 ∣ n)
    (hodd : padicValNat 2 n % 2 = 1) (hmod6 : padicValNat 2 n % 6 ≠ 3)
    (hmod30 : ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      p ^ n.factorization p % 30 = 1 ∨
        p ^ n.factorization p % 30 = 7 ∨
        p ^ n.factorization p % 30 = 13) :
    35 ≤ padicValNat 2 n := by
  let H0 : Finset ℕ := {7, 11, 13, 31, 37, 43, 61, 67}
  let H1s : Finset ℕ := {73, 97, 157, 181, 193, 241, 277}
  let H : Finset ℕ := H0 ∪ H1s
  let M : ℕ → ℚ := fun x =>
    let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
    let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
      else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
    ((300 * (qe + 1) : ℕ) : ℚ) / ((qe * (300 + ke) : ℕ) : ℚ)
  have hdec1 : ∀ k ∈ Finset.range 10, ∀ r ∈ ([1, 7, 13] : List ℕ),
      let x := 30 * k + r
      7 ≤ x → x < 300 → x ∉ H →
      (∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d ∣ x ∧ d < x) ∨
      300 ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x := by
    decide
  have hdec2 : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ∀ e ∈ ([2, 3] : List ℕ),
      x ^ e < 300 → (x ^ e % 30 = 1 ∨ x ^ e % 30 = 7 ∨ x ^ e % 30 = 13) →
      (x ∈ H ∧
        (let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
         let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
           else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
         (300 * (x ^ e + 1)) * (qe * (300 + ke)) ≤ (300 * (qe + 1)) * (x ^ e * (300 + kx)))) ∨
      300 ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e := by
    decide
  have hM1_nat : ∀ x ∈ H,
      let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
      let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
        else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
      0 < qe ∧ qe * (300 + ke) ≤ 300 * (qe + 1) := by decide
  have hM1 : ∀ x ∈ H, 1 ≤ M x := by
    intro x hx
    obtain ⟨hq0, hle⟩ := hM1_nat x hx
    dsimp only [M]
    rw [one_le_div (by positivity)]
    exact_mod_cast hle
  have hprod_le : ∏ p ∈ (n.primeFactors.erase 2).erase 3,
        ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤
      (∏ x ∈ H, M x) * ((1 : ℚ) + (300 : ℚ)⁻¹) ^ (padicValNat 2 n - 1) := by
    rw [← val_two_erase3_of_v3_eq_one h ha5 hv3]
    refine prod_le_of_lp_cap (by norm_num) (fun _ _ => by positivity) hM1 ?_
    intro p hp
    obtain ⟨hp3, hp2m⟩ := Finset.mem_erase.mp hp
    exact lp_pointwise_mod30 (C := 300) (Kmax := 10) (by norm_num) (by norm_num) (fun _ hx => by omega)
      hp2m (seven_le_of_not_dvd_35 hp3 h5 hp2m) (hmod30 p hp) hdec1 hdec2 hM1
  have hH0 : ∏ x ∈ H0, M x ≤ 131689 / 100000 := by norm_num [H0, M]
  have hH1 : ∏ x ∈ H1s, M x ≤ 102567 / 100000 := by norm_num [H1s, M]
  have hdisj : Disjoint H0 H1s := by decide
  have hH_ub : ∏ x ∈ H, M x ≤ (131689 / 100000 : ℚ) * (102567 / 100000) := by
    dsimp only [H]
    rw [Finset.prod_union hdisj]
    have hp1 : 0 ≤ ∏ x ∈ H1s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    exact mul_le_mul hH0 hH1 hp1 (by norm_num)
  rw [prod_erase3_inv_eq h ha5 hv3] at hprod_le
  have hkey : (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) ≤
      ((131689 / 100000 : ℚ) * (102567 / 100000)) * ((301 / 300 : ℚ) ^ (padicValNat 2 n - 1)) := by
    have hr_eq : (1 : ℚ) + (300 : ℚ)⁻¹ = 301 / 300 := by norm_num
    rw [hr_eq] at hprod_le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hH_ub (by positivity))
  have ha13 : 13 ≤ padicValNat 2 n := by
    by_contra hlt
    push Not at hlt
    have hlhs : (16 / 11 : ℚ) ≤
        (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
      have hm := two_pow_div_mono ha5
      have h16 : (3 / 2 : ℚ) * ((2 : ℚ) ^ 5 / ((2 : ℚ) ^ 5 + 1)) = 16 / 11 := by norm_num
      linarith [show (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) =
        (3 / 2 : ℚ) * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by field_simp]
    have hpow22 : (301 / 300 : ℚ) ^ (padicValNat 2 n - 1) ≤ (301 / 300 : ℚ) ^ 22 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq11 : (301 / 300 : ℚ) ^ 11 ≤ 103729 / 100000 := by norm_num
    have hq22 : (301 / 300 : ℚ) ^ 22 ≤ 53799 / 50000 := by
      have : ((301 / 300 : ℚ) ^ 11) ^ 2 ≤ (103729 / 100000 : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq11 2
      have hsq : (103729 / 100000 : ℚ) ^ 2 ≤ 53799 / 50000 := by norm_num
      simpa [← pow_mul] using this.trans hsq
    have h1 := hlhs.trans hkey
    have h2 := hpow22.trans hq22
    nlinarith
  have ha33 : 33 ≤ padicValNat 2 n := by
    by_contra hlt
    push Not at hlt
    have hlhs : (12288 / 8193 : ℚ) ≤
        (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
      have hm := two_pow_div_mono ha13
      have h12 : (3 / 2 : ℚ) * ((2 : ℚ) ^ 13 / ((2 : ℚ) ^ 13 + 1)) = 12288 / 8193 := by norm_num
      linarith [show (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) =
        (3 / 2 : ℚ) * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by field_simp]
    have hpow31 : (301 / 300 : ℚ) ^ (padicValNat 2 n - 1) ≤ (301 / 300 : ℚ) ^ 31 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq11 : (301 / 300 : ℚ) ^ 11 ≤ 103729 / 100000 := by norm_num
    have hq22 : (301 / 300 : ℚ) ^ 22 ≤ 53799 / 50000 := by
      have : ((301 / 300 : ℚ) ^ 11) ^ 2 ≤ (103729 / 100000 : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq11 2
      have hsq : (103729 / 100000 : ℚ) ^ 2 ≤ 53799 / 50000 := by norm_num
      simpa [← pow_mul] using this.trans hsq
    have hq31 : (301 / 300 : ℚ) ^ 31 ≤ 11088 / 10000 := by
      have h9 : (301 / 300 : ℚ) ^ 9 ≤ 10305 / 10000 := by norm_num
      have hmul : (301 / 300 : ℚ) ^ 22 * (301 / 300 : ℚ) ^ 9 ≤ (53799 / 50000 : ℚ) * (10305 / 10000) :=
        mul_le_mul hq22 h9 (by positivity) (by norm_num)
      have hfin : (53799 / 50000 : ℚ) * (10305 / 10000) ≤ 11088 / 10000 := by norm_num
      simpa [← pow_add] using hmul.trans hfin
    have h1 := hlhs.trans hkey
    have h2 := hpow31.trans hq31
    nlinarith
  omega

private lemma branch2b_a_ge_16 {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (hv3 : n.factorization 3 = 1) (h5 : ¬ 5 ∣ n)
    (hdiv4 : 4 ∣ padicValNat 2 n)
    (hqmem : q ∈ (n.primeFactors.erase 2).erase 3)
    (hqmod : q ^ n.factorization q % 30 = 11 ∨
      q ^ n.factorization q % 30 = 17 ∨
      q ^ n.factorization q % 30 = 23)
    (hmod30 : ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase q,
      p ^ n.factorization p % 30 = 1 ∨
        p ^ n.factorization p % 30 = 7 ∨
        p ^ n.factorization p % 30 = 13) :
    16 ≤ padicValNat 2 n := by
  let H : Finset ℕ := {7, 13, 37, 43, 61, 73, 97}
  let M : ℕ → ℚ := fun x =>
    let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
    let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
      else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
    ((100 * (qe + 1) : ℕ) : ℚ) / ((qe * (100 + ke) : ℕ) : ℚ)
  have hdec1 : ∀ k ∈ Finset.range 4, ∀ r ∈ ([1, 7, 13] : List ℕ),
      let x := 30 * k + r
      7 ≤ x → x < 100 → x ∉ H →
      (∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), d ∣ x ∧ d < x) ∨
      100 ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x := by
    decide
  have hdec2 : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ∀ e ∈ ([2, 3] : List ℕ),
      x ^ e < 100 → (x ^ e % 30 = 1 ∨ x ^ e % 30 = 7 ∨ x ^ e % 30 = 13) →
      (x ∈ H ∧
        (let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
         let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
           else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
         (100 * (x ^ e + 1)) * (qe * (100 + ke)) ≤ (100 * (qe + 1)) * (x ^ e * (100 + kx)))) ∨
      100 ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e := by
    decide
  have hM1_nat : ∀ x ∈ H,
      let qe := if x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13 then x else x * x
      let ke := if 64 ∣ 1 + qe then 6 else if 32 ∣ 1 + qe then 5 else if 16 ∣ 1 + qe then 4
        else if 8 ∣ 1 + qe then 3 else if 4 ∣ 1 + qe then 2 else if 2 ∣ 1 + qe then 1 else 0
      0 < qe ∧ qe * (100 + ke) ≤ 100 * (qe + 1) := by decide
  have hM1 : ∀ x ∈ H, 1 ≤ M x := by
    intro x hx
    obtain ⟨hq0, hle⟩ := hM1_nat x hx
    dsimp only [M]
    rw [one_le_div (by positivity)]
    exact_mod_cast hle
  have hprod_rest : ∏ p ∈ ((n.primeFactors.erase 2).erase 3).erase q,
        ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤
      (∏ x ∈ H, M x) *
        ((1 : ℚ) + (100 : ℚ)⁻¹) ^
          (∑ p ∈ ((n.primeFactors.erase 2).erase 3).erase q, (1 + p ^ n.factorization p).factorization 2) := by
    refine prod_le_of_lp_cap (by norm_num) (fun _ _ => by positivity) hM1 ?_
    intro p hp
    have hp3m := Finset.mem_of_mem_erase hp
    obtain ⟨hp3, hp2m⟩ := Finset.mem_erase.mp hp3m
    exact lp_pointwise_mod30 (C := 100) (Kmax := 4) (by norm_num) (by norm_num) (fun _ hx => by omega)
      hp2m (seven_le_of_not_dvd_35 hp3 h5 hp2m) (hmod30 p hp) hdec1 hdec2 hM1
  have hq_ratio : ((1 : ℚ) + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) /
      ((1 : ℚ) + (100 : ℚ)⁻¹) ^ ((1 + q ^ n.factorization q).factorization 2) ≤ (200 / 187 : ℚ) := by
    set qq := q ^ n.factorization q
    have hqq_ge : 11 ≤ qq := by omega
    by_cases hqq11 : qq = 11
    · rw [hqq11]
      refine (inv_ratio_le_of_pow_dvd (by norm_num) (by norm_num) (by decide : 2 ^ 2 ∣ 1 + 11)).trans ?_
      norm_num
    · have hqq17 : 17 ≤ qq := by omega
      have hqq_odd : 2 ∣ 1 + qq := by omega
      refine (inv_ratio_le_of_pow_dvd (k := 1) (by norm_num) (by omega) (by simpa using hqq_odd)).trans ?_
      have hnat : (100 * (qq + 1)) * 187 ≤ 200 * (qq * (100 + 1)) := by omega
      exact nat_ratio_le_ratio (by positivity) (by norm_num) hnat
  have hH_ub : ∏ x ∈ H, M x ≤ 60967 / 50000 := by norm_num [H, M]
  have hq_mul : ((1 : ℚ) + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) ≤
      (200 / 187 : ℚ) * ((1 : ℚ) + (100 : ℚ)⁻¹) ^ ((1 + q ^ n.factorization q).factorization 2) :=
    (div_le_iff₀ (by positivity)).mp hq_ratio
  have hprod_all : (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) ≤
      (200 / 187 : ℚ) * (60967 / 50000) * ((101 / 100 : ℚ) ^ (padicValNat 2 n - 1)) := by
    rw [← prod_erase3_inv_eq h ha5 hv3, ← Finset.mul_prod_erase _ _ hqmem]
    have hsum_eq := val_two_erase3_of_v3_eq_one h ha5 hv3
    rw [← Finset.add_sum_erase _ _ hqmem] at hsum_eq
    have hr_eq : (1 : ℚ) + (100 : ℚ)⁻¹ = 101 / 100 := by norm_num
    have hmul := mul_le_mul hq_mul (hprod_rest.trans (mul_le_mul_of_nonneg_right hH_ub (by positivity)))
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    rw [hr_eq] at hmul
    have hpow_merge :
        ((200 / 187 : ℚ) * (101 / 100) ^ (1 + q ^ n.factorization q).factorization 2) *
          ((60967 / 50000) * (101 / 100) ^
            ∑ p ∈ ((n.primeFactors.erase 2).erase 3).erase q, (1 + p ^ n.factorization p).factorization 2) =
        (200 / 187 : ℚ) * (60967 / 50000) * (101 / 100) ^ (padicValNat 2 n - 1) := by
      rw [← hsum_eq, pow_add]; ring
    linarith
  have ha8 : 8 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := hdiv4; omega
  by_contra hlt
  push Not at hlt
  have ha12 : padicValNat 2 n ≤ 12 := by obtain ⟨k, hk⟩ := hdiv4; omega
  have hlhs : (384 / 257 : ℚ) ≤
      (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
    have hm := two_pow_div_mono ha8
    have h384 : (3 / 2 : ℚ) * ((2 : ℚ) ^ 8 / ((2 : ℚ) ^ 8 + 1)) = 384 / 257 := by norm_num
    linarith [show (3 * (2 : ℚ) ^ padicValNat 2 n) / (2 * ((2 : ℚ) ^ padicValNat 2 n + 1)) =
      (3 / 2 : ℚ) * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by field_simp]
  have hpow11 : (101 / 100 : ℚ) ^ (padicValNat 2 n - 1) ≤ (101 / 100 : ℚ) ^ 11 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hs11 : (101 / 100 : ℚ) ^ 11 ≤ 111567 / 100000 := by norm_num
  have h1 := hlhs.trans hprod_all
  have h2 := hpow11.trans hs11
  nlinarith

private lemma branch3_a_ge_40 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ padicValNat 2 n) (hv3 : 3 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n)
    (hmod10 : ∀ p ∈ n.primeFactors.erase 2,
      p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) :
    40 ≤ padicValNat 2 n := by
  let H0 : Finset ℕ := {7, 11, 13, 17, 23, 31, 37, 41}
  let H1s : Finset ℕ := {43, 47, 53, 61, 67, 73, 83, 97}
  let H2s : Finset ℕ := {101, 113, 137, 157, 173, 181, 193, 197}
  let H : Finset ℕ := (H0 ∪ H1s) ∪ H2s
  let M : ℕ → ℚ := fun x =>
    let ke := if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
      else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0
    ((200 * (x + 1) : ℕ) : ℚ) / ((x * (200 + ke) : ℕ) : ℚ)
  have hdec1 : ∀ k ∈ Finset.range 20, ∀ r ∈ ([1, 3, 7] : List ℕ),
      let x := 10 * k + r
      7 ≤ x → x < 200 → x ∉ H →
      (∃ d ∈ ([3, 7, 11, 13] : List ℕ), d ∣ x ∧ d < x) ∨
      200 ≤ (if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0) * x := by
    decide
  have hdec2 : ∀ x ∈ ([7, 11, 13] : List ℕ), ∀ e ∈ ([2] : List ℕ),
      x ^ e < 200 → (x ^ e % 10 = 1 ∨ x ^ e % 10 = 3 ∨ x ^ e % 10 = 7) →
      (x ∈ H ∧
        (let kx := if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
           else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0
         let ke := if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
           else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0
         (200 * (x ^ e + 1)) * (x * (200 + ke)) ≤ (200 * (x + 1)) * (x ^ e * (200 + kx)))) ∨
      200 ≤ (if 64 ∣ 1 + x ^ e then 6 else if 32 ∣ 1 + x ^ e then 5 else if 16 ∣ 1 + x ^ e then 4
        else if 8 ∣ 1 + x ^ e then 3 else if 4 ∣ 1 + x ^ e then 2 else if 2 ∣ 1 + x ^ e then 1 else 0) * x ^ e := by
    decide
  have hM1_nat : ∀ x ∈ H,
      let ke := if 64 ∣ 1 + x then 6 else if 32 ∣ 1 + x then 5 else if 16 ∣ 1 + x then 4
        else if 8 ∣ 1 + x then 3 else if 4 ∣ 1 + x then 2 else if 2 ∣ 1 + x then 1 else 0
      0 < x ∧ x * (200 + ke) ≤ 200 * (x + 1) := by decide
  have hM1 : ∀ x ∈ H, 1 ≤ M x := by
    intro x hx
    obtain ⟨hx0, hle⟩ := hM1_nat x hx
    dsimp only [M]
    rw [one_le_div (by positivity)]
    exact_mod_cast hle
  have hprod_rest : ∏ p ∈ (n.primeFactors.erase 2).erase 3,
        ((1 : ℚ) + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) ≤
      (∏ x ∈ H, M x) *
        ((1 : ℚ) + (200 : ℚ)⁻¹) ^
          (∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2) := by
    refine prod_le_of_lp_cap (by norm_num) (fun _ _ => by positivity) hM1 ?_
    intro p hp
    obtain ⟨hp3, hp2m⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp2m
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hpm).2.2
    have he_pos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
    have hp7 : 7 ≤ p := seven_le_of_not_dvd_35 hp3 h5 hp2m
    have hmod := hmod10 p hp2m
    set e := n.factorization p
    set q := p ^ e
    have hq_pos : 0 < q := pow_pos hpp.pos e
    have hq_odd : 2 ∣ 1 + q := by
      have : Odd q := (hpp.odd_of_ne_two hp2).pow
      rw [add_comm, ← even_iff_two_dvd]
      exact this.add_one
    have hone_le_rhs : (1 : ℚ) ≤ if p ∈ H then M p else 1 := by
      split_ifs with hpH
      · exact hM1 p hpH
      · exact le_rfl
    by_cases hqC : 200 ≤ q
    · exact (inv_ratio_le_one_of_mul_ge (C := 200) (k := 1) (by norm_num) hq_pos (by simpa using hq_odd) (by omega)).trans hone_le_rhs
    · push Not at hqC
      by_cases he1 : e = 1
      · have hqp : q = p := by simp [q, he1]
        rw [hqp] at hmod hqC hq_pos ⊢
        by_cases hpH : p ∈ H
        · rw [if_pos hpH]
          exact inv_ratio_le_of_pow_dvd (by norm_num) hq_pos (pow_two_k2_dvd (1 + p))
        · rw [if_neg hpH]
          have hp200 : p < 200 := by simpa [hqp] using hqC
          have hk_mem : p / 10 ∈ Finset.range 20 := Finset.mem_range.mpr (by omega)
          have hr_mem : p % 10 ∈ ([1, 3, 7] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact hmod
          have hp_eq : 10 * (p / 10) + p % 10 = p := Nat.div_add_mod p 10
          have hres := hdec1 (p / 10) hk_mem (p % 10) hr_mem
          dsimp only at hres
          rw [hp_eq] at hres
          rcases hres hp7 hp200 hpH with ⟨d, hdmem, hddvd, hdlt⟩ | hge
          · exfalso
            have hd1 : 1 < d := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
              rcases hdmem with rfl | rfl | rfl | rfl <;> omega
            exact prime_not_dvd_lt hpp hd1 hdlt hddvd
          · exact inv_ratio_le_one_of_mul_ge (by norm_num) hq_pos (pow_two_k2_dvd (1 + p)) hge
      · have he2 : 2 ≤ e := by omega
        have hp2lt : p ^ 2 < 200 := lt_of_le_of_lt (Nat.pow_le_pow_right hpp.pos he2) hqC
        have hp_lt15 : p < 15 := by nlinarith
        have hp_mem : p ∈ ([7, 11, 13] : List ℕ) := by
          have := prime_mem_lt32 hpp hp7 (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          omega
        have he_eq2 : e = 2 := by
          by_contra hne
          have hge3 : 3 ≤ e := by omega
          have : 7 ^ 3 ≤ p ^ e := (Nat.pow_le_pow_left hp7 3).trans (Nat.pow_le_pow_right (by omega) hge3)
          omega
        have he_mem : e ∈ ([2] : List ℕ) := by simp [he_eq2]
        rcases hdec2 p hp_mem e he_mem hqC hmod with ⟨hpH, hnat⟩ | hge
        · rw [if_pos hpH]
          refine (inv_ratio_le_of_pow_dvd (by norm_num) hq_pos (pow_two_k2_dvd (1 + q))).trans ?_
          exact nat_ratio_le_ratio (by positivity) (by positivity) hnat
        · exact (inv_ratio_le_one_of_mul_ge (by norm_num) hq_pos (pow_two_k2_dvd (1 + q)) hge).trans hone_le_rhs
  have hf3_ratio : ((1 : ℚ) + ((3 ^ n.factorization 3 : ℕ) : ℚ)⁻¹) /
      ((1 : ℚ) + (200 : ℚ)⁻¹) ^ ((1 + 3 ^ n.factorization 3).factorization 2) ≤ (2800 / 2727 : ℚ) := by
    by_cases hv3_eq : n.factorization 3 = 3
    · rw [hv3_eq]
      refine (inv_ratio_le_of_pow_dvd (by norm_num) (by norm_num) (by decide : 2 ^ 2 ∣ 1 + 3 ^ 3)).trans ?_
      norm_num
    · have hv3_4 : 4 ≤ n.factorization 3 := by omega
      have h81 : 81 ≤ 3 ^ n.factorization 3 := by
        calc (81 : ℕ) = 3 ^ 4 := by norm_num
          _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) hv3_4
      have hodd3 : 2 ∣ 1 + 3 ^ n.factorization 3 := by
        have : Odd (3 ^ n.factorization 3) := (by decide : Odd 3).pow
        rw [add_comm, ← even_iff_two_dvd]
        exact this.add_one
      refine (inv_ratio_le_of_pow_dvd (k := 1) (by norm_num) (by positivity) (by simpa using hodd3)).trans ?_
      have hnat : (200 * (3 ^ n.factorization 3 + 1)) * 2727 ≤
          2800 * (3 ^ n.factorization 3 * (200 + 1)) := by omega
      exact nat_ratio_le_ratio (by positivity) (by norm_num) hnat
  have hH0 : ∏ x ∈ H0, M x ≤ 14807 / 10000 := by norm_num [H0, M]
  have hH1 : ∏ x ∈ H1s, M x ≤ 106189 / 100000 := by norm_num [H1s, M]
  have hH2 : ∏ x ∈ H2s, M x ≤ 101399 / 100000 := by norm_num [H2s, M]
  have hdisj01 : Disjoint H0 H1s := by decide
  have hdisj012 : Disjoint (H0 ∪ H1s) H2s := by decide
  have hH_ub : ∏ x ∈ H, M x ≤ (14807 / 10000 : ℚ) * (106189 / 100000) * (101399 / 100000) := by
    dsimp only [H]
    rw [Finset.prod_union hdisj012, Finset.prod_union hdisj01]
    have hp1 : 0 ≤ ∏ x ∈ H1s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    have hp2 : 0 ≤ ∏ x ∈ H2s, M x := Finset.prod_nonneg (fun _ _ => by dsimp [M]; positivity)
    have h01 := mul_le_mul hH0 hH1 hp1 (by norm_num)
    exact mul_le_mul h01 hH2 hp2 (by norm_num)
  have hp3 : Nat.Prime 3 := by decide
  have h3dvd : 3 ∣ n := (hp3.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3dvd, h.2.ne'⟩⟩
  have h3_mul : ((1 : ℚ) + ((3 ^ n.factorization 3 : ℕ) : ℚ)⁻¹) ≤
      (2800 / 2727 : ℚ) * ((1 : ℚ) + (200 : ℚ)⁻¹) ^ ((1 + 3 ^ n.factorization 3).factorization 2) :=
    (div_le_iff₀ (by positivity)).mp hf3_ratio
  have hprod_all : (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) ≤
      (2800 / 2727 : ℚ) * ((14807 / 10000) * (106189 / 100000) * (101399 / 100000)) *
        ((201 / 200 : ℚ) ^ (padicValNat 2 n + 1)) := by
    rw [← prod_odd_inv_eq h ha5, ← Finset.mul_prod_erase _ _ h3mem]
    have hsum_eq := val_two_balance h ha5
    rw [← Finset.add_sum_erase _ _ h3mem] at hsum_eq
    have hr_eq : (1 : ℚ) + (200 : ℚ)⁻¹ = 201 / 200 := by norm_num
    have hmul := mul_le_mul h3_mul (hprod_rest.trans (mul_le_mul_of_nonneg_right hH_ub (by positivity)))
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    rw [hr_eq] at hmul
    have hpow_merge :
        ((2800 / 2727 : ℚ) * (201 / 200) ^ (1 + 3 ^ n.factorization 3).factorization 2) *
          (((14807 / 10000) * (106189 / 100000) * (101399 / 100000)) * (201 / 200) ^
            ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 2) =
        (2800 / 2727 : ℚ) * ((14807 / 10000) * (106189 / 100000) * (101399 / 100000)) *
          (201 / 200) ^ (padicValNat 2 n + 1) := by
      rw [← hsum_eq, pow_add]; ring
    linarith
  have ha15 : 15 ≤ padicValNat 2 n := by
    by_contra hlt
    push Not at hlt
    have hlhs : (64 / 33 : ℚ) ≤ (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
      have hm := two_pow_div_mono ha5
      have h64 : (2 : ℚ) * ((2 : ℚ) ^ 5 / ((2 : ℚ) ^ 5 + 1)) = 64 / 33 := by norm_num
      linarith [show (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) =
        2 * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by ring]
    have hpow33 : (201 / 200 : ℚ) ^ (padicValNat 2 n + 1) ≤ (201 / 200 : ℚ) ^ 33 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have ht11 : (201 / 200 : ℚ) ^ 11 ≤ 2641 / 2500 := by norm_num
    have ht33 : (201 / 200 : ℚ) ^ 33 ≤ 117893 / 100000 := by
      have : ((201 / 200 : ℚ) ^ 11) ^ 3 ≤ (2641 / 2500 : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht11 3
      have h3p : (2641 / 2500 : ℚ) ^ 3 ≤ 117893 / 100000 := by norm_num
      simpa [← pow_mul] using this.trans h3p
    have h1 := hlhs.trans hprod_all
    have h2 := hpow33.trans ht33
    nlinarith
  by_contra hlt
  push Not at hlt
  have hlhs : (65536 / 32769 : ℚ) ≤ (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
    have hm := two_pow_div_mono ha15
    have h65 : (2 : ℚ) * ((2 : ℚ) ^ 15 / ((2 : ℚ) ^ 15 + 1)) = 65536 / 32769 := by norm_num
    linarith [show (2 * (2 : ℚ) ^ padicValNat 2 n) / ((2 : ℚ) ^ padicValNat 2 n + 1) =
      2 * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) by ring]
  have hpow40 : (201 / 200 : ℚ) ^ (padicValNat 2 n + 1) ≤ (201 / 200 : ℚ) ^ 40 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have ht10 : (201 / 200 : ℚ) ^ 10 ≤ 21023 / 20000 := by norm_num
  have ht40 : (201 / 200 : ℚ) ^ 40 ≤ 24417 / 20000 := by
    have : ((201 / 200 : ℚ) ^ 10) ^ 4 ≤ (21023 / 20000 : ℚ) ^ 4 := pow_le_pow_left₀ (by norm_num) ht10 4
    have h4p : (21023 / 20000 : ℚ) ^ 4 ≤ 24417 / 20000 := by norm_num
    simpa [← pow_mul] using this.trans h4p
  have h1 := hlhs.trans hprod_all
  have h2 := hpow40.trans ht40
  nlinarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  obtain ⟨A₄, hA₄⟩ := h4
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn ha5 h5 hmod4 hmod10
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hbal2 := val_two_balance hn ha5
  by_cases h3dvd : 3 ∣ n
  · have hv3_pos : 1 ≤ n.factorization 3 := hp3.factorization_pos_of_dvd hn0 h3dvd
    have h3mem : 3 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3dvd, hn0⟩⟩
    have hv3_mod4 : n.factorization 3 % 4 ≠ 2 := by
      intro h2m
      have h9 := three_pow_mod_ten_eq_nine h2m
      rcases hmod10 3 h3mem with h | h | h <;> omega
    have hbal3 := val_three_balance hn ha5 h3dvd
    by_cases hv3_eq1 : n.factorization 3 = 1
    · have hbal2_e3 := val_two_erase3_of_v3_eq_one hn ha5 hv3_eq1
      by_cases hodd : padicValNat 2 n % 2 = 1
      · have h3_2a : 1 ≤ (1 + 2 ^ padicValNat 2 n).factorization 3 :=
          hp3.factorization_pos_of_dvd (by positivity) (three_dvd_one_add_two_pow_odd hodd)
        have h2a_eq1 : (1 + 2 ^ padicValNat 2 n).factorization 3 = 1 := by omega
        have hsum0 : ∑ p ∈ (n.primeFactors.erase 2).erase 3,
            (1 + p ^ n.factorization p).factorization 3 = 0 := by omega
        have hmod6 : padicValNat 2 n % 6 ≠ 3 := by
          intro h6
          have h9dvd := nine_dvd_one_add_two_pow_mod6 h6
          have h2le : 2 ≤ (1 + 2 ^ padicValNat 2 n).factorization 3 :=
            (hp3.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using h9dvd)
          omega
        have hmod30 : ∀ p ∈ (n.primeFactors.erase 2).erase 3,
            p ^ n.factorization p % 30 = 1 ∨
              p ^ n.factorization p % 30 = 7 ∨
              p ^ n.factorization p % 30 = 13 := by
          intro p hp
          obtain ⟨hp3', hp2m⟩ := Finset.mem_erase.mp hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp2m)
          have hf0 : (1 + p ^ n.factorization p).factorization 3 = 0 :=
            (Finset.sum_eq_zero_iff.mp hsum0) p hp
          have hndvd1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd => by
            have := hp3.factorization_pos_of_dvd (by positivity) hd; omega
          have hndvd0 : ¬ 3 ∣ p ^ n.factorization p := fun hd =>
            hp3' ((hpp.dvd_iff_eq hp3.ne_one).mp (hp3.dvd_of_dvd_pow hd))
          have h10 := hmod10 p hp2m
          have hm3_0 : p ^ n.factorization p % 3 ≠ 0 := fun h0 => hndvd0 (Nat.dvd_of_mod_eq_zero h0)
          have hm3_2 : p ^ n.factorization p % 3 ≠ 2 := fun h2' =>
            hndvd1 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2']))
          have hm3_1 : p ^ n.factorization p % 3 = 1 := by omega
          rcases h10 with h10 | h10 | h10 <;> omega
        have ha35 := branch2a_a_ge_35 hn ha5 hv3_eq1 h5 hodd hmod6 hmod30
        exact ((hA₂ n hn hv3_eq1 h5 hodd hmod6 ha35 hmod30 hbal2_e3).trans
          (le_max_right A₁ A₂)).trans (le_max_left _ _)
      · have heven : padicValNat 2 n % 2 = 0 := by omega
        have hdiv4 : 4 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero (by omega)
        have hf2a0 : (1 + 2 ^ padicValNat 2 n).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_one_add_two_pow_even heven)
        have hsum1 : ∑ p ∈ (n.primeFactors.erase 2).erase 3,
            (1 + p ^ n.factorization p).factorization 3 = 1 := by omega
        obtain ⟨q, hqmem, hqf1, hqrest⟩ := unique_of_sum_eq_one hsum1
        have hqmod : q ^ n.factorization q % 30 = 11 ∨
            q ^ n.factorization q % 30 = 17 ∨
            q ^ n.factorization q % 30 = 23 := by
          obtain ⟨hq3', hq2m⟩ := Finset.mem_erase.mp hqmem
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq2m)
          have hdvd1 : 3 ∣ 1 + q ^ n.factorization q :=
            (hp3.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
          have hm3_2 : q ^ n.factorization q % 3 = 2 := by
            have := Nat.mod_eq_zero_of_dvd hdvd1
            omega
          rcases hmod10 q hq2m with h10 | h10 | h10 <;> omega
        have hmod30 : ∀ p ∈ ((n.primeFactors.erase 2).erase 3).erase q,
            p ^ n.factorization p % 30 = 1 ∨
              p ^ n.factorization p % 30 = 7 ∨
              p ^ n.factorization p % 30 = 13 := by
          intro p hp
          have hp3m := Finset.mem_of_mem_erase hp
          obtain ⟨hp3', hp2m⟩ := Finset.mem_erase.mp hp3m
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp2m)
          have hf0 := hqrest p hp
          have hndvd1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd => by
            have := hp3.factorization_pos_of_dvd (by positivity) hd; omega
          have hndvd0 : ¬ 3 ∣ p ^ n.factorization p := fun hd =>
            hp3' ((hpp.dvd_iff_eq hp3.ne_one).mp (hp3.dvd_of_dvd_pow hd))
          have hm3_0 : p ^ n.factorization p % 3 ≠ 0 := fun h0 => hndvd0 (Nat.dvd_of_mod_eq_zero h0)
          have hm3_2 : p ^ n.factorization p % 3 ≠ 2 := fun h2' =>
            hndvd1 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2']))
          have hm3_1 : p ^ n.factorization p % 3 = 1 := by omega
          rcases hmod10 p hp2m with h10 | h10 | h10 <;> omega
        have ha16 := branch2b_a_ge_16 hn ha5 hv3_eq1 h5 hdiv4 hqmem hqmod hmod30
        exact ((hA₃ n hn hv3_eq1 h5 hdiv4 ha16 ⟨q, hqmem, hqf1, hqmod, hmod30⟩ hbal2_e3).trans
          (le_max_left A₃ A₄)).trans (le_max_right _ _)
    · have hv3_ge3 : 3 ≤ n.factorization 3 := by omega
      have ha40 := branch3_a_ge_40 hn ha5 hv3_ge3 h5 hmod10
      exact ((hA₄ n hn hv3_ge3 h5 hv3_mod4 hmod4 ha40 hbal3 hbal2 hmod10).trans
        (le_max_right A₃ A₄)).trans (le_max_right _ _)
  · have hprod := prod_eq_two_mul hn
    have hnot_factor_dvd : ∀ r ∈ n.primeFactors, ¬ 3 ∣ 1 + r ^ n.factorization r := by
      intro r hr hd3
      have hd_2n : 3 ∣ 2 * n := hd3.trans (hprod ▸ Finset.dvd_prod_of_mem _ hr)
      rcases hp3.dvd_mul.mp hd_2n with h32 | h3n
      · exact absurd h32 (by decide)
      · exact h3dvd h3n
    have hdiv4 : 4 ∣ padicValNat 2 n := by
      have h2mem := two_mem_primeFactors hn ha5
      have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
      have heven : padicValNat 2 n % 2 = 0 := by
        by_contra hne
        have hodd : padicValNat 2 n % 2 = 1 := by omega
        have hd := three_dvd_one_add_two_pow_odd hodd
        rw [← hf2] at hd
        exact hnot_factor_dvd 2 h2mem hd
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hmod30 : ∀ p ∈ n.primeFactors.erase 2,
        p ^ n.factorization p % 30 = 1 ∨
          p ^ n.factorization p % 30 = 7 ∨
          p ^ n.factorization p % 30 = 13 := by
      intro p hp
      obtain ⟨_, hpm⟩ := Finset.mem_erase.mp hp
      have hndvd1 := hnot_factor_dvd p hpm
      have hndvd0 : ¬ 3 ∣ p ^ n.factorization p := fun hd =>
        h3dvd ((hp3.dvd_of_dvd_pow hd).trans (Nat.dvd_of_mem_primeFactors hpm))
      have hm3_0 : p ^ n.factorization p % 3 ≠ 0 := fun h0 => hndvd0 (Nat.dvd_of_mod_eq_zero h0)
      have hm3_2 : p ^ n.factorization p % 3 ≠ 2 := fun h2' =>
        hndvd1 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2']))
      have hm3_1 : p ^ n.factorization p % 3 = 1 := by omega
      rcases hmod10 p hp with h10 | h10 | h10 <;> omega
    have ha300 := branch1_a_ge_300 hn ha5 h3dvd h5 hdiv4 hmod30
    exact ((hA₁ n hn h3dvd h5 hdiv4 ha300 hmod30 hbal2).trans
      (le_max_left A₁ A₂)).trans (le_max_left _ _)

end Proof

end OMA.R_Erdos1052_erdos_1052_R10_H2_R4_H3_R1
