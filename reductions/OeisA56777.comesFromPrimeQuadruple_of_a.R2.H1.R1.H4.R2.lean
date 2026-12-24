import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R2 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4

/-!
# Elimination of prime powers, base `p = 3`, `7 * q^b`, common factor `3`, and `q ≥ p^2` in `p * q^b`

In `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4`, we eliminate:
1. The prime-power branch `n + 12 = p ^ e` (`e ≥ 5`) via the product defect `n^2 - σ(n) φ(n)`.
2. All `p = 3` candidates `n + 12 = 3 ^ a * q ^ b`:
   - `a ≥ 2` (`9 ∣ n + 12`) forces `3 ∥ n`, giving `n^2 - σ(n) φ(n) ≥ n^2 / 9`, which exceeds
     `(25 / 441) * m^2 + 5 * m` for all `m ≥ 189`.
   - `a = 1` (`3 * q^b`, `b ≥ 3`): cototient matching forces all prime factors `r ≠ 3` of `n`
     to satisfy `q + 2 ≤ r`; `9 ∣ n` is eliminated via `σ + φ - 2id`, and `3 ∥ n` (`n = 3u`)
     is eliminated via `u^2 - σ(u) φ(u) < 2u`.
3. Common factor `3 ∣ n` whenever `7 ≤ p < q`.
4. The branch `n + 12 = 7 * q^b` (`b ≥ 3`), and the range `p^2 ≤ q` in `n + 12 = p * q^b`
   (`11 ≤ p < q`, `3 ≤ b`), via Bernoulli's bound on `σ(n) φ(n) / n^2` vs `φ(n) / n`.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction OeisA56777

/-- The shape `p * q^b` (`11 ≤ p < q < p^2`, `3 ≤ b`, `¬ 3 ∣ n`). -/
def H1 : Prop :=
  ∀ n p q b : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    ¬ 3 ∣ n →
    p.Prime → q.Prime → 11 ≤ p → p < q → q < p ^ 2 → p % 4 = 3 → q % 4 = 3 → 3 ≤ b →
    n + 12 = p * q ^ b →
    False

/-- The shape `p^a * q` (`7 ≤ p < q`, `3 ≤ a`, `¬ 3 ∣ n`). -/
def H2 : Prop :=
  ∀ n p q a : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    ¬ 3 ∣ n →
    p.Prime → q.Prime → 7 ≤ p → p < q → p % 4 = 3 → q % 4 = 3 → 3 ≤ a →
    n + 12 = p ^ a * q →
    False

/-- The shape `p^a * q^b` with both exponents at least two (`7 ≤ p < q`, `¬ 3 ∣ n`). -/
def H3 : Prop :=
  ∀ n p q a b : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    4 ≤ n.primeFactorsList.length →
    (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n + 12).primeFactorsList.length) →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun r => Odd (n.factorization r)).card →
    ¬ 3 ∣ n →
    p.Prime → q.Prime → 7 ≤ p → p < q → p % 4 = 3 → q % 4 = 3 → 2 ≤ a → 2 ≤ b →
    n + 12 = p ^ a * q ^ b →
    False

section Helpers

private lemma sigma_prime_pow_geom {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ ^ (b + 1)) * (ℓ - 1) + 1 = ℓ ^ (b + 2) := by
  rw [sigma_one_apply_prime_pow hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hℓ.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  exact geom_sum_mul_add m (b + 1 + 1)

private lemma sigma_totient_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient + ℓ ^ b = ℓ ^ (2 * b + 2) := by
  have hg := sigma_prime_pow_geom hℓ b
  rw [Nat.totient_prime_pow hℓ (show 0 < b + 1 by omega), Nat.add_sub_cancel]
  calc σ 1 (ℓ ^ (b + 1)) * (ℓ ^ b * (ℓ - 1)) + ℓ ^ b
      = ℓ ^ b * (σ 1 (ℓ ^ (b + 1)) * (ℓ - 1) + 1) := by ring
    _ = ℓ ^ b * ℓ ^ (b + 2) := by rw [hg]
    _ = ℓ ^ (2 * b + 2) := by ring

private lemma sigma_totient_le_sq (n : ℕ) : σ 1 n * n.totient ≤ n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    have h := sigma_totient_prime_pow hp b
    have h2 : (p ^ (b + 1)) ^ 2 = p ^ (2 * b + 2) := by ring
    omega
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    calc σ 1 a * σ 1 b * (a.totient * b.totient)
        = (σ 1 a * a.totient) * (σ 1 b * b.totient) := by ring
      _ ≤ a ^ 2 * b ^ 2 := Nat.mul_le_mul iha ihb
      _ = (a * b) ^ 2 := by ring

private lemma deficit_nat {n ℓ : ℕ} (hn : n ≠ 0) (hℓ : ℓ.Prime) (hd : ℓ ∣ n) :
    ∃ b : ℕ, ℓ ^ (b + 1) ∣ n ∧ ¬ ℓ ^ (b + 2) ∣ n ∧
      ℓ ^ (b + 2) * (σ 1 n * n.totient) ≤ (ℓ ^ (b + 2) - 1) * n ^ 2 := by
  have ha : 0 < n.factorization ℓ := hℓ.factorization_pos_of_dvd hn hd
  obtain ⟨b, hb⟩ : ∃ b, n.factorization ℓ = b + 1 := ⟨n.factorization ℓ - 1, by omega⟩
  have hnk : ℓ ^ (b + 1) * ordCompl[ℓ] n = n := by
    rw [← hb]; exact Nat.ordProj_mul_ordCompl_eq_self n ℓ
  have hndvd : ¬ ℓ ^ (b + 2) ∣ n := by
    intro h
    have hle := (hℓ.pow_dvd_iff_le_factorization hn).mp h
    omega
  have hcop : Nat.Coprime (ℓ ^ (b + 1)) (ordCompl[ℓ] n) :=
    (Nat.coprime_ordCompl hℓ hn).pow_left (b + 1)
  refine ⟨b, Dvd.intro _ hnk, hndvd, ?_⟩
  set k := ordCompl[ℓ] n
  have hmul : σ 1 n * n.totient =
      (σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient) * (σ 1 k * k.totient) := by
    rw [← hnk, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]; ring
  have hpp := sigma_totient_prime_pow hℓ b
  have hk2 := sigma_totient_le_sq k
  have hpp' : ℓ ^ (b + 2) * (σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient) =
      (ℓ ^ (b + 2) - 1) * (ℓ ^ (b + 1)) ^ 2 := by
    have h1 : 1 ≤ ℓ ^ (b + 2) := Nat.one_le_pow _ _ hℓ.pos
    zify [h1]
    have hpz : (σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient : ℤ) =
        (ℓ : ℤ) ^ (2 * b + 2) - (ℓ : ℤ) ^ b := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hpp
      push_cast at this
      linarith
    rw [hpz]
    ring
  rw [hmul]
  calc ℓ ^ (b + 2) * ((σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient) * (σ 1 k * k.totient))
      = (ℓ ^ (b + 2) * (σ 1 (ℓ ^ (b + 1)) * (ℓ ^ (b + 1)).totient)) * (σ 1 k * k.totient) := by ring
    _ = ((ℓ ^ (b + 2) - 1) * (ℓ ^ (b + 1)) ^ 2) * (σ 1 k * k.totient) := by rw [hpp']
    _ ≤ ((ℓ ^ (b + 2) - 1) * (ℓ ^ (b + 1)) ^ 2) * k ^ 2 := Nat.mul_le_mul_left _ hk2
    _ = (ℓ ^ (b + 2) - 1) * n ^ 2 := by rw [← hnk]; ring

private lemma two_primes_defect {n ℓ₁ ℓ₂ : ℕ} (hn : n ≠ 0) (h1 : ℓ₁.Prime) (h2 : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) (hd1 : ℓ₁ ∣ n) (hd2 : ℓ₂ ∣ n) :
    σ 1 n * n.totient + n ≤ n ^ 2 := by
  obtain ⟨b₁, hdv1, _, hdef1⟩ := deficit_nat hn h1 hd1
  obtain ⟨b₂, hdv2, _, hdef2⟩ := deficit_nat hn h2 hd2
  have hcop : Nat.Coprime (ℓ₁ ^ (b₁ + 1)) (ℓ₂ ^ (b₂ + 1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h1 h2).mpr hne)
  have hle : ℓ₁ ^ (b₁ + 1) * ℓ₂ ^ (b₂ + 1) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hcop.mul_dvd_of_dvd_of_dvd hdv1 hdv2)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((σ 1 n * n.totient : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n : ℤ) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℤ, L = (ℓ₁ : ℤ) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ℤ, L = (ℓ₂ : ℤ) := ⟨_, rfl⟩
  have hQ' : Q = ((σ 1 n : ℕ) : ℤ) * ((n.totient : ℕ) : ℤ) := by rw [hQ]; push_cast; rfl
  have hN2 : N ^ 2 = (n : ℤ) ^ 2 := by rw [hN]
  have hdef1z : L₁ ^ (b₁ + 2) * Q ≤ (L₁ ^ (b₁ + 2) - 1) * N ^ 2 := by
    have h1pow : 1 ≤ ℓ₁ ^ (b₁ + 2) := Nat.one_le_pow _ _ h1.pos
    have hz : ((ℓ₁ ^ (b₁ + 2) : ℕ) : ℤ) * ((σ 1 n * n.totient : ℕ) : ℤ) ≤
        (((ℓ₁ ^ (b₁ + 2) - 1 : ℕ) : ℤ)) * ((n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hdef1
    push_cast [h1pow] at hz
    rw [← hQ', ← hN2, ← hL₁] at hz; exact hz
  have hdef2z : L₂ ^ (b₂ + 2) * Q ≤ (L₂ ^ (b₂ + 2) - 1) * N ^ 2 := by
    have h2pow : 1 ≤ ℓ₂ ^ (b₂ + 2) := Nat.one_le_pow _ _ h2.pos
    have hz : ((ℓ₂ ^ (b₂ + 2) : ℕ) : ℤ) * ((σ 1 n * n.totient : ℕ) : ℤ) ≤
        (((ℓ₂ ^ (b₂ + 2) - 1 : ℕ) : ℤ)) * ((n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hdef2
    push_cast [h2pow] at hz
    rw [← hQ', ← hN2, ← hL₂] at hz; exact hz
  have hL₁2 : 2 ≤ L₁ := by rw [hL₁]; exact_mod_cast h1.two_le
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; exact_mod_cast h2.two_le
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Nat.pos_of_ne_zero hn
  have hleZ : L₁ ^ (b₁ + 1) * L₂ ^ (b₂ + 1) ≤ N := by
    rw [hN, hL₁, hL₂]; exact_mod_cast hle
  have hB1 : L₁ ^ (b₁ + 2) ≤ (L₁ ^ (b₁ + 1)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB2 : L₂ ^ (b₂ + 2) ≤ (L₂ ^ (b₂ + 1)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB1pos : 0 < L₁ ^ (b₁ + 2) := by positivity
  have hB2pos : 0 < L₂ ^ (b₂ + 2) := by positivity
  have hA1 : 0 ≤ L₁ ^ (b₁ + 1) := by positivity
  have hA2 : 0 ≤ L₂ ^ (b₂ + 1) := by positivity
  have e1 : N ^ 2 ≤ L₁ ^ (b₁ + 2) * (N ^ 2 - Q) := by linarith
  have e2 : N ^ 2 ≤ L₂ ^ (b₂ + 2) * (N ^ 2 - Q) := by linarith
  have hD : 0 ≤ N ^ 2 - Q := by
    have hsq : ((σ 1 n * n.totient : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast sigma_totient_le_sq n
    push_cast at hsq
    rw [← hQ', ← hN2] at hsq; linarith
  have e3 : N ^ 2 * N ^ 2 ≤ (L₁ ^ (b₁ + 2) * (N ^ 2 - Q)) * (L₂ ^ (b₂ + 2) * (N ^ 2 - Q)) :=
    mul_le_mul e1 e2 (sq_nonneg N) (mul_nonneg hB1pos.le hD)
  have e4 : L₁ ^ (b₁ + 2) * L₂ ^ (b₂ + 2) ≤ (L₁ ^ (b₁ + 1) * L₂ ^ (b₂ + 1)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hB1 hB2 hB2pos.le (sq_nonneg _)
  have e5 : (L₁ ^ (b₁ + 1) * L₂ ^ (b₂ + 1)) ^ 2 ≤ N ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hA1 hA2) hleZ 2
  have e6 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (N ^ 2 - Q) ^ 2 := by
    have h7 : (L₁ ^ (b₁ + 2) * L₂ ^ (b₂ + 2)) * (N ^ 2 - Q) ^ 2 ≤ N ^ 2 * (N ^ 2 - Q) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans e4 e5) (sq_nonneg _)
    nlinarith
  have e7 : N ^ 2 ≤ (N ^ 2 - Q) ^ 2 := le_of_mul_le_mul_left e6 (by positivity)
  have e8 : N ≤ N ^ 2 - Q := by
    by_contra h
    push Not at h
    have := mul_lt_mul'' h h hD hD
    nlinarith
  have hfin : Q + N ≤ N ^ 2 := by linarith
  rw [hQ, hN] at hfin
  exact_mod_cast hfin

private lemma sigma_add_totient_ge (w : ℕ) : 2 * w ≤ σ 1 w + w.totient := by
  by_cases hz : w = 0
  · simp [hz]
  have mem : w ∈ w.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hz⟩
  have a := Finset.sum_erase_add _ (fun d : ℕ => d) mem
  have b := Finset.sum_erase_add _ Nat.totient mem
  have c : ∑ d ∈ w.divisors.erase w, d.totient ≤ ∑ d ∈ w.divisors.erase w, d :=
    Finset.sum_le_sum fun d _ => Nat.totient_le d
  rw [Nat.sum_totient] at b
  rw [sigma_one_apply]
  omega

private lemma sigma_prime_pow_upper {p : ℕ} (hp : p.Prime) (L : ℕ) (hL : L + 1 ≤ p) (e : ℕ) :
    L * σ 1 (p ^ e) ≤ (L + 1) * p ^ e := by
  cases e with
  | zero =>
    simp only [pow_zero, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton, mul_one]
    omega
  | succ k =>
    have ge : p ^ (k + 1) ≤ σ 1 (p ^ (k + 1)) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      omega
    have hg : σ 1 (p ^ (k + 1)) * (p - 1) + 1 = p ^ (k + 2) := sigma_prime_pow_geom hp k
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1] at ge hg hL
    have hpow : (p : ℤ) ^ (k + 2) = (p : ℤ) ^ (k + 1) * (p : ℤ) := by
      have : p ^ (k + 2) = p ^ (k + 1) * p := by rw [pow_succ]
      exact_mod_cast this
    have hge0 : 0 ≤ (σ 1 (p ^ (k + 1)) : ℤ) - (p ^ (k + 1) : ℤ) := by linarith
    have hL_le : (L : ℤ) ≤ (p : ℤ) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hL_le hge0
    have hfin : (L : ℤ) * (σ 1 (p ^ (k + 1)) : ℤ) ≤ ((L : ℤ) + 1) * (p ^ (k + 1) : ℤ) := by
      nlinarith only [hg, hpow, hmul]
    exact_mod_cast hfin

private lemma totient_le_one_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hd
  set a := p ^ n.factorization p
  set k := ordCompl[p] n
  have hnk : a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : a.Coprime k := (Nat.coprime_ordCompl hp hn).pow_left _
  have ha_tot : p * a.totient = (p - 1) * a := by
    dsimp [a]
    rw [Nat.totient_prime_pow hp ha]
    have hpow : p * p ^ (n.factorization p - 1) = p ^ n.factorization p := by
      rw [← _root_.pow_succ', show n.factorization p - 1 + 1 = n.factorization p by omega]
    calc p * (p ^ (n.factorization p - 1) * (p - 1))
        = (p - 1) * (p * p ^ (n.factorization p - 1)) := by ring
      _ = (p - 1) * p ^ n.factorization p := by rw [hpow]
  have hk_le : k.totient ≤ k := k.totient_le
  rw [← hnk, Nat.totient_mul hcop]
  calc p * (a.totient * k.totient) = (p * a.totient) * k.totient := by ring
    _ = ((p - 1) * a) * k.totient := by rw [ha_tot]
    _ ≤ ((p - 1) * a) * k := Nat.mul_le_mul_left _ hk_le
    _ = (p - 1) * (a * k) := by ring

private lemma totient_le_two_primes {n p₁ p₂ : ℕ} (hn : n ≠ 0) (h1 : p₁.Prime) (h2 : p₂.Prime)
    (hne : p₁ ≠ p₂) (hd1 : p₁ ∣ n) (hd2 : p₂ ∣ n) :
    p₁ * p₂ * n.totient ≤ (p₁ - 1) * (p₂ - 1) * n := by
  have ha1 : 0 < n.factorization p₁ := h1.factorization_pos_of_dvd hn hd1
  set a₁ := p₁ ^ n.factorization p₁
  set k₁ := ordCompl[p₁] n
  have hnk : a₁ * k₁ = n := Nat.ordProj_mul_ordCompl_eq_self n p₁
  have hcop : a₁.Coprime k₁ := (Nat.coprime_ordCompl h1 hn).pow_left _
  have hk1_ne : k₁ ≠ 0 := by intro hz; rw [hz, mul_zero] at hnk; exact hn hnk.symm
  have hp2a1 : p₂.Coprime a₁ := ((Nat.coprime_primes h2 h1).mpr hne.symm).pow_right _
  have hd2k1 : p₂ ∣ k₁ := hp2a1.dvd_of_dvd_mul_left (hnk ▸ hd2)
  have hle1 : p₁ * a₁.totient = (p₁ - 1) * a₁ := by
    dsimp [a₁]
    rw [Nat.totient_prime_pow h1 ha1]
    have hpow : p₁ * p₁ ^ (n.factorization p₁ - 1) = p₁ ^ n.factorization p₁ := by
      rw [← _root_.pow_succ', show n.factorization p₁ - 1 + 1 = n.factorization p₁ by omega]
    calc p₁ * (p₁ ^ (n.factorization p₁ - 1) * (p₁ - 1))
        = (p₁ - 1) * (p₁ * p₁ ^ (n.factorization p₁ - 1)) := by ring
      _ = (p₁ - 1) * p₁ ^ n.factorization p₁ := by rw [hpow]
  have hle2 : p₂ * k₁.totient ≤ (p₂ - 1) * k₁ := totient_le_one_prime hk1_ne h2 hd2k1
  rw [← hnk, Nat.totient_mul hcop]
  calc p₁ * p₂ * (a₁.totient * k₁.totient)
      = (p₁ * a₁.totient) * (p₂ * k₁.totient) := by ring
    _ = ((p₁ - 1) * a₁) * (p₂ * k₁.totient) := by rw [hle1]
    _ ≤ ((p₁ - 1) * a₁) * ((p₂ - 1) * k₁) := Nat.mul_le_mul_left _ hle2
    _ = (p₁ - 1) * (p₂ - 1) * (a₁ * k₁) := by ring

private lemma no_shift_prime_power {n p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 3 ≤ e)
    (hpe : n + 12 = p ^ e) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12) (hn0 : n ≠ 0) {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hd₁ : q₁ ∣ n) (hd₂ : q₂ ∣ n) : False := by
  have key := two_primes_defect hn0 hq₁ hq₂ hne hd₁ hd₂
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 3 := ⟨e - 3, by omega⟩
  rw [hpe] at hφ hσ
  have hF : (p ^ (c + 3)).totient = p ^ (c + 2) * (p - 1) := Nat.totient_prime_pow hp (by omega)
  have hS : σ 1 (p ^ (c + 3)) * (p - 1) + 1 = p ^ (c + 4) := sigma_prime_pow_geom hp (c + 2)
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (p : ℤ) ^ (c + 2) := ⟨_, rfl⟩
  have hP5 : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hX25 : 25 ≤ X := by
    have h1 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (c + 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    have h2 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
    rw [hX]; linarith
  have hSz : ((σ 1 (p ^ (c + 3)) : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ 2 * X - 1 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hS
    push_cast [show 1 ≤ p by omega] at h
    rw [hX]; linear_combination h
  have hnz : (n : ℤ) = (p : ℤ) * X - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hpe
    push_cast at h
    rw [hX]; linear_combination h
  have hσn : ((σ 1 n : ℕ) : ℤ) = ((σ 1 (p ^ (c + 3)) : ℕ) : ℤ) - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hσ
    push_cast at h; linarith
  have hφn : ((n.totient : ℕ) : ℤ) = X * ((p : ℤ) - 1) - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hφ
    rw [hF] at h
    have hz : ((p ^ (c + 2) * (p - 1) : ℕ) : ℤ) = ((n.totient + 12 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast [show 1 ≤ p by omega] at hz
    rw [← hX] at hz
    linarith
  have keyZ : ((σ 1 n : ℕ) : ℤ) * ((n.totient : ℕ) : ℤ) + (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    exact_mod_cast key
  rw [hσn, hφn, hnz] at keyZ
  have hid : ((p : ℤ) - 1) * ((((σ 1 (p ^ (c + 3)) : ℕ) : ℤ) - 12) * (X * ((p : ℤ) - 1) - 12)
      + ((p : ℤ) * X - 12) - ((p : ℤ) * X - 12) ^ 2) =
      X * (p : ℤ) ^ 2 - 2 * X * (p : ℤ) - 11 * X - 12 * (p : ℤ) + 24 := by
    linear_combination (X * ((p : ℤ) - 1) - 12) * hSz
  have hm := mul_le_mul_of_nonneg_left keyZ (show (0 : ℤ) ≤ (p : ℤ) - 1 by linarith)
  have hq : 0 ≤ (X - 25) * ((p : ℤ) ^ 2 - 2 * (p : ℤ) - 11) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

private lemma no_shift_three_power {n e : ℕ} (he : 5 ≤ e) (hpe : n + 12 = 3 ^ e)
    (hφ : (n + 12).totient = n.totient + 12) (hσ : σ 1 (n + 12) = σ 1 n + 12) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 4 := ⟨e - 4, by omega⟩
  have h81 : 81 ≤ 3 ^ (c + 4) :=
    le_trans (by norm_num : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn0 : n ≠ 0 := by omega
  have h3n : 3 ∣ n := by
    have h1 : 3 ∣ n + 12 := by rw [hpe]; exact dvd_pow_self 3 (by omega)
    omega
  have h9n : ¬ 9 ∣ n := by
    intro h
    have h1 : 9 ∣ n + 12 := by rw [hpe]; exact ⟨3 ^ (c + 2), by ring⟩
    omega
  obtain ⟨b, hb, hndvd, hdef⟩ := deficit_nat hn0 Nat.prime_three h3n
  have hb0 : b = 0 := by
    by_contra hb0
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact h9n (dvd_trans ⟨3 ^ b', by ring⟩ hb)
  subst hb0
  rw [hpe] at hφ hσ
  have hF : (3 ^ (c + 4)).totient = 3 ^ (c + 3) * 2 := by
    simpa using Nat.totient_prime_pow Nat.prime_three (show 0 < c + 4 by omega)
  have hS : σ 1 (3 ^ (c + 4)) * 2 + 1 = 3 ^ (c + 5) := by
    simpa using sigma_prime_pow_geom Nat.prime_three (c + 3)
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (3 : ℤ) ^ (c + 3) := ⟨_, rfl⟩
  have hX27 : 27 ≤ X := by
    have h1 : (3 : ℤ) ^ 3 ≤ (3 : ℤ) ^ (c + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hX]; linarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℤ, S = ((σ 1 (3 ^ (c + 4)) : ℕ) : ℤ) := ⟨_, rfl⟩
  have hSz : 2 * S = 9 * X - 1 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hS
    push_cast at h
    rw [hSdef, hX]; linear_combination h
  have hnz : (n : ℤ) = 3 * X - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hpe
    push_cast at h; rw [hX]; linear_combination h
  have hσn : ((σ 1 n : ℕ) : ℤ) = S - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hσ
    push_cast at h; rw [hSdef]; linarith
  have hφn : ((n.totient : ℕ) : ℤ) = 2 * X - 12 := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hφ
    rw [hF] at h
    have hz : ((3 ^ (c + 3) * 2 : ℕ) : ℤ) = ((n.totient + 12 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hz
    rw [← hX] at hz
    linarith
  have hdefZ : 9 * (((σ 1 n : ℕ) : ℤ) * ((n.totient : ℕ) : ℤ)) ≤ 8 * (n : ℤ) ^ 2 := by
    exact_mod_cast hdef
  rw [hσn, hφn, hnz] at hdefZ
  have e2 : 2 * (9 * ((S - 12) * (2 * X - 12))) = 9 * ((9 * X - 25) * (2 * X - 12)) := by
    linear_combination (9 * (2 * X - 12)) * hSz
  have hprod : 0 ≤ (X - 27) * X := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma no_shift_nine_dvd_cand {n q a b : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hab : 4 ≤ a + b)
    (hm : n + 12 = 3 ^ a * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12) : False := by
  set m := n + 12
  have hq3 : q ≠ 3 := by omega
  have hcop : Nat.Coprime (3 ^ a) (q ^ b) :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm).pow a b
  have hm_ge : 189 ≤ m := by
    by_cases ha3 : 3 ≤ a
    · have h1 : 27 ≤ 3 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha3)
      have h2 : 7 ≤ q ^ b := le_trans hq7 (Nat.le_self_pow (by omega) q)
      have h3 := Nat.mul_le_mul h1 h2
      rw [← hm] at h3; omega
    · have hb2 : 2 ≤ b := by omega
      have h1 : 9 ≤ 3 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
      have h2 : 49 ≤ q ^ b := le_trans (by norm_num) (Nat.pow_le_pow_left hq7 2 |>.trans
        (Nat.pow_le_pow_right hq.pos hb2))
      have h3 := Nat.mul_le_mul h1 h2
      rw [← hm] at h3; omega
  have hn0 : n ≠ 0 := by omega
  have h3n : 3 ∣ n := by
    have h3m : 3 ∣ m := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    omega
  have h9n : ¬ 9 ∣ n := by
    intro h
    have h9m : 9 ∣ m := hm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 ha) _
    omega
  obtain ⟨c, hc, _, hdef⟩ := deficit_nat hn0 Nat.prime_three h3n
  have hc0 : c = 0 := by
    by_contra hc0
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    exact h9n (dvd_trans ⟨3 ^ c', by ring⟩ hc)
  subst hc0
  have h9def : 9 * (σ 1 n * n.totient) ≤ 8 * n ^ 2 := by simpa using hdef
  have hsig_phi_pow : ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), 1 ≤ k →
      σ 1 (p ^ k) * (p ^ k).totient + p ^ (k - 1) = (p ^ k) ^ 2 := by
    intro p hp k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa [Nat.add_sub_cancel, show (p ^ (k' + 1)) ^ 2 = p ^ (2 * k' + 2) by ring] using
      sigma_totient_prime_pow hp k'
  have h3sp : 27 * (σ 1 (3 ^ a) * (3 ^ a).totient) ≥ 26 * (3 ^ a) ^ 2 := by
    have heq := hsig_phi_pow 3 Nat.prime_three a (by omega)
    have hpow : 27 * 3 ^ (a - 1) ≤ (3 ^ a) ^ 2 := by
      have h27 : 27 * 3 ^ (a - 1) = 3 ^ (a + 2) := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add, show 3 + (a - 1) = a + 2 by omega]
      rw [h27, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith only [heq, hpow]
  have hqsp : 49 * (σ 1 (q ^ b) * (q ^ b).totient) ≥ 48 * (q ^ b) ^ 2 := by
    have heq := hsig_phi_pow q hq b hb
    have hpow : 49 * q ^ (b - 1) ≤ (q ^ b) ^ 2 := by
      have hq49 : 49 ≤ q ^ 2 := Nat.pow_le_pow_left hq7 2
      have hmul : 49 * q ^ (b - 1) ≤ q ^ 2 * q ^ (b - 1) := Nat.mul_le_mul_right _ hq49
      have hadd : q ^ 2 * q ^ (b - 1) = q ^ (b + 1) := by
        rw [← pow_add, show 2 + (b - 1) = b + 1 by omega]
      have hle : q ^ (b + 1) ≤ (q ^ b) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right hq.pos (by omega)
      omega
    nlinarith only [heq, hpow]
  have hm_sp : 441 * (σ 1 m * m.totient) ≥ 416 * m ^ 2 := by
    have hmul : σ 1 m * m.totient =
        (σ 1 (3 ^ a) * (3 ^ a).totient) * (σ 1 (q ^ b) * (q ^ b).totient) := by
      rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]; ring
    have hprod := Nat.mul_le_mul h3sp hqsp
    have hsq : (3 ^ a) ^ 2 * (q ^ b) ^ 2 = m ^ 2 := by rw [hm]; ring
    have h1323 : 1323 * (σ 1 m * m.totient) ≥ 1248 * m ^ 2 := by
      calc 1248 * m ^ 2 = (26 * (3 ^ a) ^ 2) * (48 * (q ^ b) ^ 2) := by rw [← hsq]; ring
        _ ≤ (27 * (σ 1 (3 ^ a) * (3 ^ a).totient)) * (49 * (σ 1 (q ^ b) * (q ^ b).totient)) := hprod
        _ = 1323 * (σ 1 m * m.totient) := by rw [hmul]; ring
    omega
  have hsig_ub : 4 * σ 1 m ≤ 7 * m := by
    have h1 := sigma_prime_pow_upper Nat.prime_three 2 (by norm_num) a
    have h2 := sigma_prime_pow_upper hq 6 (by omega) b
    have hmul := Nat.mul_le_mul h1 h2
    have h12 : 12 * σ 1 m ≤ 21 * m := by
      calc 12 * σ 1 m = (2 * σ 1 (3 ^ a)) * (6 * σ 1 (q ^ b)) := by
            rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop]; ring
        _ ≤ (3 * 3 ^ a) * (7 * q ^ b) := hmul
        _ = 21 * m := by rw [hm]; ring
    omega
  have hphi_ub : 3 * m.totient ≤ 2 * m := by
    have h1 : 3 * (3 ^ a).totient = 2 * 3 ^ a := by
      rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
      have hpow : 3 * 3 ^ (a - 1) = 3 ^ a := by rw [← _root_.pow_succ', show a - 1 + 1 = a by omega]
      calc 3 * (3 ^ (a - 1) * (3 - 1)) = 2 * (3 * 3 ^ (a - 1)) := by ring
        _ = 2 * 3 ^ a := by rw [hpow]
    have h2 : (q ^ b).totient ≤ q ^ b := Nat.totient_le _
    rw [hm, Nat.totient_mul hcop]
    nlinarith only [h1, h2]
  have hrel : (m : ℤ) ^ 2 - (σ 1 m : ℤ) * (m.totient : ℤ) +
      12 * ((σ 1 m : ℤ) + (m.totient : ℤ) - 2 * m) =
      (n : ℤ) ^ 2 - (σ 1 n : ℤ) * (n.totient : ℤ) := by
    have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
    have hsn : (σ 1 n : ℤ) = (σ 1 m : ℤ) - 12 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hσ; push_cast at this; linarith
    have hpn : (n.totient : ℤ) = (m.totient : ℤ) - 12 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hφ; push_cast at this; linarith
    rw [hnm, hsn, hpn]; ring
  zify at h9def hm_sp hsig_ub hphi_ub hm_ge
  have hcomb : 441 * (n : ℤ) ^ 2 ≤ 225 * (m : ℤ) ^ 2 + 19845 * (m : ℤ) := by nlinarith
  have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
  rw [hnm] at hcomb
  have hquad : 0 ≤ (m : ℤ) * (216 * (m : ℤ) - 30429) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma prime_ge_add_two_of_three_qb {n q b : ℕ} (hno : Odd n) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hb3 : 3 ≤ b) (hm : n + 12 = 3 * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    {r : ℕ} (hr : r ∈ n.primeFactors) (hr3 : r ≠ 3) : q + 2 ≤ r := by
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hn0 : n ≠ 0 := hno.pos.ne'
  have hm_ge : 3 * q ^ 3 ≤ n + 12 := by
    rw [hm]; exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hq.pos hb3)
  have hq3 : q ≠ 3 := by omega
  have hnq : ¬ q ∣ n := by
    intro h
    have hqm : q ∣ n + 12 := hm ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 3
    have hq12 : q ∣ 12 := (Nat.dvd_add_right h).mp hqm
    have hq_le12 : q ≤ 12 := Nat.le_of_dvd (by decide) hq12
    have hq_odd := hq.eq_two_or_odd.resolve_left (by omega)
    have hq_cases : q = 7 ∨ q = 9 ∨ q = 11 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · exact absurd hq12 (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq12 (by decide)
  have hrq : r ≠ q := fun h => hnq (h ▸ hrd)
  have hro : Odd r := hno.of_dvd_nat hrd
  have hqo : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  by_contra hlt
  have hr_le : r + 2 ≤ q := by
    obtain ⟨kr, hkr⟩ := hro
    obtain ⟨kq, hkq⟩ := hqo
    omega
  have h3n : 3 ∣ n := by
    have h3m : 3 ∣ n + 12 := hm ▸ dvd_mul_right 3 (q ^ b)
    omega
  have htot_le := totient_le_two_primes hn0 Nat.prime_three hrp hr3.symm h3n hrd
  have hcop3q : Nat.Coprime 3 (q ^ b) :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm).pow_right b
  set m := n + 12
  have hm_tot : 3 * q * m.totient = 2 * (q - 1) * m := by
    dsimp [m] at hm ⊢
    rw [hm, Nat.totient_mul hcop3q, show Nat.totient 3 = 2 by decide,
      Nat.totient_prime_pow hq (by omega)]
    have hpow : q * q ^ (b - 1) = q ^ b := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
    calc 3 * q * (2 * (q ^ (b - 1) * (q - 1)))
        = 2 * (q - 1) * (3 * (q * q ^ (b - 1))) := by ring
      _ = 2 * (q - 1) * (3 * q ^ b) := by rw [hpow]
  have h3q2 : 3 * q ^ 2 < m := by
    have : 3 * q ^ 2 < 3 * q ^ 3 := by nlinarith [hq7]
    omega
  have hr1 : 1 ≤ r := hrp.pos
  have hq1 : 1 ≤ q := hq.pos
  have htot_z : 3 * (r : ℤ) * (n.totient : ℤ) ≤ 2 * ((r : ℤ) - 1) * (n : ℤ) := by
    have := htot_le
    zify [hr1] at this; linarith
  have hm_tot_z : 3 * (q : ℤ) * ((n.totient : ℤ) + 12) = 2 * ((q : ℤ) - 1) * (m : ℤ) := by
    have hmt : 3 * q * (n.totient + 12) = 2 * (q - 1) * m := by rw [← hφ]; exact hm_tot
    zify [hq1] at hmt; exact hmt
  have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
  zify at hr_le h3q2 hq7
  have hA : 3 * (r : ℤ) * (q : ℤ) * ((n : ℤ) - (n.totient : ℤ)) ≥ (q : ℤ) * ((r : ℤ) + 2) * (n : ℤ) := by
    nlinarith only [htot_z, show (0 : ℤ) ≤ q by linarith]
  have hB : 3 * (r : ℤ) * (q : ℤ) * ((m : ℤ) - ((n.totient : ℤ) + 12)) = (r : ℤ) * ((q : ℤ) + 2) * (m : ℤ) := by
    nlinarith only [hm_tot_z, show (0 : ℤ) ≤ r by linarith]
  have hcmp : (r : ℤ) * ((q : ℤ) + 2) * (m : ℤ) ≥ (q : ℤ) * ((r : ℤ) + 2) * (n : ℤ) := by
    have heq : (m : ℤ) - ((n.totient : ℤ) + 12) = (n : ℤ) - (n.totient : ℤ) := by linarith only [hnm]
    rw [heq] at hB
    linarith only [hA, hB]
  rw [hnm] at hcmp
  have hdiff : 2 * ((q : ℤ) - (r : ℤ)) * (m : ℤ) ≤ 12 * (q : ℤ) * ((r : ℤ) + 2) := by linarith
  have h4m : 4 * (m : ℤ) ≤ 2 * ((q : ℤ) - (r : ℤ)) * (m : ℤ) := by nlinarith only [hr_le, h3q2]
  have h12q2 : 12 * (q : ℤ) * ((r : ℤ) + 2) ≤ 12 * (q : ℤ) ^ 2 := by nlinarith only [hr_le, hq7]
  nlinarith only [hdiff, h4m, h12q2, h3q2]

private lemma no_shift_three_qb {n q b : ℕ} (hno : Odd n) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hb3 : 3 ≤ b) (hm : n + 12 = 3 * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12) (hcard : 3 ≤ n.primeFactors.card)
    (hlen : 4 ≤ n.primeFactorsList.length) : False := by
  set m := n + 12
  have hm_ge : 3 * q ^ 3 ≤ m := hm ▸ Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hq.pos hb3)
  have hq3 : q ≠ 3 := by omega
  have hcop3q : Nat.Coprime 3 (q ^ b) :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm).pow_right b
  have hn0 : n ≠ 0 := hno.pos.ne'
  have h3n : 3 ∣ n := by have h3m : 3 ∣ m := hm ▸ dvd_mul_right 3 (q ^ b); omega
  by_cases h9n : 9 ∣ n
  · have hc2 : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    obtain ⟨c, hc⟩ : ∃ c, n.factorization 3 = c + 2 := ⟨n.factorization 3 - 2, by omega⟩
    set a := 3 ^ (c + 2)
    set u := ordCompl[3] n
    have hau : a * u = n := by simpa [a, u, ← hc] using Nat.ordProj_mul_ordCompl_eq_self n 3
    have hcop : a.Coprime u := by
      simpa [a, u, ← hc] using (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left (n.factorization 3)
    have hA_eq : 3 * (3 ^ (c + 1) * u) = n := by
      calc 3 * (3 ^ (c + 1) * u) = (3 ^ (c + 2)) * u := by rw [pow_succ]; ring
        _ = n := hau
    have h3u_qb : 3 ^ (c + 1) * u + 4 = q ^ b := by omega
    have ha_tot : a.totient = 2 * 3 ^ (c + 1) := by
      dsimp [a]; rw [Nat.totient_prime_pow Nat.prime_three (by omega), show c + 2 - 1 = c + 1 by omega]; ring
    have hφn_eq : n.totient = 2 * 3 ^ (c + 1) * u.totient := by
      rw [← hau, Nat.totient_mul hcop, ha_tot]
    have hm_tot : m.totient = 2 * q ^ (b - 1) * (q - 1) := by
      rw [hm, Nat.totient_mul hcop3q, show Nat.totient 3 = 2 by decide,
        Nat.totient_prime_pow hq (by omega)]
      ring
    have hCu : 3 ^ (c + 1) * (u - u.totient) = q ^ (b - 1) + 2 := by
      have hpow : q * q ^ (b - 1) = q ^ b := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
      have hule := u.totient_le
      zify [hule, show 1 ≤ q by omega] at hφ hm_tot hφn_eq h3u_qb ⊢
      nlinarith only [hφ, hm_tot, hφn_eq, h3u_qb, hpow]
    have hS3 : 2 * σ 1 a + 1 = 3 ^ (c + 3) := by
      have := sigma_prime_pow_geom Nat.prime_three (c + 1)
      dsimp [a]; linarith
    have hF3 : a.totient = 2 * 3 ^ (c + 1) := ha_tot
    have hσu_ge := sigma_add_totient_ge u
    have ha_eq : a = 3 * 3 ^ (c + 1) := by dsimp [a]; rw [pow_succ]; ring
    have h3c_ge3 : 3 ≤ 3 ^ (c + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hσn_eq : σ 1 n = σ 1 a * σ 1 u := by rw [← hau, isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hφn_eq2 : n.totient = a.totient * u.totient := by rw [← hau, Nat.totient_mul hcop]
    have hσm_eq : (σ 1 m : ℤ) * ((q : ℤ) - 1) = 4 * ((q : ℤ) ^ (b + 1) - 1) := by
      have hg := sigma_prime_pow_geom hq (b - 1)
      rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at hg
      have hsm : σ 1 m = 4 * σ 1 (q ^ b) := by
        rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop3q, show σ 1 3 = 4 by decide]
      have h1 : 1 ≤ q := hq.pos
      zify [h1] at hg hsm
      rw [hsm]; linarith
    have hnm_diff : (σ 1 n : ℤ) + (n.totient : ℤ) - 2 * (n : ℤ) =
        (σ 1 m : ℤ) + (m.totient : ℤ) - 2 * (m : ℤ) := by
      have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
      have hsn : (σ 1 n : ℤ) = (σ 1 m : ℤ) - 12 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hσ; push_cast at this; linarith
      have hpn : (n.totient : ℤ) = (m.totient : ℤ) - 12 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hφ; push_cast at this; linarith
      rw [hnm, hsn, hpn]; ring
    obtain ⟨C3, hC3⟩ : ∃ C3 : ℤ, C3 = (3 : ℤ) ^ (c + 1) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = (q : ℤ) ^ (b - 1) := ⟨_, rfl⟩
    have hqb_eq : (q : ℤ) ^ b = (q : ℤ) * Q := by
      have : q ^ b = q * q ^ (b - 1) := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
      rw [hQ]; exact_mod_cast this
    have hqb1_eq : (q : ℤ) ^ (b + 1) = (q : ℤ) ^ 2 * Q := by
      have : q ^ (b + 1) = q ^ 2 * q ^ (b - 1) := by
        rw [← pow_add, show 2 + (b - 1) = b + 1 by omega]
      rw [hQ]; exact_mod_cast this
    have hlb_lhs : 2 * ((σ 1 n : ℤ) + (n.totient : ℤ) - 2 * (n : ℤ)) ≥
        (C3 - 1) * (u : ℤ) + (5 * C3 - 1) * ((u : ℤ) - (u.totient : ℤ)) := by
      have hS3z : 2 * (σ 1 a : ℤ) = 9 * C3 - 1 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hS3
        push_cast at this
        have hpow : (3 : ℤ) ^ (c + 3) = 9 * C3 := by
          rw [hC3, show c + 3 = (c + 1) + 2 by omega, pow_add]; ring
        linarith
      have hF3z : (a.totient : ℤ) = 2 * C3 := by rw [hC3]; exact_mod_cast hF3
      have haz : (a : ℤ) = 3 * C3 := by rw [hC3]; exact_mod_cast ha_eq
      have hσnz : (σ 1 n : ℤ) = (σ 1 a : ℤ) * (σ 1 u : ℤ) := by exact_mod_cast hσn_eq
      have hφnz : (n.totient : ℤ) = (a.totient : ℤ) * (u.totient : ℤ) := by exact_mod_cast hφn_eq2
      have hnz : (n : ℤ) = (a : ℤ) * (u : ℤ) := by exact_mod_cast hau.symm
      have hσu_z : 2 * (u : ℤ) ≤ (σ 1 u : ℤ) + (u.totient : ℤ) := by exact_mod_cast hσu_ge
      have hC3pos : 0 ≤ (σ 1 a : ℤ) := by positivity
      have hdiff_u : (u : ℤ) - (u.totient : ℤ) ≤ (σ 1 u : ℤ) - (u : ℤ) := by linarith
      nlinarith only [hS3z, hF3z, haz, hσnz, hφnz, hnz, hσu_z, hC3pos, hdiff_u]
    have hC3_3 : 3 ≤ C3 := by rw [hC3]; exact_mod_cast h3c_ge3
    have h3u_z : C3 * (u : ℤ) = (q : ℤ) * Q - 4 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) h3u_qb
      push_cast at this; rw [hC3, ← hqb_eq]; linarith
    have hCu_z : C3 * ((u : ℤ) - (u.totient : ℤ)) = Q + 2 := by
      have hule := u.totient_le
      have := congrArg (fun x : ℕ => (x : ℤ)) hCu
      push_cast [hule] at this; rw [hC3, hQ]; exact this
    have hlb2 : 6 * ((σ 1 n : ℤ) + (n.totient : ℤ) - 2 * (n : ℤ)) ≥
        2 * ((q : ℤ) * Q - 4) + 14 * (Q + 2) := by
      have hu0 : 0 ≤ (u : ℤ) := by positivity
      have hcu0 : 0 ≤ (u : ℤ) - (u.totient : ℤ) := by
        have := u.totient_le; omega
      have h1 : 2 * C3 * (u : ℤ) ≤ 3 * (C3 - 1) * (u : ℤ) := by
        have := mul_le_mul_of_nonneg_right (show 2 * C3 ≤ 3 * (C3 - 1) by linarith) hu0
        linarith
      have h2 : 14 * C3 * ((u : ℤ) - (u.totient : ℤ)) ≤ 3 * (5 * C3 - 1) * ((u : ℤ) - (u.totient : ℤ)) := by
        have := mul_le_mul_of_nonneg_right (show 14 * C3 ≤ 3 * (5 * C3 - 1) by linarith) hcu0
        linarith
      nlinarith only [hlb_lhs, h1, h2, h3u_z, hCu_z]
    have hub_rhs : ((q : ℤ) - 1) * ((σ 1 m : ℤ) + (m.totient : ℤ) - 2 * (m : ℤ)) =
        2 * (q : ℤ) * Q + 2 * Q - 4 := by
      have hm_totz : (m.totient : ℤ) = 2 * Q * ((q : ℤ) - 1) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hm_tot
        push_cast [show 1 ≤ q by omega] at this; rw [hQ]; exact this
      have hmz : (m : ℤ) = 3 * (q : ℤ) * Q := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hm
        push_cast at this; rw [hqb_eq] at this; linarith
      nlinarith only [hσm_eq, hm_totz, hmz, hqb1_eq]
    have hq7z : (7 : ℤ) ≤ q := by exact_mod_cast hq7
    have hQpos : (1 : ℤ) ≤ Q := by
      have : 1 ≤ q ^ (b - 1) := Nat.one_le_pow _ _ hq.pos
      rw [hQ]; exact_mod_cast this
    have hfin : 6 * (2 * (q : ℤ) * Q + 2 * Q - 4) ≥
        ((q : ℤ) - 1) * (2 * ((q : ℤ) * Q - 4) + 14 * (Q + 2)) := by
      nlinarith only [hlb2, hub_rhs, hnm_diff, show (7 : ℤ) ≤ q by exact_mod_cast hq7]
    have hq2_gt : 0 < (q : ℤ) ^ 2 - 13 := by nlinarith only [hq7z]
    have hq2_13 : 0 < ((q : ℤ) ^ 2 - 13) * Q := mul_pos hq2_gt (by linarith only [hQpos])
    have hexpand : (6 : ℤ) * (2 * (q : ℤ) * Q + 2 * Q - 4) -
        ((q : ℤ) - 1) * (2 * ((q : ℤ) * Q - 4) + 14 * (Q + 2)) =
        -(2 * (((q : ℤ) ^ 2 - 13) * Q) + 20 * (q : ℤ) + 4) := by ring
    linarith only [hfin, hexpand, hq2_13, hq7z]
  · set u := n / 3
    have hn_eq : n = 3 * u := by omega
    have hu_odd : Odd u := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hno; omega
    have hu0 : u ≠ 0 := hu_odd.pos.ne'
    have hnot3u : ¬ 3 ∣ u := by omega
    have hcop3u : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3u
    have hu_qb : u + 4 = q ^ b := by omega
    have hφu : u.totient + 6 = (q ^ b).totient := by
      rw [hm, Nat.totient_mul hcop3q, hn_eq, Nat.totient_mul hcop3u,
        show Nat.totient 3 = 2 by decide] at hφ
      omega
    have hσu : σ 1 u + 3 = σ 1 (q ^ b) := by
      rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop3q,
        hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop3u,
        show σ 1 3 = 4 by decide] at hσ
      omega
    have hprimes_u : ∀ r ∈ u.primeFactors, 9 ≤ r := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hru := Nat.dvd_of_mem_primeFactors hr
      have hr3 : r ≠ 3 := fun h => hnot3u (h ▸ hru)
      have hrn : r ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hn_eq ▸ dvd_mul_of_dvd_right hru 3, hn0⟩
      have hq2 := prime_ge_add_two_of_three_qb hno hq hq7 hb3 hm hφ hrn hr3
      omega
    have hcard_u : 2 ≤ u.primeFactors.card := by
      have hpf : n.primeFactors = insert 3 u.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (by decide : (3 : ℕ) ≠ 0) hu0,
          Nat.Prime.primeFactors Nat.prime_three]
        simp
      have hcard_le := Finset.card_insert_le 3 u.primeFactors
      rw [← hpf] at hcard_le
      omega
    have hlen_u : 3 ≤ u.primeFactorsList.length := by
      have hp := (Nat.perm_primeFactorsList_mul (by decide : (3 : ℕ) ≠ 0) hu0).length_eq
      rw [← hn_eq, Nat.primeFactorsList_prime Nat.prime_three, List.length_append,
        List.length_singleton] at hp
      omega
    have hu_tight : u ^ 2 < σ 1 u * u.totient + 2 * u := by
      have hS := sigma_prime_pow_geom hq (b - 1)
      rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at hS
      have hF : (q ^ b).totient = q ^ (b - 1) * (q - 1) := Nat.totient_prime_pow hq (by omega)
      obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (q : ℤ) ^ (b - 1) := ⟨_, rfl⟩
      have hqb_eq : (q : ℤ) ^ b = (q : ℤ) * X := by
        have : q ^ b = q * q ^ (b - 1) := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
        rw [hX]; exact_mod_cast this
      have hqb1_eq : (q : ℤ) ^ (b + 1) = (q : ℤ) ^ 2 * X := by
        have : q ^ (b + 1) = q ^ 2 * q ^ (b - 1) := by
          rw [← pow_add, show 2 + (b - 1) = b + 1 by omega]
        rw [hX]; exact_mod_cast this
      have huz : (u : ℤ) = (q : ℤ) * X - 4 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hu_qb
        push_cast at this; rw [hqb_eq] at this; linarith
      have hφuz : (u.totient : ℤ) = X * ((q : ℤ) - 1) - 6 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hφu
        rw [hF] at this
        have hz : ((u.totient + 6 : ℕ) : ℤ) = ((q ^ (b - 1) * (q - 1) : ℕ) : ℤ) := by
          exact_mod_cast this
        push_cast [show 1 ≤ q by omega] at hz
        rw [← hX] at hz
        linarith
      have hσuz : ((σ 1 u : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ 2 * X - 3 * (q : ℤ) + 2 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hS
        push_cast [show 1 ≤ q by omega] at this
        have hσu_z : (σ 1 (q ^ b) : ℤ) = (σ 1 u : ℤ) + 3 := by exact_mod_cast hσu.symm
        rw [hσu_z, hqb1_eq] at this
        linarith
      have hq7z : (7 : ℤ) ≤ q := by exact_mod_cast hq7
      have hX49 : 49 ≤ X := by
        have h1 : 49 ≤ q ^ (b - 1) :=
          (Nat.pow_le_pow_left hq7 2).trans (Nat.pow_le_pow_right hq.pos (by omega))
        rw [hX]; exact_mod_cast h1
      have hid : ((q : ℤ) - 1) * ((σ 1 u : ℤ) * (u.totient : ℤ) + 2 * (u : ℤ) - (u : ℤ) ^ 2) =
          X * (q : ℤ) ^ 2 - 5 * X * (q : ℤ) - 2 * X - 6 * (q : ℤ) + 12 := by
        calc ((q : ℤ) - 1) * ((σ 1 u : ℤ) * (u.totient : ℤ) + 2 * (u : ℤ) - (u : ℤ) ^ 2)
            = ((σ 1 u : ℤ) * ((q : ℤ) - 1)) * (u.totient : ℤ) +
                ((q : ℤ) - 1) * (2 * (u : ℤ) - (u : ℤ) ^ 2) := by ring
          _ = ((q : ℤ) ^ 2 * X - 3 * (q : ℤ) + 2) * (X * ((q : ℤ) - 1) - 6) +
                ((q : ℤ) - 1) * (2 * ((q : ℤ) * X - 4) - ((q : ℤ) * X - 4) ^ 2) := by
              rw [hσuz, huz, hφuz]
          _ = X * (q : ℤ) ^ 2 - 5 * X * (q : ℤ) - 2 * X - 6 * (q : ℤ) + 12 := by ring
      have hpos : 0 < X * (q : ℤ) ^ 2 - 5 * X * (q : ℤ) - 2 * X - 6 * (q : ℤ) + 12 := by
        have hq2_5 : 12 ≤ (q : ℤ) ^ 2 - 5 * (q : ℤ) - 2 := by nlinarith only [hq7z]
        have hmul := mul_le_mul_of_nonneg_right hX49 (by linarith only [hq2_5] : 0 ≤ (q : ℤ) ^ 2 - 5 * (q : ℤ) - 2)
        have hid2 : X * ((q : ℤ) ^ 2 - 5 * (q : ℤ) - 2) - 6 * (q : ℤ) + 12 =
            X * (q : ℤ) ^ 2 - 5 * X * (q : ℤ) - 2 * X - 6 * (q : ℤ) + 12 := by ring
        have h49q : 0 < 49 * ((q : ℤ) ^ 2 - 5 * (q : ℤ) - 2) - 6 * (q : ℤ) + 12 := by nlinarith only [hq7z]
        linarith only [hmul, hid2, h49q]
      have hltZ : (u : ℤ) ^ 2 < (σ 1 u : ℤ) * (u.totient : ℤ) + 2 * (u : ℤ) := by
        nlinarith only [hid, hpos, hq7z]
      exact_mod_cast hltZ
    have hpp_bound : ∀ r ∈ u.primeFactors, u < 2 * r ^ (u.factorization r + 1) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨d, hd, hndvd, hdef⟩ := deficit_nat hu0 hrp hrd
      have hfac : u.factorization r = d + 1 := by
        have hle := (hrp.pow_dvd_iff_le_factorization hu0).mp hd
        have hlt : ¬ d + 2 ≤ u.factorization r := fun h =>
          hndvd ((hrp.pow_dvd_iff_le_factorization hu0).mpr h)
        omega
      rw [hfac]
      have hpos_u : 0 < u := hu_odd.pos
      have h1pow : 1 ≤ r ^ (d + 2) := Nat.one_le_pow _ _ hrp.pos
      have hsub : d + 1 + 1 = d + 2 := by omega
      rw [hsub]
      zify [h1pow] at hu_tight hdef hpos_u ⊢
      have hRpos : (0 : ℤ) < (r : ℤ) ^ (d + 2) := by exact_mod_cast pow_pos hrp.pos (d + 2)
      have hmul := mul_lt_mul_of_pos_left hu_tight hRpos
      have hu2 : (u : ℤ) ^ 2 < 2 * (r : ℤ) ^ (d + 2) * (u : ℤ) := by linarith only [hmul, hdef]
      nlinarith only [hu2, hpos_u]
    by_cases hc3 : 3 ≤ u.primeFactors.card
    · obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image u.primeFactors
        (fun x => x ^ u.factorization x) (Finset.card_pos.mp (by omega))
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr9 : 9 ≤ r := hprimes_u r hr
      have he_pos : 1 ≤ u.factorization r :=
        hrp.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors hr)
      set B := r ^ u.factorization r
      have hB3 : B ^ 3 ≤ u := calc
        B ^ 3 ≤ B ^ u.primeFactors.card := Nat.pow_le_pow_right (by positivity) hc3
        _ = ∏ _x ∈ u.primeFactors, B := by simp
        _ ≤ ∏ x ∈ u.primeFactors, x ^ u.factorization x := Finset.prod_le_prod' hmin
        _ = u := (Nat.prod_primeFactors_pow_factorization hu0).symm
      have hu_lt := hpp_bound r hr
      have hpow_le : r ^ (u.factorization r + 1) ≤ B ^ 2 := by
        dsimp [B]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hrp.pos (by omega)
      have hB9 : 9 ≤ B := le_trans hr9 (Nat.le_self_pow (by omega) r)
      nlinarith only [hB3, hu_lt, hpow_le, hB9]
    · have hc2 : u.primeFactors.card = 2 := by omega
      obtain ⟨r₁, r₂, hne, hpf⟩ := Finset.card_eq_two.mp hc2
      have hr₁ : r₁ ∈ u.primeFactors := by simp [hpf]
      have hr₂ : r₂ ∈ u.primeFactors := by simp [hpf]
      have hp₁ := Nat.prime_of_mem_primeFactors hr₁
      have hp₂ := Nat.prime_of_mem_primeFactors hr₂
      have hd₁ := Nat.dvd_of_mem_primeFactors hr₁
      have hd₂ := Nat.dvd_of_mem_primeFactors hr₂
      set d₁ := u.factorization r₁
      set d₂ := u.factorization r₂
      have he₁ : 1 ≤ d₁ := hp₁.factorization_pos_of_dvd hu0 hd₁
      have he₂ : 1 ≤ d₂ := hp₂.factorization_pos_of_dvd hu0 hd₂
      have hprod := Nat.prod_primeFactors_pow_factorization hu0
      rw [hpf, Finset.prod_pair hne] at hprod
      have hlen' := (Nat.perm_primeFactorsList_mul (pow_ne_zero d₁ hp₁.ne_zero)
        (pow_ne_zero d₂ hp₂.ne_zero)).length_eq
      rw [← hprod, hp₁.primeFactorsList_pow, hp₂.primeFactorsList_pow,
        List.length_append, List.length_replicate, List.length_replicate] at hlen'
      have hlt1 : u < 2 * r₁ ^ (d₁ + 1) := hpp_bound r₁ hr₁
      have hlt2 : u < 2 * r₂ ^ (d₂ + 1) := hpp_bound r₂ hr₂
      rw [hprod] at hlt1 hlt2
      have h1_pow : r₁ ^ (d₁ + 1) = r₁ ^ d₁ * r₁ := by rw [pow_succ]
      have h2_pow : r₂ ^ (d₂ + 1) = r₂ ^ d₂ * r₂ := by rw [pow_succ]
      have hpos1 : 0 < r₁ ^ d₁ := pow_pos hp₁.pos _
      have hpos2 : 0 < r₂ ^ d₂ := pow_pos hp₂.pos _
      have h_r2 : r₂ ^ d₂ < 2 * r₁ := by nlinarith only [hlt1, h1_pow, hpos1]
      have h_r1 : r₁ ^ d₁ < 2 * r₂ := by nlinarith only [hlt2, h2_pow, hpos2]
      have hr1_9 : 9 ≤ r₁ := hprimes_u r₁ hr₁
      have hr2_9 : 9 ≤ r₂ := hprimes_u r₂ hr₂
      by_cases hd1_ge2 : 2 ≤ d₁
      · have hsq : r₁ ^ 2 ≤ r₁ ^ d₁ := Nat.pow_le_pow_right hp₁.pos hd1_ge2
        have hle2 : r₂ ≤ r₂ ^ d₂ := Nat.le_self_pow (by omega) r₂
        nlinarith only [hsq, hle2, h_r1, h_r2, hr1_9]
      · have hd2_ge2 : 2 ≤ d₂ := by omega
        have hsq : r₂ ^ 2 ≤ r₂ ^ d₂ := Nat.pow_le_pow_right hp₂.pos hd2_ge2
        have hle1 : r₁ ≤ r₁ ^ d₁ := Nat.le_self_pow (by omega) r₁
        nlinarith only [hsq, hle1, h_r1, h_r2, hr2_9]

private lemma not_three_dvd_of_seven_le {n p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7 ≤ p) (hpq : p < q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 ≤ a + b)
    (hm : n + 12 = p ^ a * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hn0 : n ≠ 0) : ¬ 3 ∣ n := by
  intro h3n
  have hq11 : 11 ≤ q := by omega
  have hq_ne : p ≠ q := by omega
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hq_ne).pow a b
  have hm_ge : 3773 ≤ n + 12 := by
    by_cases ha3 : 3 ≤ a
    · have h1 : 343 ≤ p ^ a := le_trans (by norm_num) (Nat.pow_le_pow_left hp7 3 |>.trans
        (Nat.pow_le_pow_right hp.pos ha3))
      have h2 : 11 ≤ q ^ b := le_trans hq11 (Nat.le_self_pow (by omega) q)
      rw [hm]; nlinarith
    · by_cases ha2 : a = 2
      · have hb2 : 2 ≤ b := by omega
        have h1 : 49 ≤ p ^ a := by rw [ha2]; exact Nat.pow_le_pow_left hp7 2
        have h2 : 121 ≤ q ^ b := le_trans (by norm_num) (Nat.pow_le_pow_left hq11 2 |>.trans
          (Nat.pow_le_pow_right hq.pos hb2))
        rw [hm]; nlinarith
      · have hb3 : 3 ≤ b := by omega
        have h1 : 7 ≤ p ^ a := le_trans hp7 (Nat.le_self_pow (by omega) p)
        have h2 : 1331 ≤ q ^ b := le_trans (by norm_num) (Nat.pow_le_pow_left hq11 3 |>.trans
          (Nat.pow_le_pow_right hq.pos hb3))
        rw [hm]; nlinarith
  have h3_ub : 3 * n.totient ≤ 2 * n := totient_le_one_prime hn0 Nat.prime_three h3n
  have hm_lb : 60 * (n + 12) ≤ 77 * (n + 12).totient := by
    have h1' : 6 * p ^ a ≤ 7 * (p ^ a).totient := by
      rw [Nat.totient_prime_pow hp ha]
      have hpow : p * p ^ (a - 1) = p ^ a := by rw [← _root_.pow_succ', show a - 1 + 1 = a by omega]
      have h6 : 6 * p ≤ 7 * (p - 1) := by omega
      calc 6 * p ^ a = 6 * p * p ^ (a - 1) := by rw [← hpow]; ring
        _ ≤ 7 * (p - 1) * p ^ (a - 1) := Nat.mul_le_mul_right _ h6
        _ = 7 * (p ^ (a - 1) * (p - 1)) := by ring
    have h2' : 10 * q ^ b ≤ 11 * (q ^ b).totient := by
      rw [Nat.totient_prime_pow hq hb]
      have hpow : q * q ^ (b - 1) = q ^ b := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
      have h10 : 10 * q ≤ 11 * (q - 1) := by omega
      calc 10 * q ^ b = 10 * q * q ^ (b - 1) := by rw [← hpow]; ring
        _ ≤ 11 * (q - 1) * q ^ (b - 1) := Nat.mul_le_mul_right _ h10
        _ = 11 * (q ^ (b - 1) * (q - 1)) := by ring
    have hmul := Nat.mul_le_mul h1' h2'
    calc 60 * (n + 12) = 6 * p ^ a * (10 * q ^ b) := by rw [hm]; ring
      _ ≤ 7 * (p ^ a).totient * (11 * (q ^ b).totient) := hmul
      _ = 77 * (n + 12).totient := by rw [hm, Nat.totient_mul hcop]; ring
  omega

private lemma rat_bernoulli_sub (m : ℕ) (x : ℚ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (m : ℚ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℚ) * x ^ 2 := by positivity
    calc 1 - ((m + 1 : ℕ) : ℚ) * x
        ≤ (1 - (m : ℚ) * x) * (1 - x) := by push_cast; linarith
      _ ≤ (1 - x) ^ m * (1 - x) := hmul
      _ = (1 - x) ^ (m + 1) := by rw [pow_succ]

private lemma bernoulli_sigma_totient {n R : ℕ} (hn : n ≠ 0) (hR : 1 ≤ R)
    (hprimes : ∀ p ∈ n.primeFactors, R ≤ p) :
    n.totient * n ^ (2 * R - 1) ≤ (σ 1 n * n.totient) ^ R := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp
  | prime_pow p k hp hk =>
    have hp_mem : p ∈ (p ^ k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p hk.ne', pow_ne_zero k hp.ne_zero⟩
    have hRp : R ≤ p := hprimes p hp_mem
    have hF : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
    have hS : σ 1 (p ^ k) * (p ^ k).totient = p ^ (k - 1) * (p ^ (k + 1) - 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h := sigma_totient_prime_pow hp k'
      have hpow : p ^ (2 * k' + 2) = p ^ k' * p ^ (k' + 2) := by
        rw [← pow_add, show k' + (k' + 2) = 2 * k' + 2 by omega]
      have h1 : 1 ≤ p ^ (k' + 2) := Nat.one_le_pow _ _ hp.pos
      rw [show k' + 1 - 1 = k' by omega, show k' + 1 + 1 = k' + 2 by omega]
      zify [h1]
      have hz := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at hz
      have hpowz : (p : ℤ) ^ (2 * k' + 2) = (p : ℤ) ^ k' * (p : ℤ) ^ (k' + 2) := by
        exact_mod_cast hpow
      linarith
    have hbase_rat : ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ (2 * R - 1) ≤ ((p ^ 2 - 1 : ℕ) : ℚ) ^ R := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
      have hx0 : 0 ≤ (1 : ℚ) / (p : ℚ) ^ 2 := by positivity
      have hx1 : (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (show 1 ≤ p ^ 2 by nlinarith)
      have hb := rat_bernoulli_sub R (1 / (p : ℚ) ^ 2) hx0 hx1
      have hR_le : (1 : ℚ) - 1 / (p : ℚ) ≤ 1 - (R : ℚ) * (1 / (p : ℚ) ^ 2) := by
        have hRp_q : (R : ℚ) ≤ p := by exact_mod_cast hRp
        have h1 : (R : ℚ) * (1 / (p : ℚ) ^ 2) ≤ p * (1 / (p : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hRp_q (by positivity)
        have h2 : (p : ℚ) * (1 / (p : ℚ) ^ 2) = 1 / (p : ℚ) := by field_simp
        linarith
      have hcomb := le_trans hR_le hb
      have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℚ) ≤ ((p : ℚ) ^ 2) ^ R by positivity)
      have hL : (1 - 1 / (p : ℚ)) * ((p : ℚ) ^ 2) ^ R = ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ (2 * R - 1) := by
        have hpow1 : ((p : ℚ) ^ 2) ^ R = (p : ℚ) ^ (2 * R) := by rw [← pow_mul]
        have hpow2 : (p : ℚ) ^ (2 * R) = (p : ℚ) * (p : ℚ) ^ (2 * R - 1) := by
          rw [← _root_.pow_succ', show 2 * R - 1 + 1 = 2 * R by omega]
        push_cast [show 1 ≤ p by omega]
        rw [hpow1, hpow2]
        field_simp
      have hR_eq : (1 - 1 / (p : ℚ) ^ 2) ^ R * ((p : ℚ) ^ 2) ^ R = ((p ^ 2 - 1 : ℕ) : ℚ) ^ R := by
        rw [← mul_pow]
        congr 1
        push_cast [show 1 ≤ p ^ 2 by nlinarith]
        field_simp
      linarith [hmul, hL, hR_eq]
    have hbase : (p - 1) * p ^ (2 * R - 1) ≤ (p ^ 2 - 1) ^ R := by exact_mod_cast hbase_rat
    have hge : (p ^ 2 - 1) * p ^ (k - 1) ≤ p ^ (k + 1) - 1 := by
      have h1 : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      have h2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
      have h3 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
      have hpow : p ^ 2 * p ^ (k - 1) = p ^ (k + 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      zify [h1, h2]
      have hpowz : (p : ℤ) ^ 2 * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ (k + 1) := by exact_mod_cast hpow
      nlinarith
    have hpow_tot : (p ^ k).totient * (p ^ k) ^ (2 * R - 1) =
        ((p - 1) * p ^ (2 * R - 1)) * (p ^ (k - 1)) ^ (2 * R) := by
      rw [hF]
      have hpow_k : p ^ k = p * p ^ (k - 1) := by
        rw [← _root_.pow_succ', show k - 1 + 1 = k by omega]
      rw [hpow_k, mul_pow]
      calc p ^ (k - 1) * (p - 1) * (p ^ (2 * R - 1) * (p ^ (k - 1)) ^ (2 * R - 1))
          = (p - 1) * p ^ (2 * R - 1) * (p ^ (k - 1) * (p ^ (k - 1)) ^ (2 * R - 1)) := by ring
        _ = (p - 1) * p ^ (2 * R - 1) * (p ^ (k - 1)) ^ (2 * R) := by
          rw [← _root_.pow_succ', show 2 * R - 1 + 1 = 2 * R by omega]
    have hpow_sig : (σ 1 (p ^ k) * (p ^ k).totient) ^ R =
        (p ^ (k - 1)) ^ R * (p ^ (k + 1) - 1) ^ R := by
      rw [hS, mul_pow]
    have hpow_split : (p ^ (k - 1)) ^ (2 * R) = (p ^ (k - 1)) ^ R * (p ^ (k - 1)) ^ R := by
      rw [← pow_add, show R + R = 2 * R by omega]
    calc (p ^ k).totient * (p ^ k) ^ (2 * R - 1)
        = ((p - 1) * p ^ (2 * R - 1)) * ((p ^ (k - 1)) ^ R * (p ^ (k - 1)) ^ R) := by
          rw [hpow_tot, hpow_split]
      _ ≤ (p ^ 2 - 1) ^ R * ((p ^ (k - 1)) ^ R * (p ^ (k - 1)) ^ R) :=
          Nat.mul_le_mul_right _ hbase
      _ = (p ^ (k - 1)) ^ R * ((p ^ 2 - 1) * p ^ (k - 1)) ^ R := by rw [mul_pow]; ring
      _ ≤ (p ^ (k - 1)) ^ R * (p ^ (k + 1) - 1) ^ R :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hge R)
      _ = (σ 1 (p ^ k) * (p ^ k).totient) ^ R := hpow_sig.symm
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hp_a : ∀ p ∈ a.primeFactors, R ≤ p := by
      intro p hp
      apply hprimes p
      rw [Nat.primeFactors_mul ha0 hb0]
      exact Finset.mem_union_left _ hp
    have hp_b : ∀ p ∈ b.primeFactors, R ≤ p := by
      intro p hp
      apply hprimes p
      rw [Nat.primeFactors_mul ha0 hb0]
      exact Finset.mem_union_right _ hp
    have iha' := iha ha0 hp_a
    have ihb' := ihb hb0 hp_b
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    calc (a.totient * b.totient) * (a * b) ^ (2 * R - 1)
        = (a.totient * a ^ (2 * R - 1)) * (b.totient * b ^ (2 * R - 1)) := by
          rw [mul_pow]; ring
      _ ≤ (σ 1 a * a.totient) ^ R * (σ 1 b * b.totient) ^ R := Nat.mul_le_mul iha' ihb'
      _ = ((σ 1 a * σ 1 b) * (a.totient * b.totient)) ^ R := by
          rw [← mul_pow]; ring_nf

private lemma no_shift_one_prime_bernoulli {n p q b R : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7 ≤ p) (hpq : p < q) (hb3 : 3 ≤ b) (hR : 1 ≤ R)
    (hm : n + 12 = p * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12) (hn0 : n ≠ 0)
    (hprimes : ∀ r ∈ n.primeFactors, R ≤ r)
    (hgap : (p ^ 2 - 1) ^ R * n ≤ p ^ (2 * R) * n.totient) : False := by
  set m := n + 12
  have hq_ne : p ≠ q := by omega
  have hcop : p.Coprime (q ^ b) := ((Nat.coprime_primes hp hq).mpr hq_ne).pow_right b
  have hm_sp : σ 1 m * m.totient = (p ^ 2 - 1) * (q ^ (b - 1) * (q ^ (b + 1) - 1)) := by
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]
    have h1 : σ 1 p * p.totient = p ^ 2 - 1 := by
      have h := sigma_totient_prime_pow hp 0
      simp only [pow_zero, pow_one, mul_zero, zero_add] at h
      have hp2 : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      omega
    have h2 : σ 1 (q ^ b) * (q ^ b).totient = q ^ (b - 1) * (q ^ (b + 1) - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      have h := sigma_totient_prime_pow hq k
      have hpow : q ^ (2 * k + 2) = q ^ k * q ^ (k + 2) := by
        rw [← pow_add, show k + (k + 2) = 2 * k + 2 by omega]
      have h1q : 1 ≤ q ^ (k + 2) := Nat.one_le_pow _ _ hq.pos
      rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega]
      zify [h1q]
      have hz := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at hz
      have hpowz : (q : ℤ) ^ (2 * k + 2) = (q : ℤ) ^ k * (q : ℤ) ^ (k + 2) := by
        exact_mod_cast hpow
      linarith
    calc σ 1 p * σ 1 (q ^ b) * (p.totient * (q ^ b).totient)
        = (σ 1 p * p.totient) * (σ 1 (q ^ b) * (q ^ b).totient) := by ring
      _ = _ := by rw [h1, h2]
  have hm2 : m ^ 2 = p ^ 2 * (q ^ (b - 1) * q ^ (b + 1)) := by
    rw [hm]
    have hpow : q ^ (b - 1) * q ^ (b + 1) = (q ^ b) ^ 2 := by
      rw [← pow_add, ← pow_mul, show b - 1 + (b + 1) = b * 2 by omega]
    rw [hpow]; ring
  have hσ_add_φ : 2 * m < σ 1 m + m.totient := by
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hqb_ge2 : 2 ≤ q ^ b :=
      le_trans (by norm_num : 2 ≤ 2 ^ 3) ((Nat.pow_le_pow_left hq.two_le 3).trans (Nat.pow_le_pow_right hq.pos hb3))
    have hqb_tot_lt : (q ^ b).totient < q ^ b := Nat.totient_lt (q ^ b) (by omega)
    have hqb_sig_gt : q ^ b < σ 1 (q ^ b) := by
      have hsub : {1, q ^ b} ⊆ (q ^ b).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd _, hqb_pos.ne'⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hqb_pos.ne'⟩
      have hne : (1 : ℕ) ≠ q ^ b := by omega
      have hsum := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
      rw [Finset.sum_pair hne] at hsum
      have hsig_eq : σ 1 (q ^ b) = ∑ d ∈ (q ^ b).divisors, d := by
        simp [ArithmeticFunction.sigma_apply]
      omega
    have hsum_qb : 2 * q ^ b ≤ σ 1 (q ^ b) + (q ^ b).totient := sigma_add_totient_ge (q ^ b)
    have hsig_p : σ 1 p = p + 1 := by
      rw [← pow_one p, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    have htot_p : p.totient = p - 1 := Nat.totient_prime hp
    have hm_sig : σ 1 m = (p + 1) * σ 1 (q ^ b) := by
      rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_p]
    have hm_tot : m.totient = (p - 1) * (q ^ b).totient := by
      rw [hm, Nat.totient_mul hcop, htot_p]
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1] at hm_sig hm_tot hqb_tot_lt hqb_sig_gt hsum_qb ⊢
    rw [hm_sig, hm_tot]
    have hm_z : (m : ℤ) = (p : ℤ) * (q : ℤ) ^ b := by exact_mod_cast hm
    rw [hm_z]
    have hp0 : (0 : ℤ) ≤ p := by omega
    have h1 : (p : ℤ) * (2 * (q : ℤ) ^ b) ≤ (p : ℤ) * ((σ 1 (q ^ b) : ℤ) + ((q ^ b).totient : ℤ)) :=
      mul_le_mul_of_nonneg_left hsum_qb hp0
    linarith only [h1, hqb_tot_lt, hqb_sig_gt]
  have hsp_m_lt : p ^ 2 * (σ 1 m * m.totient) < (p ^ 2 - 1) * m ^ 2 := by
    have hlt : q ^ (b - 1) * (q ^ (b + 1) - 1) < q ^ (b - 1) * q ^ (b + 1) := by
      have h1q : 1 ≤ q ^ (b + 1) := Nat.one_le_pow _ _ hq.pos
      have hpos : 0 < q ^ (b - 1) := pow_pos hq.pos _
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hp2_ge4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith only [this]
    have hp2_1 : 0 < p ^ 2 - 1 := by omega
    rw [hm_sp, hm2]
    calc p ^ 2 * ((p ^ 2 - 1) * (q ^ (b - 1) * (q ^ (b + 1) - 1)))
        = (p ^ 2 - 1) * (p ^ 2 * (q ^ (b - 1) * (q ^ (b + 1) - 1))) := by ring
      _ < (p ^ 2 - 1) * (p ^ 2 * (q ^ (b - 1) * q ^ (b + 1))) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt (by positivity)) hp2_1
  have hsp_n_lt : p ^ 2 * (σ 1 n * n.totient) < (p ^ 2 - 1) * n ^ 2 := by
    have hrel : (m : ℤ) ^ 2 - (σ 1 m : ℤ) * (m.totient : ℤ) +
        12 * ((σ 1 m : ℤ) + (m.totient : ℤ) - 2 * m) =
        (n : ℤ) ^ 2 - (σ 1 n : ℤ) * (n.totient : ℤ) := by
      have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
      have hsn : (σ 1 n : ℤ) = (σ 1 m : ℤ) - 12 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hσ; push_cast at this; linarith
      have hpn : (n.totient : ℤ) = (m.totient : ℤ) - 12 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hφ; push_cast at this; linarith
      rw [hnm, hsn, hpn]; ring
    have h1 : (m : ℤ) ^ 2 < (p : ℤ) ^ 2 * ((m : ℤ) ^ 2 - (σ 1 m : ℤ) * (m.totient : ℤ)) := by
      have hz : ((p ^ 2 * (σ 1 m * m.totient) : ℕ) : ℤ) < (((p ^ 2 - 1) * m ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hsp_m_lt
      push_cast [show 1 ≤ p ^ 2 by have := hp.two_le; nlinarith only [this]] at hz
      linarith only [hz]
    have h2 : 0 < 12 * ((σ 1 m : ℤ) + (m.totient : ℤ) - 2 * m) := by
      have hz : ((2 * m : ℕ) : ℤ) < ((σ 1 m + m.totient : ℕ) : ℤ) := by exact_mod_cast hσ_add_φ
      push_cast at hz; linarith only [hz]
    have hnm_lt : (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by
      have : n < m := by omega
      nlinarith only [this]
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    have hdiff_lt : (m : ℤ) ^ 2 - (σ 1 m : ℤ) * (m.totient : ℤ) <
        (n : ℤ) ^ 2 - (σ 1 n : ℤ) * (n.totient : ℤ) := by linarith only [hrel, h2]
    have hmul_lt := mul_lt_mul_of_pos_left hdiff_lt hp2_pos
    have hfin : (n : ℤ) ^ 2 < (p : ℤ) ^ 2 * ((n : ℤ) ^ 2 - (σ 1 n : ℤ) * (n.totient : ℤ)) := by
      linarith only [h1, hnm_lt, hmul_lt]
    have hp2_sub : (((p ^ 2 - 1 : ℕ) : ℤ)) = (p : ℤ) ^ 2 - 1 := by
      have : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith only [this]
      push_cast [this]; rfl
    have hfin2 : (p : ℤ) ^ 2 * ((σ 1 n : ℤ) * (n.totient : ℤ)) < ((p : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 := by
      linarith only [hfin]
    rw [← hp2_sub] at hfin2
    exact_mod_cast hfin2
  have hpow_lt : p ^ (2 * R) * (σ 1 n * n.totient) ^ R < (p ^ 2 - 1) ^ R * (n ^ 2) ^ R := by
    have h := Nat.pow_lt_pow_left hsp_n_lt (by omega : R ≠ 0)
    rw [mul_pow (p ^ 2), mul_pow (p ^ 2 - 1), ← pow_mul] at h
    exact h
  have hbern := bernoulli_sigma_totient hn0 hR hprimes
  have hcomb := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ (2 * R)) hbern) hpow_lt
  have hn2R : (n ^ 2) ^ R = n * n ^ (2 * R - 1) := by
    rw [← pow_mul, ← _root_.pow_succ', show 2 * R - 1 + 1 = 2 * R by omega]
  rw [hn2R] at hcomb
  have hpos : 0 < n ^ (2 * R - 1) := pow_pos (Nat.pos_of_ne_zero hn0) _
  have hfin : p ^ (2 * R) * n.totient < (p ^ 2 - 1) ^ R * n := by
    have : (p ^ (2 * R) * n.totient) * n ^ (2 * R - 1) < ((p ^ 2 - 1) ^ R * n) * n ^ (2 * R - 1) := by
      calc (p ^ (2 * R) * n.totient) * n ^ (2 * R - 1)
          = p ^ (2 * R) * (n.totient * n ^ (2 * R - 1)) := by ring
        _ < (p ^ 2 - 1) ^ R * (n * n ^ (2 * R - 1)) := hcomb
        _ = ((p ^ 2 - 1) ^ R * n) * n ^ (2 * R - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  omega

private lemma no_shift_seven_eleven_b {n b : ℕ} (hno : Odd n) (hb3 : 3 ≤ b)
    (hm : n + 12 = 7 * 11 ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12)
    (hnot3 : ¬ 3 ∣ n) : False := by
  set m := n + 12
  have hn0 : n ≠ 0 := hno.pos.ne'
  have hm_ge : 9317 ≤ m := by
    have h11 : 1331 ≤ 11 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb3)
    rw [hm]; nlinarith
  have hcop : Nat.Coprime 7 (11 ^ b) :=
    ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right b
  have hm_sig_ub : 35 * σ 1 m ≤ 44 * m := by
    have h7 : σ 1 7 = 8 := by decide
    have h11 : 10 * σ 1 (11 ^ b) ≤ 11 * 11 ^ b :=
      sigma_prime_pow_upper (by decide) 10 (by decide) b
    have hmul : 35 * (8 * σ 1 (11 ^ b)) ≤ 44 * (7 * 11 ^ b) := by omega
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, h7]
    exact hmul
  have hm_tot_ub : 77 * m.totient ≤ 60 * m := by
    rw [hm, Nat.totient_mul hcop, show Nat.totient 7 = 6 by decide,
      Nat.totient_prime_pow (by decide) (by omega)]
    have hpow : 11 * 11 ^ (b - 1) = 11 ^ b := by
      rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
    exact le_of_eq (calc 77 * (6 * (11 ^ (b - 1) * (11 - 1)))
        = 60 * (7 * (11 * 11 ^ (b - 1))) := by ring
      _ = 60 * (7 * 11 ^ b) := by rw [hpow])
  have hnot5 : ¬ 5 ∣ n := by
    intro h5n
    by_cases h25n : 25 ∣ n
    · have hc2 : 2 ≤ n.factorization 5 := (Nat.prime_five.pow_dvd_iff_le_factorization hn0).mp h25n
      obtain ⟨c, hc⟩ : ∃ c, n.factorization 5 = c + 2 := ⟨n.factorization 5 - 2, by omega⟩
      set a := 5 ^ (c + 2)
      set u := ordCompl[5] n
      have hau : a * u = n := by simpa [a, u, ← hc] using Nat.ordProj_mul_ordCompl_eq_self n 5
      have hcop5 : a.Coprime u := by
        simpa [a, u, ← hc] using (Nat.coprime_ordCompl Nat.prime_five hn0).pow_left (n.factorization 5)
      have hS5 : 4 * σ 1 a + 1 = 5 ^ (c + 3) := by
        have := sigma_prime_pow_geom Nat.prime_five (c + 1); dsimp [a]; linarith
      have hF5 : a.totient = 4 * 5 ^ (c + 1) := by
        dsimp [a]; rw [Nat.totient_prime_pow Nat.prime_five (by omega), show c + 2 - 1 = c + 1 by omega]; ring
      have hσu := sigma_add_totient_ge u
      have ha_eq : a = 25 * 5 ^ c := by
        dsimp [a]; rw [show c + 2 = c + 1 + 1 by omega, pow_succ, pow_succ]; ring
      have h5c : 5 ^ (c + 1) = 5 * 5 ^ c := by rw [pow_succ]; ring
      have h53 : 5 ^ (c + 3) = 125 * 5 ^ c := by
        rw [show c + 3 = c + 2 + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
      have hSa_ge : 31 * 5 ^ c ≤ σ 1 a := by
        have hpos : 0 < 5 ^ c := pow_pos (by norm_num) _
        omega
      have hσn_ge : 25 * (σ 1 n + n.totient) ≥ 51 * n := by
        have hmul_s : σ 1 n = σ 1 a * σ 1 u := by rw [← hau, isMultiplicative_sigma.map_mul_of_coprime hcop5]
        have hmul_f : n.totient = a.totient * u.totient := by rw [← hau, Nat.totient_mul hcop5]
        rw [hmul_s, hmul_f, hF5, h5c]
        have h1 : 5 ^ c * 20 * (2 * u) ≤ 5 ^ c * 20 * (σ 1 u + u.totient) :=
          Nat.mul_le_mul_left _ hσu
        have h2 : 11 * 5 ^ c * u ≤ 11 * 5 ^ c * σ 1 u := by
          have : u ≤ σ 1 u := by have := u.totient_le; omega
          exact Nat.mul_le_mul_left _ this
        have h3 : (31 * 5 ^ c) * σ 1 u ≤ σ 1 a * σ 1 u := Nat.mul_le_mul_right _ hSa_ge
        have h4 : 51 * n ≤ 25 * (σ 1 a * σ 1 u + 20 * 5 ^ c * u.totient) := by
          calc 51 * n = 51 * (25 * 5 ^ c * u) := by rw [← hau, ha_eq]
            _ = 25 * (5 ^ c * 20 * (2 * u) + 11 * 5 ^ c * u) := by ring
            _ ≤ 25 * (5 ^ c * 20 * (σ 1 u + u.totient) + 11 * 5 ^ c * σ 1 u) :=
                Nat.mul_le_mul_left 25 (Nat.add_le_add h1 h2)
            _ = 25 * ((31 * 5 ^ c) * σ 1 u + 20 * 5 ^ c * u.totient) := by ring
            _ ≤ 25 * (σ 1 a * σ 1 u + 20 * 5 ^ c * u.totient) :=
                Nat.mul_le_mul_left 25 (Nat.add_le_add_right h3 _)
        calc 51 * n ≤ 25 * (σ 1 a * σ 1 u + 20 * 5 ^ c * u.totient) := h4
          _ = 25 * (σ 1 a * σ 1 u + 4 * (5 * 5 ^ c) * u.totient) := by ring
      have h1 : 35 * (σ 1 n + 12) ≤ 44 * (n + 12) := by rw [← hσ]; exact hm_sig_ub
      have h2 : 77 * (n.totient + 12) ≤ 60 * (n + 12) := by rw [← hφ]; exact hm_tot_ub
      have h3 : 9317 ≤ n + 12 := hm_ge
      omega
    · obtain ⟨c, hc, _, hdef⟩ := deficit_nat hn0 Nat.prime_five h5n
      have hc0 : c = 0 := by
        by_contra hc0
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        exact h25n (dvd_trans ⟨5 ^ c', by ring⟩ hc)
      subst hc0
      have h25def : 25 * (σ 1 n * n.totient) ≤ 24 * n ^ 2 := by simpa using hdef
      have h49 : 49 * (σ 1 7 * (7 : ℕ).totient) = 48 * 7 ^ 2 := by decide
      have h121 : 121 * (σ 1 (11 ^ b) * (11 ^ b).totient) ≥ 120 * (11 ^ b) ^ 2 := by
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
        have h := sigma_totient_prime_pow (by decide : Nat.Prime 11) k
        have hpow : 121 * 11 ^ k ≤ (11 ^ (k + 1)) ^ 2 := by
          have : 121 * 11 ^ k = 11 ^ (k + 2) := by
            rw [show (121 : ℕ) = 11 ^ 2 by norm_num, ← pow_add, show 2 + k = k + 2 by omega]
          rw [this, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hsq : 11 ^ (2 * k + 2) = (11 ^ (k + 1)) ^ 2 := by ring
        nlinarith only [h, hpow, hsq]
      have hm_sp : 5929 * (σ 1 m * m.totient) ≥ 5760 * m ^ 2 := by
        have hmul : σ 1 m * m.totient =
            (σ 1 7 * (7 : ℕ).totient) * (σ 1 (11 ^ b) * (11 ^ b).totient) := by
          rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]; ring
        have hprod := Nat.mul_le_mul (le_of_eq h49.symm) h121
        have hsq : 7 ^ 2 * (11 ^ b) ^ 2 = m ^ 2 := by rw [hm]; ring
        calc 5760 * m ^ 2 = (48 * 7 ^ 2) * (120 * (11 ^ b) ^ 2) := by rw [← hsq]; ring
          _ ≤ (49 * (σ 1 7 * (7 : ℕ).totient)) * (121 * (σ 1 (11 ^ b) * (11 ^ b).totient)) := hprod
          _ = 5929 * (σ 1 m * m.totient) := by rw [hmul]; ring
      have hrel : (m : ℤ) ^ 2 - (σ 1 m : ℤ) * (m.totient : ℤ) +
          12 * ((σ 1 m : ℤ) + (m.totient : ℤ) - 2 * m) =
          (n : ℤ) ^ 2 - (σ 1 n : ℤ) * (n.totient : ℤ) := by
        have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
        have hsn : (σ 1 n : ℤ) = (σ 1 m : ℤ) - 12 := by
          have := congrArg (fun x : ℕ => (x : ℤ)) hσ; push_cast at this; linarith
        have hpn : (n.totient : ℤ) = (m.totient : ℤ) - 12 := by
          have := congrArg (fun x : ℕ => (x : ℤ)) hφ; push_cast at this; linarith
        rw [hnm, hsn, hpn]; ring
      zify at h25def hm_sp hm_sig_ub hm_tot_ub hm_ge
      have hcomb : 5929 * (n : ℤ) ^ 2 ≤ 4225 * (m : ℤ) ^ 2 + 64680 * (m : ℤ) := by nlinarith only [h25def, hm_sp, hm_sig_ub, hm_tot_ub, hrel]
      have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
      rw [hnm] at hcomb
      have hquad : 0 ≤ (m : ℤ) * (1704 * (m : ℤ) - 206976) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hcomb, hquad, hm_ge]
  have hprimes : ∀ r ∈ n.primeFactors, 13 ≤ r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hro := hno.of_dvd_nat hrd
    have hr2 : r ≠ 2 := by rintro rfl; exact hno.not_two_dvd_nat hrd
    have hr3 : r ≠ 3 := fun h => hnot3 (h ▸ hrd)
    have hr5 : r ≠ 5 := fun h => hnot5 (h ▸ hrd)
    have hr7 : r ≠ 7 := by
      rintro rfl
      have h7m : 7 ∣ m := hm ▸ dvd_mul_right 7 (11 ^ b)
      have h7_12 : 7 ∣ 12 := (Nat.dvd_add_right hrd).mp h7m
      have hle7 : 7 ≤ 12 := Nat.le_of_dvd (by decide) h7_12
      exact absurd h7_12 (by decide)
    have hr11 : r ≠ 11 := by
      rintro rfl
      have h11m : 11 ∣ m := hm ▸ dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) 7
      have h11_12 : 11 ∣ 12 := (Nat.dvd_add_right hrd).mp h11m
      exact absurd h11_12 (by decide)
    have hr11_le : 11 ≤ r := by
      by_contra hlt
      have hr2le := hrp.two_le
      have hr_odd := Nat.odd_iff.mp hro
      have hcas : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 := by clear hm_sig_ub hm_tot_ub hm_ge hm hφ hσ hcop hnot3 hnot5; omega
      rcases hcas with rfl | rfl | rfl | rfl
      · exact hr3 rfl
      · exact hr5 rfl
      · exact hr7 rfl
      · exact absurd hrp (by decide)
    have hr_odd := Nat.odd_iff.mp hro
    by_contra hlt
    have : r = 11 := by clear hm_sig_ub hm_tot_ub hm_ge hm hφ hσ hcop hnot3 hnot5; omega
    exact hr11 this
  have hgap : (7 ^ 2 - 1) ^ 13 * n ≤ 7 ^ (2 * 13) * n.totient := by
    have hm_tot : 77 * m.totient = 60 * m := by
      rw [hm, Nat.totient_mul hcop, show Nat.totient 7 = 6 by decide,
        Nat.totient_prime_pow (by decide) (by omega)]
      have hpow : 11 * 11 ^ (b - 1) = 11 ^ b := by
        rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
      calc 77 * (6 * (11 ^ (b - 1) * (11 - 1))) = 60 * (7 * (11 * 11 ^ (b - 1))) := by ring
        _ = 60 * (7 * 11 ^ b) := by rw [hpow]
    have hnm : n + 12 = m := rfl
    zify at hm_tot hφ hnm hm_ge
    have hcoef : 77 * ((48 : ℤ) ^ 13) < 60 * ((7 : ℤ) ^ 26) := by norm_num
    have hbig : ((48 : ℤ) ^ 13) * (n : ℤ) ≤ ((7 : ℤ) ^ 26) * (n.totient : ℤ) := by
      nlinarith only [hm_tot, hφ, hnm, hm_ge, hcoef]
    have hbig_n : 48 ^ 13 * n ≤ 7 ^ 26 * n.totient := by exact_mod_cast hbig
    simpa using hbig_n
  exact no_shift_one_prime_bernoulli (by decide) (by decide) (by decide) (by decide) hb3
    (by decide) hm hφ hσ hn0 hprimes hgap

private lemma no_shift_seven_qb {n q b : ℕ} (hno : Odd n) (hq : q.Prime) (hq7 : 7 < q)
    (hq4 : q % 4 = 3) (hb3 : 3 ≤ b) (hm : n + 12 = 7 * q ^ b)
    (hφ : (n + 12).totient = n.totient + 12) (hσ : σ 1 (n + 12) = σ 1 n + 12)
    (hnot3 : ¬ 3 ∣ n) : False := by
  by_cases hq11 : q = 11
  · subst hq11; exact no_shift_seven_eleven_b hno hb3 hm hφ hσ hnot3
  have hq19 : 19 ≤ q := by
    have : q ≠ 15 := fun h => by subst h; exact absurd hq (by decide)
    omega
  set m := n + 12
  have hn0 : n ≠ 0 := hno.pos.ne'
  have hm_ge : 7 * 19 ^ 3 ≤ m := by
    have h19 : 19 ^ 3 ≤ q ^ b :=
      (Nat.pow_le_pow_left hq19 3).trans (Nat.pow_le_pow_right hq.pos hb3)
    rw [hm]; exact Nat.mul_le_mul_left 7 h19
  have hq7' : 7 ≠ q := by omega
  have hcop : Nat.Coprime 7 (q ^ b) := ((Nat.coprime_primes (by decide) hq).mpr hq7').pow_right b
  have hm_tot : 7 * q * m.totient = 6 * (q - 1) * m := by
    rw [hm, Nat.totient_mul hcop, show Nat.totient 7 = 6 by decide,
      Nat.totient_prime_pow hq (by omega)]
    have hpow : q * q ^ (b - 1) = q ^ b := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
    calc 7 * q * (6 * (q ^ (b - 1) * (q - 1))) = 6 * (q - 1) * (7 * (q * q ^ (b - 1))) := by ring
      _ = 6 * (q - 1) * (7 * q ^ b) := by rw [hpow]
  have hnot5 : ¬ 5 ∣ n := by
    intro h5n
    have h5_ub := totient_le_one_prime hn0 Nat.prime_five h5n
    have hnm : n + 12 = m := rfl
    zify [show 1 ≤ q by omega] at h5_ub hm_tot hφ hnm hq19 hm_ge
    nlinarith [h5_ub, hm_tot, hφ, hnm, hq19, hm_ge]
  have hprimes : ∀ r ∈ n.primeFactors, 11 ≤ r := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hro := hno.of_dvd_nat hrd
    have hr2 : r ≠ 2 := by rintro rfl; exact hno.not_two_dvd_nat hrd
    have hr3 : r ≠ 3 := fun h => hnot3 (h ▸ hrd)
    have hr5 : r ≠ 5 := fun h => hnot5 (h ▸ hrd)
    have hr7 : r ≠ 7 := by
      rintro rfl
      have h7m : 7 ∣ m := hm ▸ dvd_mul_right 7 (q ^ b)
      have h7_12 : 7 ∣ 12 := (Nat.dvd_add_right hrd).mp h7m
      exact absurd h7_12 (by decide)
    by_contra hlt
    have hr2le := hrp.two_le
    have hr_odd := Nat.odd_iff.mp hro
    have hcas : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 := by clear hnot3 hnot5 hm_tot hm_ge hm hφ hσ hcop; omega
    rcases hcas with rfl | rfl | rfl | rfl
    · exact hr3 rfl
    · exact hr5 rfl
    · exact hr7 rfl
    · exact absurd hrp (by decide)
  have hgap : (7 ^ 2 - 1) ^ 11 * n ≤ 7 ^ (2 * 11) * n.totient := by
    have h1 : 133 * m.totient ≥ 108 * m := by
      have h108 : 108 * q ≤ 114 * (q - 1) := by omega
      have hmul : 133 * m.totient * q ≥ 108 * m * q := by
        calc 133 * m.totient * q = 19 * (7 * q * m.totient) := by ring
          _ = 19 * (6 * (q - 1) * m) := by rw [hm_tot]
          _ = (114 * (q - 1)) * m := by ring
          _ ≥ (108 * q) * m := Nat.mul_le_mul_right m h108
          _ = 108 * m * q := by ring
      exact Nat.le_of_mul_le_mul_right hmul hq.pos
    have hnm : n + 12 = m := rfl
    zify at h1 hφ hnm hm_ge
    have hcoef : 133 * ((48 : ℤ) ^ 11) < 108 * ((7 : ℤ) ^ 22) := by norm_num
    have hbig : ((48 : ℤ) ^ 11) * (n : ℤ) ≤ ((7 : ℤ) ^ 22) * (n.totient : ℤ) := by
      nlinarith only [h1, hφ, hnm, hm_ge, hcoef]
    have hbig_n : 48 ^ 11 * n ≤ 7 ^ 22 * n.totient := by exact_mod_cast hbig
    simpa using hbig_n
  exact no_shift_one_prime_bernoulli (by decide) hq (by decide) (by omega) hb3
    (by decide) hm hφ hσ hn0 hprimes hgap

private lemma sq_add_one_pow_gap {p : ℕ} (hp : 11 ≤ p) :
    ((p ^ 2 - 1 : ℕ) : ℚ) ^ (p + 2) * (p : ℚ) ^ 4 * 4 <
      (p : ℚ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℚ) * (p : ℚ) * ((p ^ 2 - 1 : ℕ) : ℚ) -
        ((p ^ 2 - 1 : ℕ) : ℚ)) := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp11_q : (11 : ℚ) ≤ p := by exact_mod_cast hp
  have hbin : 1 + ((p + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) +
      ((p * (p + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 2 ≤
      (1 + 1 / (p : ℚ) ^ 2) ^ (p + 1) := by
    have hgen : ∀ m : ℕ, 1 + ((m + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) +
        ((m * (m + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 2 ≤
        (1 + 1 / (p : ℚ) ^ 2) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hnonneg : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih hnonneg
        rw [← pow_succ] at hmul
        have hextra : (0 : ℚ) ≤ ((m * (m + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 3 := by positivity
        have hid : (1 + ((m + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) +
            ((m * (m + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 2) * (1 + 1 / (p : ℚ) ^ 2) =
            1 + ((m + 1 + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) +
            (((m + 1) * (m + 1 + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 2 +
            ((m * (m + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 3 := by
          push_cast; ring
        linarith [hmul, hextra, hid]
    exact hgen p
  have hc_pos : 0 ≤ 1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2) := by
    have hnum : 0 ≤ 4 * (p : ℚ) ^ 2 - 4 * (p : ℚ) - 1 := by nlinarith
    have h4 : (0 : ℚ) < 4 * (p : ℚ) ^ 2 := by positivity
    have heq : 1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2) =
        (4 * (p : ℚ) ^ 2 - 4 * (p : ℚ) - 1) / (4 * (p : ℚ) ^ 2) := by field_simp
    rw [heq]; positivity
  have h1_lt : (1 : ℚ) < (1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2)) * (1 + 1 / (p : ℚ) ^ 2) ^ (p + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hbin hc_pos
    have hdiff : (1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2)) *
        (1 + ((p + 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 2) +
          ((p * (p + 1) : ℕ) : ℚ) / 2 * (1 / (p : ℚ) ^ 2) ^ 2) - 1 =
        (2 * (p : ℚ) ^ 3 - 10 * (p : ℚ) ^ 2 - 7 * (p : ℚ) - 1) / (8 * (p : ℚ) ^ 5) := by
      push_cast; field_simp; ring
    have hnum : 0 < 2 * (p : ℚ) ^ 3 - 10 * (p : ℚ) ^ 2 - 7 * (p : ℚ) - 1 := by nlinarith
    have hdiv : 0 < (2 * (p : ℚ) ^ 3 - 10 * (p : ℚ) ^ 2 - 7 * (p : ℚ) - 1) / (8 * (p : ℚ) ^ 5) := by
      positivity
    linarith
  have hprod_lt : (1 - 1 / (p : ℚ) ^ 2) ^ (p + 1) * (1 + 1 / (p : ℚ) ^ 2) ^ (p + 1) < 1 := by
    rw [← mul_pow]
    have hsq : (1 - 1 / (p : ℚ) ^ 2) * (1 + 1 / (p : ℚ) ^ 2) = 1 - 1 / (p : ℚ) ^ 4 := by ring
    rw [hsq]
    have hp4_ge1 : (1 : ℕ) ≤ p ^ 4 := Nat.one_le_pow 4 p (by omega)
    have h0 : 0 ≤ 1 - 1 / (p : ℚ) ^ 4 := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hp4_ge1
    have hlt1 : 1 - 1 / (p : ℚ) ^ 4 < 1 := by rw [sub_lt_self_iff]; positivity
    exact pow_lt_one₀ h0 hlt1 (by omega)
  have hpos_plus : 0 < (1 + 1 / (p : ℚ) ^ 2) ^ (p + 1) := by positivity
  have hmain_rat : (1 - 1 / (p : ℚ) ^ 2) ^ (p + 1) < 1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2) := by
    nlinarith [h1_lt, hprod_lt, hpos_plus]
  have hmain2 : (1 - 1 / (p : ℚ) ^ 2) ^ (p + 2) * 4 <
      (4 * (1 - 1 / (p : ℚ)) - 1 / (p : ℚ) ^ 2) * (1 - 1 / (p : ℚ) ^ 2) := by
    have hpos_m : 0 < 1 - 1 / (p : ℚ) ^ 2 := by
      have hp2_gt1 : 1 < p ^ 2 := by nlinarith
      rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hp2_gt1
    have hmul_r := mul_lt_mul_of_pos_right hmain_rat hpos_m
    rw [pow_succ]
    calc (1 - 1 / (p : ℚ) ^ 2) ^ (p + 1) * (1 - 1 / (p : ℚ) ^ 2) * 4
        < (1 - 1 / (p : ℚ) - 1 / (4 * (p : ℚ) ^ 2)) * (1 - 1 / (p : ℚ) ^ 2) * 4 :=
          mul_lt_mul_of_pos_right hmul_r (by norm_num)
      _ = (4 * (1 - 1 / (p : ℚ)) - 1 / (p : ℚ) ^ 2) * (1 - 1 / (p : ℚ) ^ 2) := by ring
  have hscale := mul_lt_mul_of_pos_right hmain2 (show (0 : ℚ) < (p : ℚ) ^ (2 * (p + 2)) * (p : ℚ) ^ 4 by positivity)
  have hp1_le : 1 ≤ p := by omega
  have hp2_le : 1 ≤ p ^ 2 := by nlinarith only [hp1_le]
  have hL : (1 - 1 / (p : ℚ) ^ 2) ^ (p + 2) * 4 * ((p : ℚ) ^ (2 * (p + 2)) * (p : ℚ) ^ 4) =
      ((p ^ 2 - 1 : ℕ) : ℚ) ^ (p + 2) * (p : ℚ) ^ 4 * 4 := by
    have h1 : (p : ℚ) ^ (2 * (p + 2)) = ((p : ℚ) ^ 2) ^ (p + 2) := by rw [← pow_mul]
    rw [Nat.cast_sub hp2_le]; push_cast
    calc (1 - 1 / (p : ℚ) ^ 2) ^ (p + 2) * 4 * ((p : ℚ) ^ (2 * (p + 2)) * (p : ℚ) ^ 4)
        = ((1 - 1 / (p : ℚ) ^ 2) * (p : ℚ) ^ 2) ^ (p + 2) * (p : ℚ) ^ 4 * 4 := by
          rw [h1, mul_pow]; ring
      _ = ((p : ℚ) ^ 2 - 1) ^ (p + 2) * (p : ℚ) ^ 4 * 4 := by congr 2; field_simp
  have hR : (4 * (1 - 1 / (p : ℚ)) - 1 / (p : ℚ) ^ 2) * (1 - 1 / (p : ℚ) ^ 2) *
      ((p : ℚ) ^ (2 * (p + 2)) * (p : ℚ) ^ 4) =
      (p : ℚ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℚ) * (p : ℚ) * ((p ^ 2 - 1 : ℕ) : ℚ) -
        ((p ^ 2 - 1 : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hp1_le, Nat.cast_sub hp2_le]; push_cast; field_simp
  linarith only [hscale, hL, hR]

private lemma lt_sq_of_one_prime {n p q b : ℕ} (hno : Odd n) (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (hpq : p < q) (hb3 : 3 ≤ b)
    (hm : n + 12 = p * q ^ b) (hφ : (n + 12).totient = n.totient + 12)
    (hσ : σ 1 (n + 12) = σ 1 n + 12) : q < p ^ 2 := by
  by_contra! hqp2
  set m := n + 12
  have hn0 : n ≠ 0 := hno.pos.ne'
  have hq_ne : p ≠ q := by omega
  have hcop : p.Coprime (q ^ b) := ((Nat.coprime_primes hp hq).mpr hq_ne).pow_right b
  have hm_ge : p ^ 7 ≤ m := by
    have h1 : (p ^ 2) ^ 3 ≤ q ^ b :=
      (Nat.pow_le_pow_left hqp2 3).trans (Nat.pow_le_pow_right hq.pos hb3)
    have h2 : p * (p ^ 2) ^ 3 = p ^ 7 := by ring
    rw [hm]; nlinarith
  have hm_tot : p * q * m.totient = (p - 1) * (q - 1) * m := by
    rw [hm, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime_pow hq (by omega)]
    have hpow : q * q ^ (b - 1) = q ^ b := by rw [← _root_.pow_succ', show b - 1 + 1 = b by omega]
    calc p * q * ((p - 1) * (q ^ (b - 1) * (q - 1)))
        = (p - 1) * (q - 1) * (p * (q * q ^ (b - 1))) := by ring
      _ = (p - 1) * (q - 1) * (p * q ^ b) := by rw [hpow]
  by_cases hsmall : ∃ r ∈ n.primeFactors, r < p
  · obtain ⟨r, hr, hrp_lt⟩ := hsmall
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hro := hno.of_dvd_nat hrd
    have hr_le : r + 2 ≤ p := by
      have hp_odd := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
      obtain ⟨kr, hkr⟩ := hro
      obtain ⟨kp, hkp⟩ := hp_odd
      omega
    have htot_r := totient_le_one_prime hn0 hrp hrd
    have h1 : (p - 2) * n.totient ≤ (p - 3) * n := by
      have hmul : r * ((p - 2) * n.totient) ≤ r * ((p - 3) * n) := by
        have hstep1 : r * n.totient ≤ (r - 1) * n := htot_r
        have hstep2 : (p - 2) * (r - 1) ≤ r * (p - 3) := by
          have hr2 : 2 ≤ r := hrp.two_le
          zify [show 1 ≤ r by omega, show 2 ≤ p by omega, show 3 ≤ p by omega] at hr_le hr2 ⊢
          nlinarith only [hr_le, hr2]
        calc r * ((p - 2) * n.totient) = (p - 2) * (r * n.totient) := by ring
          _ ≤ (p - 2) * ((r - 1) * n) := Nat.mul_le_mul_left _ hstep1
          _ = n * ((p - 2) * (r - 1)) := by ring
          _ ≤ n * (r * (p - 3)) := Nat.mul_le_mul_left _ hstep2
          _ = r * ((p - 3) * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hrp.pos
    have hnm : (n : ℤ) + 12 = (m : ℤ) := by simp [m]
    zify [show 1 ≤ q by omega, show 1 ≤ p by omega, show 2 ≤ p by omega, show 3 ≤ p by omega] at h1 hm_tot hφ hqp2 hm_ge
    have hp_z : (11 : ℤ) ≤ p := by exact_mod_cast hp11
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hm_pos : (0 : ℤ) ≤ m := by exact_mod_cast (by omega : 0 ≤ m)
    have hcontra : (2 * (q : ℤ) - (p : ℤ) ^ 2 + 3 * (p : ℤ) - 2) * (m : ℤ) ≤ 12 * (p : ℤ) * (q : ℤ) := by
      have hm1 : (p : ℤ) * (q : ℤ) * ((p : ℤ) - 2) * (n.totient : ℤ) ≤
          (p : ℤ) * (q : ℤ) * ((p : ℤ) - 3) * (n : ℤ) := by
        have hpq0 : (0 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by nlinarith only [hp_z, hq_pos]
        have h := mul_le_mul_of_nonneg_left h1 hpq0
        linarith only [h]
      have hm2 : ((p : ℤ) - 2) * ((p : ℤ) * (q : ℤ) * (m.totient : ℤ)) =
          ((p : ℤ) - 2) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * (m : ℤ)) := by rw [hm_tot]
      have hφeq : ((p : ℤ) - 2) * ((p : ℤ) * (q : ℤ) * (m.totient : ℤ)) -
          (p : ℤ) * (q : ℤ) * ((p : ℤ) - 2) * (n.totient : ℤ) =
          12 * (p : ℤ) * (q : ℤ) * ((p : ℤ) - 2) := by
        rw [hφ]; ring
      have hn_eq : (n : ℤ) = (m : ℤ) - 12 := by linarith only [hnm]
      rw [hn_eq] at hm1
      have hid : ((p : ℤ) - 2) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * (m : ℤ)) -
          (p : ℤ) * (q : ℤ) * ((p : ℤ) - 3) * ((m : ℤ) - 12) -
          12 * (p : ℤ) * (q : ℤ) * ((p : ℤ) - 2) =
          (2 * (q : ℤ) - (p : ℤ) ^ 2 + 3 * (p : ℤ) - 2) * (m : ℤ) - 12 * (p : ℤ) * (q : ℤ) := by ring
      linarith only [hm1, hm2, hid, hφeq]
    have hcoef_lb : (q : ℤ) ≤ 2 * (q : ℤ) - (p : ℤ) ^ 2 + 3 * (p : ℤ) - 2 := by
      nlinarith only [hqp2, hp_z]
    have hqm : (q : ℤ) * (m : ℤ) ≤ (2 * (q : ℤ) - (p : ℤ) ^ 2 + 3 * (p : ℤ) - 2) * (m : ℤ) :=
      mul_le_mul_of_nonneg_right hcoef_lb hm_pos
    have hq_121 : (121 : ℤ) ≤ q := by nlinarith only [hqp2, hp_z]
    have hqb_big : (121 : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ b := by
      have hqb3 : q ^ 3 ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb3
      have hqb3_z : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ b := by exact_mod_cast hqb3
      have hq2_121 : (121 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [hq_121]
      have hq3_lb : (121 : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 3 := by
        calc (121 : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 2 * (q : ℤ) := mul_le_mul_of_nonneg_right hq2_121 hq_pos.le
          _ = (q : ℤ) ^ 3 := by ring
      linarith only [hq3_lb, hqb3_z]
    have hm_big : 121 * (p : ℤ) * (q : ℤ) ≤ (m : ℤ) := by
      have hm_z : (m : ℤ) = (p : ℤ) * (q : ℤ) ^ b := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_left hqb_big (by linarith only [hp_z] : (0 : ℤ) ≤ p)
      linarith only [hm_z, hmul]
    nlinarith only [hcontra, hqm, hm_big, hq_121, hp_z]
  · have hprimes : ∀ r ∈ n.primeFactors, p + 2 ≤ r := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      have hro := hno.of_dvd_nat hrd
      have hp_odd := hp.eq_two_or_odd.resolve_left (by omega)
      have hr_ge : p ≤ r := by by_contra h; exact hsmall ⟨r, hr, by omega⟩
      have hrp_ne : r ≠ p := by
        intro h
        rw [h] at hrd
        have hpm : p ∣ m := hm ▸ dvd_mul_right p (q ^ b)
        have hp12 : p ∣ 12 := (Nat.dvd_add_right hrd).mp hpm
        have hp12_le : p ≤ 12 := Nat.le_of_dvd (by decide) hp12
        have hp11_eq : p = 11 := by clear hm_ge hm_tot hφ hσ hm hn0 hsmall hcop; omega
        rw [hp11_eq] at hp12
        exact absurd hp12 (by decide)
      have hro' := Nat.odd_iff.mp hro
      clear hm_ge hm_tot hφ hσ hm hn0 hsmall hcop
      omega
    have hmul_tot : p ^ 3 * m.totient ≥ (p - 1) * (p ^ 2 - 1) * m := by
      have h1 : (p ^ 2 - 1) * q ≤ p ^ 2 * (q - 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ p ^ 2 by nlinarith [hp11]]
        nlinarith [hqp2]
      have hmul : q * (p ^ 3 * m.totient) ≥ q * ((p - 1) * (p ^ 2 - 1) * m) := by
        calc q * (p ^ 3 * m.totient) = p ^ 2 * (p * q * m.totient) := by ring
          _ = p ^ 2 * ((p - 1) * (q - 1) * m) := by rw [hm_tot]
          _ = (p - 1) * m * (p ^ 2 * (q - 1)) := by ring
          _ ≥ (p - 1) * m * ((p ^ 2 - 1) * q) := Nat.mul_le_mul_left _ h1
          _ = q * ((p - 1) * (p ^ 2 - 1) * m) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hq.pos
    have hgap_q := sq_add_one_pow_gap hp11
    have hgap_z : ((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (p : ℤ) ^ 4 * 4 <
        (p : ℤ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) -
          ((p ^ 2 - 1 : ℕ) : ℤ)) := by
      exact_mod_cast hgap_q
    have h12_bound : 48 * (p : ℤ) ^ 4 < ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) := by
      have hp2_ge : (120 : ℤ) ≤ ((p ^ 2 - 1 : ℕ) : ℤ) := by
        have hp_z : (11 : ℤ) ≤ p := by exact_mod_cast hp11
        have hp2_1 : 1 ≤ p ^ 2 := by nlinarith only [hp11]
        rw [Nat.cast_sub hp2_1]; push_cast; nlinarith only [hp_z]
      have hm_z : (p : ℤ) ^ 7 ≤ (m : ℤ) := by exact_mod_cast hm_ge
      have hp4 : (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 7 := pow_le_pow_right₀ (by omega) (by omega)
      have hp4_pos : (0 : ℤ) < (p : ℤ) ^ 4 := by positivity
      nlinarith only [hp2_ge, hm_z, hp4, hp4_pos]
    have hgap : (p ^ 2 - 1) ^ (p + 2) * n ≤ p ^ (2 * (p + 2)) * n.totient := by
      have hnm : (n : ℤ) = (m : ℤ) - 12 := by simp [m]
      have hpn : (n.totient : ℤ) = (m.totient : ℤ) - 12 := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) hφ; push_cast at h; linarith only [h]
      have hmt : ((p - 1 : ℕ) : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) ≤ (p : ℤ) ^ 3 * (m.totient : ℤ) := by
        exact_mod_cast hmul_tot
      have hmt4 : 4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) ≤
          4 * (p : ℤ) ^ 4 * (m.totient : ℤ) := by
        have hp0 : (0 : ℤ) ≤ 4 * (p : ℤ) := by positivity
        have h := mul_le_mul_of_nonneg_left hmt hp0
        linarith only [h]
      have hP2R_pos : (0 : ℤ) < (p : ℤ) ^ (2 * (p + 2)) := by positivity
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      have hdiff_m : ((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (p : ℤ) ^ 4 * 4 * (m : ℤ) ≤
          (p : ℤ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) -
            ((p ^ 2 - 1 : ℕ) : ℤ)) * (m : ℤ) :=
        mul_le_mul_of_nonneg_right hgap_z.le hm0
      have h48 : 48 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) ≤
          (p : ℤ) ^ (2 * (p + 2)) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) := by
        have h := mul_le_mul_of_nonneg_left h12_bound.le hP2R_pos.le
        linarith only [h]
      have hLHS_le : 4 * (p : ℤ) ^ 4 * (((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (n : ℤ)) ≤
          ((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (p : ℤ) ^ 4 * 4 * (m : ℤ) := by
        have hnonneg : (0 : ℤ) ≤ 4 * (p : ℤ) ^ 4 * ((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) := by positivity
        have hle_nm : (n : ℤ) ≤ (m : ℤ) := by linarith only [hnm]
        have h := mul_le_mul_of_nonneg_left hle_nm hnonneg
        linarith only [h]
      have hRHS_eq1 : (p : ℤ) ^ (2 * (p + 2)) *
          (4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) - ((p ^ 2 - 1 : ℕ) : ℤ)) * (m : ℤ) =
          (p : ℤ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ)) -
          (p : ℤ) ^ (2 * (p + 2)) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) := by ring
      have hRHS_le : (p : ℤ) ^ (2 * (p + 2)) * (4 * ((p - 1 : ℕ) : ℤ) * (p : ℤ) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ)) -
          (p : ℤ) ^ (2 * (p + 2)) * ((p ^ 2 - 1 : ℕ) : ℤ) * (m : ℤ) ≤
          4 * (p : ℤ) ^ 4 * ((p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ)) := by
        have hmul_mt := mul_le_mul_of_nonneg_left hmt4 hP2R_pos.le
        have hre1 : (p : ℤ) ^ (2 * (p + 2)) * (4 * (p : ℤ) ^ 4 * (m.totient : ℤ)) =
            4 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) * (m.totient : ℤ) := by ring
        have hre2 : 4 * (p : ℤ) ^ 4 * ((p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ)) =
            4 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ) := by ring
        have hsub : 4 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) * (m.totient : ℤ) -
            48 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) =
            4 * (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ) := by
          rw [hpn]; ring
        rw [hre1] at hmul_mt
        rw [hre2]
        linarith only [hmul_mt, h48, hsub]
      have hstep : 4 * (p : ℤ) ^ 4 * (((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (n : ℤ)) ≤
          4 * (p : ℤ) ^ 4 * ((p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ)) := by
        linarith only [hLHS_le, hdiff_m, hRHS_eq1, hRHS_le]
      have hp4_pos : (0 : ℤ) < 4 * (p : ℤ) ^ 4 := by positivity
      have hfin_z : ((p ^ 2 - 1 : ℕ) : ℤ) ^ (p + 2) * (n : ℤ) ≤
          (p : ℤ) ^ (2 * (p + 2)) * (n.totient : ℤ) :=
        le_of_mul_le_mul_left hstep hp4_pos
      exact_mod_cast hfin_z
    exact no_shift_one_prime_bernoulli hp hq (by omega) hpq hb3 (by omega) hm hφ hσ hn0 hprimes hgap

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1.H4 := by
  intro h1 h2 h3 n hno hA hcard hlen4 hlen5 h8 hφ8 hj1 hshape
  have hA' := hA
  obtain ⟨_, hn1, hφ, hσ⟩ := hA
  have hn0 : n ≠ 0 := by omega
  rcases hshape with ⟨p, e, hp, hpo, _, he5, hpe⟩ |
    ⟨p, q, a, b, hp, hq, hpq, hp4, hq4, ha, hb, hab, hm⟩
  · by_cases hp3 : p = 3
    · subst hp3
      exact no_shift_three_power he5 hpe hφ hσ
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        rcases hpo with ⟨t, ht⟩
        omega
      have hc2 : 1 < n.primeFactors.card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hc2
      rw [Nat.mem_primeFactors] at hq₁ hq₂
      exact no_shift_prime_power hp hp5 (by omega) hpe hφ hσ hn0
        hq₁.1 hq₂.1 hne hq₁.2.1 hq₂.2.1
  · by_cases hp3 : p = 3
    · subst hp3
      have hq7 : 7 ≤ q := by
        have := hq.two_le; omega
      by_cases ha2 : 2 ≤ a
      · exact no_shift_nine_dvd_cand hq hq7 ha2 hb hab hm hφ hσ
      · have ha1 : a = 1 := by omega
        subst ha1
        rw [pow_one] at hm
        exact no_shift_three_qb hno hq hq7 (by omega) hm hφ hσ hcard hlen4
    · have hp7 : 7 ≤ p := by
        have := hp.two_le; omega
      have hnot3 : ¬ 3 ∣ n := not_three_dvd_of_seven_le hp hq hp7 hpq hp4 hq4 ha hb hab hm hφ hn0
      by_cases ha1 : a = 1
      · subst ha1
        rw [pow_one] at hm
        have hb3 : 3 ≤ b := by omega
        by_cases hp7_eq : p = 7
        · subst hp7_eq
          exact no_shift_seven_qb hno hq (by omega) hq4 hb3 hm hφ hσ hnot3
        · have hp11 : 11 ≤ p := by omega
          have hqp2 := lt_sq_of_one_prime hno hp hq hp11 hpq hb3 hm hφ hσ
          exact h1 n p q b hno hA' hcard hlen4 hlen5 h8 hφ8 hj1 hnot3 hp hq hp11 hpq hqp2 hp4 hq4 hb3 hm
      · by_cases hb1 : b = 1
        · subst hb1
          rw [pow_one] at hm
          exact h2 n p q a hno hA' hcard hlen4 hlen5 h8 hφ8 hj1 hnot3 hp hq hp7 hpq hp4 hq4 (by omega) hm
        · exact h3 n p q a b hno hA' hcard hlen4 hlen5 h8 hφ8 hj1 hnot3 hp hq hp7 hpq hp4 hq4
            (by omega) (by omega) hm

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2
