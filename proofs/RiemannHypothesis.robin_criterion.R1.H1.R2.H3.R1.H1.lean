import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R2_H3_R1
import Mathlib

/-!
# Proof of the Alaoglu–Erdős (1944) Structural Theorem for Colossally Abundant Integers

Proves `OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2_H3_R1.H1`: every colossally abundant
integer `m > 5040` with `4 ≤ m.primeFactors.card` and tangent exponent `e ∈ (0, 1/28]` has prime
support `Nat.primesLE P` (`P = m.primeFactors.max' ≥ 7`), obeys the two-sided prime-power exponent
bounds at every prime, and admits the exact Euler-product and logarithmic decompositions.
-/

namespace AlaogluErdosCA

open Real Finset
open scoped ArithmeticFunction.sigma

lemma sigma_prime_pow_real (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℝ) = ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1) := by
  have h1 : σ 1 (p ^ a) = ∑ i ∈ range (a + 1), p ^ i := by
    simpa [pow_one] using ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := a) hp
  have h2 : (σ 1 (p ^ a) : ℝ) = ∑ i ∈ range (a + 1), (p : ℝ) ^ i := by
    exact_mod_cast h1
  rw [h2]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hgeom : (∑ i ∈ range (a + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) = (p : ℝ) ^ (a + 1) - 1 :=
    geom_sum_mul (p : ℝ) (a + 1)
  rw [eq_div_iff (by linarith : (p : ℝ) - 1 ≠ 0)]
  exact hgeom

lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm]
  apply Finset.prod_congr rfl
  intro p hp
  have h1 := ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := m.factorization p)
    (Nat.prime_of_mem_primeFactors hp)
  simpa [pow_one] using h1.symm

lemma split_prime_power {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    ∃ m' : ℕ, 0 < m' ∧ Nat.Coprime p m' ∧ m = p ^ m.factorization p * m' := by
  let a := m.factorization p
  have hdvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  let m' := m / p ^ a
  have hmul : p ^ a * m' = m := Nat.mul_div_cancel' hdvd
  have hm'_pos : 0 < m' := by
    by_contra h0
    have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm'0, mul_zero] at hmul
    exact hm hmul.symm
  have hnot : ¬ p ∣ m' := by
    intro hpm
    have hpow : p ^ (a + 1) ∣ m := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (p ^ a) hpm
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hpow
    omega
  exact ⟨m', hm'_pos, (hp.coprime_iff_not_dvd).mpr hnot, hmul.symm⟩

lemma ca_step_ratio {m p b c : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    (hb : b = m.factorization p) :
    (σ 1 (p ^ c) : ℝ) / ((p ^ c : ℕ) : ℝ) / (((p ^ c : ℕ) : ℝ) ^ e) ≤
      (σ 1 (p ^ b) : ℝ) / ((p ^ b : ℕ) : ℝ) / (((p ^ b : ℕ) : ℝ) ^ e) := by
  obtain ⟨m', hm'_pos, hcop, hmul⟩ := split_prime_power hm.ne' hp
  rw [← hb] at hmul
  have hcop_b : Nat.Coprime (p ^ b) m' := hcop.pow_left b
  have hcop_c : Nat.Coprime (p ^ c) m' := hcop.pow_left c
  let k := p ^ c * m'
  have hk_pos : 0 < k := Nat.mul_pos (pow_pos hp.pos c) hm'_pos
  have hk_ineq := hmax k hk_pos
  have hsig_m : σ 1 m = σ 1 (p ^ b) * σ 1 m' := by
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_b]
  have hsig_k : σ 1 k = σ 1 (p ^ c) * σ 1 m' :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_c
  have hm'_rpos : (0 : ℝ) < m' := by exact_mod_cast hm'_pos
  have hsig_m'_pos : (0 : ℝ) < σ 1 m' := by
    have : 0 < σ 1 m' := by rw [ArithmeticFunction.sigma_pos_iff]; exact hm'_pos
    exact_mod_cast this
  have hfactor_pos : (0 : ℝ) < (σ 1 m' : ℝ) / (m' : ℝ) / ((m' : ℝ) ^ e) := by positivity
  have hmul_k : (σ 1 k : ℝ) / k / (k : ℝ) ^ e =
      ((σ 1 (p ^ c) : ℝ) / ((p ^ c : ℕ) : ℝ) / (((p ^ c : ℕ) : ℝ) ^ e)) *
      ((σ 1 m' : ℝ) / (m' : ℝ) / ((m' : ℝ) ^ e)) := by
    rw [hsig_k]
    have hk_cast : (k : ℝ) = ((p ^ c : ℕ) : ℝ) * (m' : ℝ) := by exact_mod_cast rfl
    rw [hk_cast, Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    ring
  have hmul_m : (σ 1 m : ℝ) / m / (m : ℝ) ^ e =
      ((σ 1 (p ^ b) : ℝ) / ((p ^ b : ℕ) : ℝ) / (((p ^ b : ℕ) : ℝ) ^ e)) *
      ((σ 1 m' : ℝ) / (m' : ℝ) / ((m' : ℝ) ^ e)) := by
    rw [hsig_m]
    have hm_cast : (m : ℝ) = ((p ^ b : ℕ) : ℝ) * (m' : ℝ) := by exact_mod_cast hmul
    rw [hm_cast, Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    ring
  rw [hmul_k, hmul_m] at hk_ineq
  exact le_of_mul_le_mul_right hk_ineq hfactor_pos

lemma ca_upper_bound {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤
      (p : ℝ) ^ (1 + e) := by
  set a := m.factorization p
  have h := ca_step_ratio (c := a + 1) hm hp hmax rfl
  rw [sigma_prime_pow_real p hp (a + 1), sigma_prime_pow_real p hp a] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ a := by positivity
  have hpa1_pos : (0 : ℝ) < (p : ℝ) ^ (a + 1) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero a)
    linarith
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (1 + e) := Real.rpow_pos_of_pos hp0 (1 + e)
  have hrpow_split : (((p ^ (a + 1) : ℕ) : ℝ) ^ e) = (((p ^ a : ℕ) : ℝ) ^ e) * (p : ℝ) ^ e := by
    have hcast : ((p ^ (a + 1) : ℕ) : ℝ) = ((p ^ a : ℕ) : ℝ) * (p : ℝ) := by
      push_cast [pow_succ]; rfl
    rw [hcast, Real.mul_rpow (by positivity) hp0.le]
  have hrpow_a_pos : (0 : ℝ) < (((p ^ a : ℕ) : ℝ) ^ e) :=
    Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos a) e
  rw [hrpow_split] at h
  have h1 : (((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ a * (p : ℝ)) / (p : ℝ) ^ e ≤
      (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ a := by
    have hL : (((p : ℝ) ^ (a + 1 + 1) - 1) / ((p : ℝ) - 1)) / ((p ^ (a + 1) : ℕ) : ℝ) /
          ((((p ^ a : ℕ) : ℝ) ^ e) * (p : ℝ) ^ e) =
        ((((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ a * (p : ℝ)) / (p : ℝ) ^ e) /
          (((p ^ a : ℕ) : ℝ) ^ e) := by
      push_cast [pow_succ]; ring
    have hR : (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1)) / ((p ^ a : ℕ) : ℝ) /
          (((p ^ a : ℕ) : ℝ) ^ e) =
        ((((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ a) /
          (((p ^ a : ℕ) : ℝ) ^ e) := by
      push_cast; ring
    rw [hL, hR] at h
    exact (div_le_div_iff_of_pos_right hrpow_a_pos).mp h
  have h2 : ((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) * (p : ℝ) ^ e) ≤ (p : ℝ) ^ (a + 1) - 1 := by
    have hfac : (0 : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ a := by positivity
    have hL : (((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ a * (p : ℝ)) / (p : ℝ) ^ e =
        (((p : ℝ) ^ (a + 2) - 1) / ((p : ℝ) * (p : ℝ) ^ e)) / (((p : ℝ) - 1) * (p : ℝ) ^ a) := by
      field_simp
    have hR : (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ a =
        ((p : ℝ) ^ (a + 1) - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ a) := by
      field_simp
    rw [hL, hR] at h1
    exact (div_le_div_iff_of_pos_right hfac).mp h1
  have h1e : (p : ℝ) * (p : ℝ) ^ e = (p : ℝ) ^ (1 + e) := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  rw [h1e, div_le_iff₀ hpe_pos] at h2
  rw [div_le_iff₀ hpa1_pos]
  linarith

lemma ca_lower_bound {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (ha : 1 ≤ m.factorization p)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (p : ℝ) ^ (1 + e) ≤
      ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1) := by
  set a := m.factorization p with ha_def
  obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h := ca_step_ratio (b := b + 1) (c := b) hm hp hmax (hb.symm.trans ha_def)
  rw [hb]
  rw [sigma_prime_pow_real p hp b, sigma_prime_pow_real p hp (b + 1)] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpb_pos : (0 : ℝ) < (p : ℝ) ^ b := by positivity
  have hpb1_pos : (0 : ℝ) < (p : ℝ) ^ (b + 1) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (b + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero b)
    linarith
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (1 + e) := Real.rpow_pos_of_pos hp0 (1 + e)
  have hrpow_split : (((p ^ (b + 1) : ℕ) : ℝ) ^ e) = (((p ^ b : ℕ) : ℝ) ^ e) * (p : ℝ) ^ e := by
    have hcast : ((p ^ (b + 1) : ℕ) : ℝ) = ((p ^ b : ℕ) : ℝ) * (p : ℝ) := by
      push_cast [pow_succ]; rfl
    rw [hcast, Real.mul_rpow (by positivity) hp0.le]
  have hrpow_b_pos : (0 : ℝ) < (((p ^ b : ℕ) : ℝ) ^ e) :=
    Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos b) e
  rw [hrpow_split] at h
  have h1 : (((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ b ≤
      (((p : ℝ) ^ (b + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ b * (p : ℝ)) / (p : ℝ) ^ e := by
    have hL : (((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) - 1)) / ((p ^ b : ℕ) : ℝ) /
          (((p ^ b : ℕ) : ℝ) ^ e) =
        ((((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ b) /
          (((p ^ b : ℕ) : ℝ) ^ e) := by
      push_cast; ring
    have hR : (((p : ℝ) ^ (b + 1 + 1) - 1) / ((p : ℝ) - 1)) / ((p ^ (b + 1) : ℕ) : ℝ) /
          ((((p ^ b : ℕ) : ℝ) ^ e) * (p : ℝ) ^ e) =
        ((((p : ℝ) ^ (b + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ b * (p : ℝ)) / (p : ℝ) ^ e) /
          (((p ^ b : ℕ) : ℝ) ^ e) := by
      push_cast [pow_succ]; ring
    rw [hL, hR] at h
    exact (div_le_div_iff_of_pos_right hrpow_b_pos).mp h
  have h2 : (p : ℝ) ^ (b + 1) - 1 ≤ ((p : ℝ) ^ (b + 2) - 1) / ((p : ℝ) * (p : ℝ) ^ e) := by
    have hfac : (0 : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ b := by positivity
    have hL : (((p : ℝ) ^ (b + 1) - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ b =
        ((p : ℝ) ^ (b + 1) - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ b) := by
      field_simp
    have hR : (((p : ℝ) ^ (b + 2) - 1) / ((p : ℝ) - 1)) / ((p : ℝ) ^ b * (p : ℝ)) / (p : ℝ) ^ e =
        (((p : ℝ) ^ (b + 2) - 1) / ((p : ℝ) * (p : ℝ) ^ e)) / (((p : ℝ) - 1) * (p : ℝ) ^ b) := by
      field_simp
    rw [hL, hR] at h1
    exact (div_le_div_iff_of_pos_right hfac).mp h1
  have h1e : (p : ℝ) * (p : ℝ) ^ e = (p : ℝ) ^ (1 + e) := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  rw [h1e, le_div_iff₀ hpe_pos] at h2
  rw [le_div_iff₀ hpb1_pos]
  linarith

theorem alaoglu_erdos_H1 :
    OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2_H3_R1.H1 := by
  intro m hm hcard e he0 _he28 hmax
  have hm_pos : 0 < m := by omega
  have hm_ne0 : m ≠ 0 := hm_pos.ne'
  have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let P := m.primeFactors.max' hne
  have hP_mem : P ∈ m.primeFactors := Finset.max'_mem m.primeFactors hne
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP7 : 7 ≤ P := by
    by_contra hlt
    have hsub : m.primeFactors ⊆ {2, 3, 5} := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle : p ≤ P := Finset.le_max' m.primeFactors p hp
      have hlt7 : p < 7 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases p <;> (try omega) <;> exact absurd hpr (by decide)
    have hle3 : m.primeFactors.card ≤ 3 := (Finset.card_le_card hsub).trans (by decide)
    omega
  have hnot_mem_ge : ∀ q : ℕ, q.Prime → q ∉ m.primeFactors → 1 + 1 / (q : ℝ) ≤ (q : ℝ) ^ e := by
    intro q hq hqn
    have hq0 : m.factorization q = 0 := by
      by_contra hnz
      exact hqn (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    have hub := ca_upper_bound hm_pos hq hmax
    rw [hq0] at hub
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hq_pos : (0 : ℝ) < q := by linarith
    have hsimp : ((q : ℝ) ^ (0 + 2) - 1) / ((q : ℝ) ^ (0 + 1) - 1) = (q : ℝ) + 1 := by
      have hne1 : (q : ℝ) ^ (0 + 1) - 1 ≠ 0 := by
        simp only [zero_add, pow_one]; linarith
      rw [div_eq_iff hne1]
      ring
    rw [hsimp, Real.rpow_add hq_pos, Real.rpow_one] at hub
    have hdiv : ((q : ℝ) + 1) / (q : ℝ) ≤ (q : ℝ) ^ e := by
      rw [div_le_iff₀ hq_pos]; linarith
    have heq : 1 + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) := by field_simp
    rw [heq]
    exact hdiv
  have hmem_le : ∀ p ∈ m.primeFactors, (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have ha1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hlb := ca_lower_bound hm_pos hpr ha1 hmax
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hpa_ge : (p : ℝ) ≤ (p : ℝ) ^ m.factorization p := by
      simpa using pow_le_pow_right₀ hp1.le ha1
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p - 1 := by linarith
    have hle_p1 : ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ m.factorization p - 1) ≤
        (p : ℝ) + 1 := by
      rw [div_le_iff₀ hden_pos]
      rw [pow_succ]
      nlinarith
    have hcomb : (p : ℝ) ^ (1 + e) ≤ (p : ℝ) + 1 := hlb.trans hle_p1
    rw [Real.rpow_add hp_pos, Real.rpow_one] at hcomb
    have hdiv : (p : ℝ) ^ e ≤ ((p : ℝ) + 1) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; linarith
    have heq : 1 + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by field_simp
    rw [heq]
    exact hdiv
  have hsupp : m.primeFactors = Nat.primesLE P := by
    ext q
    rw [Nat.mem_primesLE]
    constructor
    · intro hq
      exact ⟨Finset.le_max' m.primeFactors q hq, Nat.prime_of_mem_primeFactors hq⟩
    · rintro ⟨hqle, hqpr⟩
      by_contra hqn
      have hq_lt_P : q < P := by
        rcases eq_or_lt_of_le hqle with rfl | hlt
        · exact absurd hP_mem hqn
        · exact hlt
      have hq_r : (q : ℝ) < (P : ℝ) := by exact_mod_cast hq_lt_P
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqpr.pos
      have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP_pr.pos
      have h1 := hnot_mem_ge q hqpr hqn
      have h2 := hmem_le P hP_mem
      have h3 : (q : ℝ) ^ e < (P : ℝ) ^ e := Real.rpow_lt_rpow hq_pos.le hq_r he0
      have h4 : 1 + 1 / (P : ℝ) < 1 + 1 / (q : ℝ) := by
        have := one_div_lt_one_div_of_lt hq_pos hq_r
        linarith
      linarith
  refine ⟨P, hP_pr, hP7, hsupp, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp_mem : p ∈ m.primeFactors := by rwa [hsupp]
    have hpr := Nat.prime_of_mem_primeFactors hp_mem
    have ha1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    exact ⟨ha1, ca_upper_bound hm_pos hpr hmax, ca_lower_bound hm_pos hpr ha1 hmax⟩
  · intro q hq hqP
    have hqn : q ∉ m.primeFactors := by
      rw [hsupp, Nat.mem_primesLE]
      omega
    exact hnot_mem_ge q hq hqn
  · have hsig_prod : (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors, (σ 1 (p ^ m.factorization p) : ℝ) := by
      exact_mod_cast sigma_eq_prod_primeFactors hm_ne0
    have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) := by
      have := Nat.prod_primeFactors_pow_factorization hm_ne0
      exact_mod_cast this
    rw [hsig_prod, hm_prod, ← Finset.prod_div_distrib, hsupp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    rw [sigma_prime_pow_real p hpr (m.factorization p)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    have hpa_ne : (p : ℝ) ^ m.factorization p ≠ 0 := by positivity
    have hpa1_ne : (p : ℝ) ^ (m.factorization p + 1) ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    ring
  · have hm_prod : (m : ℝ) = ∏ p ∈ Nat.primesLE P, ((p : ℝ) ^ m.factorization p) := by
      have := Nat.prod_primeFactors_pow_factorization hm_ne0
      rw [hsupp] at this
      exact_mod_cast this
    rw [hm_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      exact Real.log_pow (p : ℝ) (m.factorization p)
    · intro p hp
      have hpr := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      positivity

end AlaogluErdosCA

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2_H3_R1.H1 :=
  AlaogluErdosCA.alaoglu_erdos_H1
