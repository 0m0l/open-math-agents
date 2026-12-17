import OMAStatements.S_oeis_a273379
import Mathlib

namespace OMA.P_oeis_a273379

open OMA.S_oeis_a273379

private theorem divisors_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  simp [Nat.divisors_prime_pow hp]

/-- For factors at least 17, each prime occurrence costs a factor of at least 17
in the number, and increases the divisor count by a factor of at most 2. -/
private theorem large_prime_bound (m : ℕ) (hm : 0 < m)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → 17 ≤ p) :
    ∃ e : ℕ, 17 ^ e ≤ m ∧ m.divisors.card ≤ 2 ^ e := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨0, by simp⟩
  | prime_pow_mul a p k hp hpa hk ih =>
      have ha : 0 < a := by
        by_contra! h
        have : a = 0 := by omega
        simp [this] at hm
      have hpa' : 17 ≤ p := hlarge p hp
        ((dvd_pow_self p hk.ne').trans (dvd_mul_right _ _))
      obtain ⟨e, he, hτ⟩ := ih ha (fun q hq hd =>
        hlarge q hq (hd.trans (dvd_mul_left _ _)))
      refine ⟨k + e, ?_, ?_⟩
      · rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hpa' _) he
      · rw [(hp.coprime_pow_of_not_dvd hpa).symm.card_divisors_mul,
          divisors_prime_power hp, pow_add]
        exact Nat.mul_le_mul (Nat.succ_le_of_lt k.lt_two_pow_self) hτ

/-- Maximize over the exponents of the listed small primes. At each step
`budget` bounds the residual factor after the powers already considered. -/
private def divisorBound : List ℕ → ℕ → ℕ
  | [], budget => 2 ^ Nat.log 17 budget
  | p :: ps, budget =>
      (Finset.range (Nat.log p budget + 1)).sup fun e =>
        (e + 1) * divisorBound ps (budget / p ^ e)

private theorem divisors_le_bound (ps : List ℕ) (m budget : ℕ) (hm : 0 < m)
    (hbudget : m ≤ budget) (hprimes : ∀ p ∈ ps, Nat.Prime p)
    (hcovered : ∀ p : ℕ, p.Prime → p ∣ m → p < 17 → p ∈ ps) :
    m.divisors.card ≤ divisorBound ps budget := by
  induction ps generalizing m budget with
  | nil =>
      obtain ⟨e, he, hτ⟩ := large_prime_bound m hm (fun p hp hd => by
        by_contra! hh
        simpa using hcovered p hp hd hh)
      exact hτ.trans (Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide)
        (he.trans hbudget)))
  | cons p ps ih =>
      have hp : p.Prime := hprimes p (by simp)
      obtain ⟨k, a, hpa, hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
      have ha : 0 < a := by
        by_contra! h
        have : a = 0 := by omega
        simp [hm_eq, this] at hm
      have hpow : 0 < p ^ k := pow_pos hp.pos _
      have hpow_le : p ^ k ≤ budget :=
        (Nat.le_of_dvd hm (hm_eq ▸ dvd_mul_right (p ^ k) a)).trans hbudget
      have ha_le : a ≤ budget / p ^ k := (Nat.le_div_iff_mul_le hpow).2
        (by simpa [hm_eq, mul_comm] using hbudget)
      have hτ := ih a (budget / p ^ k) ha ha_le
        (fun q hq => hprimes q (List.mem_cons_of_mem _ hq)) (fun q hq hd hlt => by
          have hqa : q ≠ p := by
            rintro rfl
            exact hpa hd
          have hd' : q ∣ m := hm_eq ▸ hd.trans (dvd_mul_left a (p ^ k))
          exact (List.mem_cons.mp (hcovered q hq hd' hlt)).resolve_left hqa)
      rw [hm_eq, (hp.coprime_pow_of_not_dvd hpa).symm.card_divisors_mul,
        divisors_prime_power hp, divisorBound]
      have hk : k ∈ Finset.range (Nat.log p budget + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpow_le))
      exact (Nat.mul_le_mul_left _ hτ).trans
        (Finset.le_sup (f := fun e => (e + 1) * divisorBound ps (budget / p ^ e)) hk)

private theorem small_prime_list {p : ℕ} (hp : p.Prime) (hlt : p < 17) :
    p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
  interval_cases p <;> first | decide | norm_num at hp

private theorem listed_primes (p : ℕ) (hp : p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ)) :
    p.Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem witness_factors : (107442720 : ℕ).primeFactors = {2, 3, 5, 7, 11, 17, 19} := by
  decide +kernel

private theorem witness_divisors : (107442720 : ℕ).divisors.card = 768 := by
  rw [Nat.card_divisors (by decide), witness_factors]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem search_bound : divisorBound [2, 3, 5, 7, 11, 13] 107442720 ≤ 768 := by
  decide +kernel

private theorem witness_largely_composite : LargelyComposite 107442720 := by
  refine ⟨by decide, fun m hm hlt => ?_⟩
  rw [witness_divisors]
  exact (divisors_le_bound _ m _ hm hlt.le listed_primes
    (fun p hp _ hsmall => small_prime_list hp hsmall)).trans search_bound

private theorem two_consecutive : ConsecutivePrimes 13 17 ∧ ConsecutivePrimes 17 19 := by
  constructor
  · refine ⟨by decide, by decide, by decide, fun t ht hlo hhi => ?_⟩
    interval_cases t <;> norm_num at ht
  · refine ⟨by decide, by decide, by decide, fun t ht hlo hhi => ?_⟩
    interval_cases t
    norm_num at ht

end OMA.P_oeis_a273379

open OMA.P_oeis_a273379 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273379.main := by
  refine ⟨107442720, 13, 17, 19, witness_largely_composite, two_consecutive.1,
    two_consecutive.2, by decide, by decide, by decide, fun t ht hd => ?_⟩
  have h : t ∈ (107442720 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨ht, hd, by decide⟩
  rw [witness_factors] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega
