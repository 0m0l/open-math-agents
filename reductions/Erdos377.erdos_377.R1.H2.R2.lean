import OMAReductions.R_Erdos377_erdos_377_R1
import Mathlib

/-!
# Pure-Nat Kummer-Shell and Boundary-Cutoff Reduction for Erdos Problem 377

Target: `OMA.R_Erdos377_erdos_377_R1.H2` (upstream R1 reduction by @Oceanswave; R1.H1 merged).

This reduction strengthens the cleared-denominator pure-`ℕ` core of Erdos Problem 377 in four
directions without introducing any real logarithms, Chebyshev bounds, or `centralBinom` in the
remaining obligations:

1. `Theory377` (frozen `Factorial.lean`, SHA256 `75fbe84be06f58a462ea837a377d3ed453e2ef94dc89de8202e177e05a20192d`):
   proves the general pure-`ℕ` factorial tail bound `tail_bound` showing that for any `h >= 1`
   and any finite set `S` of primes `p <= n` with `n < p ^ h` dividing a common multiple `P`,
   `∑ p ∈ S, P / p <= 2 * h * P`, together with Kummer's no-carry theorem `no_carry` and
   top-digit forbidden-band gap `gap`.
2. `Bridge377`: proves `two_dvd_centralBinom` (eliminating `p = 2` unconditionally), the exact
   decidable bounded-carry characterization `not_dvd_centralBinom_iff_no_carry`, universal
   elimination of upper-half sawtooth shells `dvd_centralBinom_of_upper_half_shell`
   (`{n / p ^ k} >= 1 / 2`), the base-`p` allowed-predecessor identity `allowed_pred_identity`,
   and cleared-denominator primorial scaling `cleared_sum_scale`.
3. `OMA.R_Erdos377_erdos_377_R1_H2_R2.main`: eliminates `p = 2` and all primes `p > n ^ (1 / 4)`
   (the entire `k = 1, 2, 3` shells, at uniform cost `<= 8 * P` via `tail_bound n 4`), eliminates
   `Nat.centralBinom` completely in favor of pure bounded base-`p` Kummer carry tests, and splits
   the remaining primes `3 <= p <= n ^ (1 / 4)` at the exact boundary-asymptotic threshold
   `Y(n) = 2 ^ (Nat.log 2 (Nat.log 2 n) ^ 12)` (whose natural logarithm exceeds `(log log n) ^ 12`
   for all sufficiently large `n`):
   - `H1`: small primes `p <= Y(n)` (the genuinely open core of Erdos Problem 377);
   - `H2`: boundary-regime primes `Y(n) < p <= n ^ (1 / 4)` (whose uniform all-order asymptotic
     expansion around `gamma_0` is established on paper via Stechkin, Vaughan, and Fejer).

Modules: `Theory377` (agent_theoretical) and `Bridge377` / `OMA.R_Erdos377_erdos_377_R1_H2_R2`
(agent_independent).
-/

namespace Theory377

open Finset

/-- Kummer in the no-carry direction. See also gblacher2, A129515 R1. -/
theorem no_carry {n p : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n.centralBinom)
    (i : ℕ) (hi : 0 < i) : 2 * (n % p ^ i) < p ^ i := by
  by_contra! hle
  apply h
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n) + i + 1 by omega)]
  apply Finset.card_pos.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, ?_⟩⟩
  simpa only [two_mul] using hle

theorem gap {n p : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n.centralBinom)
    (i : ℕ) (hi : 0 < i) (hgt : n < p ^ i) : 2*n < p ^ i := by
  simpa only [Nat.mod_eq_of_lt hgt] using no_carry hp h i hi

/-- Folding the floor terms into a factorial bounds all primes above any root
without logarithms, dyadic decomposition or a prime counting theorem. -/
theorem floor_sum_le (n h : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n ∧ n < p ^ h) :
    (∑ p ∈ S, n / p) ≤ h * n := by
  by_cases hem : S.Nonempty
  · obtain ⟨q,hq⟩ := hem
    have hn : 1 < n := (hs q hq).1.one_lt.trans_le (hs q hq).2.1
    have hsub : S ⊆ n.factorial.primeFactors := by
      intro p hp
      obtain ⟨hpri,hle,_⟩ := hs p hp
      exact Nat.mem_primeFactors.mpr
        ⟨hpri, hpri.dvd_factorial.mpr hle, Nat.factorial_ne_zero n⟩
    have hd : (∏ p ∈ S, p ^ (n / p)) ∣ n.factorial := by
      calc
        _ ∣ ∏ p ∈ S, p ^ n.factorial.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          apply Nat.pow_dvd_pow
          rw [Nat.factorization_factorial (hs p hp).1
            (show Nat.log p n < Nat.log p n + 2 by omega)]
          have hl := Finset.single_le_sum (f := fun i => n / p ^ i)
            (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n + 2) by
              exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          simpa only [pow_one] using hl
        _ ∣ ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = n.factorial := (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)).symm
    apply (Nat.pow_le_pow_iff_right hn).mp
    calc
      _ = ∏ p ∈ S, n ^ (n / p) := (Finset.prod_pow_eq_pow_sum S (fun p => n / p) n).symm
      _ ≤ ∏ p ∈ S, (p ^ (n / p)) ^ h := by
        apply Finset.prod_le_prod'
        intro p hp
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (hs p hp).2.2.le _
      _ = (∏ p ∈ S, p ^ (n / p)) ^ h := Finset.prod_pow S h _
      _ ≤ (n ^ n) ^ h := Nat.pow_le_pow_left
        ((Nat.le_of_dvd (Nat.factorial_pos n) hd).trans (Nat.factorial_le_pow n)) h
      _ = n ^ (h * n) := by rw [← pow_mul, Nat.mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem]

theorem tail_bound (n h P : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n ∧ n < p ^ h ∧ p ∣ P) :
    (∑ p ∈ S, P / p) ≤ 2 * h * P := by
  by_cases hn : 0 < n
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ S, (n / p) * (2 * P) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpri,hle,_,hd⟩ := hs p hp
        have hfloor : n ≤ 2 * (p * (n / p)) := by
          have h1 := Nat.mod_lt n hpri.pos
          have h2 := Nat.div_add_mod n p
          have h3 := Nat.le_mul_of_pos_right p (Nat.div_pos hle hpri.pos)
          omega
        calc
          _ ≤ 2 * (p * (n / p)) * (P / p) := Nat.mul_le_mul_right _ hfloor
          _ = (n / p) * (2 * (p * (P / p))) := by ring
          _ = _ := by rw [Nat.mul_div_cancel' hd]
      _ = (∑ p ∈ S, n / p) * (2 * P) := (Finset.sum_mul ..).symm
      _ ≤ h * n * (2 * P) := Nat.mul_le_mul_right _ (floor_sum_le n h S
        (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.1⟩))
      _ = n * (2 * h * P) := by ring
  · have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hn ((hs p hp).1.pos.trans_le (hs p hp).2.1)
    simp [he]

end Theory377

namespace Bridge377

theorem two_dvd_centralBinom {n : ℕ} (hn : 1 ≤ n) : 2 ∣ n.centralBinom := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(2 * k + 1).choose k, ?_⟩
  rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose k.succ = (2 * k + 1).choose k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k.succ by omega] using this
  rw [hsym]
  omega

theorem dvd_centralBinom_of_carry {n p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hcarry : p ^ i ≤ 2 * (n % p ^ i)) : p ∣ n.centralBinom := by
  by_contra hndvd
  have hlt := Theory377.no_carry hp hndvd i hi
  omega

/-- Exact decidable bounded-carry characterization of `¬ p ∣ n.centralBinom`. -/
theorem not_dvd_centralBinom_iff_no_carry {n p : ℕ} (hp : p.Prime) :
    (¬ p ∣ n.centralBinom) ↔
      ∀ i ∈ Finset.Icc 1 (Nat.log p (2 * n)), 2 * (n % p ^ i) < p ^ i := by
  constructor
  · intro h i hi
    exact Theory377.no_carry hp h i (Finset.mem_Icc.mp hi).1
  · intro hall hd
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hd
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (show Nat.log p (n + n) < Nat.log p (n + n) + 1 by omega)] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hrange, hcarry⟩ := Finset.mem_filter.mp hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hrange
    rw [← two_mul] at h2
    have hlt := hall i (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    omega

/-- Universal elimination of every upper-half shell `{n / p ^ k} >= 1 / 2`. -/
theorem dvd_centralBinom_of_upper_half_shell {n p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hlo : m * p ^ k ≤ n) (hmid : (2 * m + 1) * p ^ k ≤ 2 * n)
    (hhi : n < (m + 1) * p ^ k) : p ∣ n.centralBinom := by
  have hdiv : n / p ^ k = m := Nat.div_eq_of_lt_le hlo hhi
  have hmod := Nat.div_add_mod n (p ^ k)
  rw [hdiv, mul_comm (p ^ k) m] at hmod
  have hcarry : p ^ k ≤ 2 * (n % p ^ k) := by nlinarith
  exact dvd_centralBinom_of_carry hp (by omega) hcarry

/-- Exact pure-`ℕ` base-`p` allowed-predecessor identity for odd `p` and `w = m * p ^ j`. -/
theorem allowed_pred_identity {p m j : ℕ} (hp : Odd p) (hm : 1 ≤ m) :
    2 * ((m - 1) * p ^ j + (p ^ j - 1) / 2) + 1 = (2 * m - 1) * p ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hmod : p ^ j % 2 = 1 := Nat.odd_iff.mp hp.pow
  have hdiv : 2 * ((p ^ j - 1) / 2) + 1 = p ^ j := by omega
  rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  linarith [show 2 * (k * p ^ j + (p ^ j - 1) / 2) + 1 =
    2 * k * p ^ j + (2 * ((p ^ j - 1) / 2) + 1) by ring,
    show (2 * k + 1) * p ^ j = 2 * k * p ^ j + p ^ j by ring]

/-- Cleared-denominator primorial scaling from a subset `S ⊆ T` to the full product over `T`. -/
theorem cleared_sum_scale {S T : Finset ℕ} (hsub : S ⊆ T) (hpos : ∀ p ∈ T, 0 < p) {K : ℕ}
    (hS : ∑ p ∈ S, (∏ q ∈ S, q) / p ≤ K * ∏ q ∈ S, q) :
    ∑ p ∈ S, (∏ q ∈ T, q) / p ≤ K * ∏ q ∈ T, q := by
  obtain ⟨Q, hQ⟩ := Finset.prod_dvd_prod_of_subset S T (fun q => q) hsub
  have hcongr : ∑ p ∈ S, (∏ q ∈ T, q) / p = ∑ p ∈ S, ((∏ q ∈ S, q) / p) * Q := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun q => q) hp
    have hp_pos : 0 < p := hpos p (hsub hp)
    rw [hQ, hr, mul_assoc, Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos]
  calc ∑ p ∈ S, (∏ q ∈ T, q) / p
      = ∑ p ∈ S, ((∏ q ∈ S, q) / p) * Q := hcongr
    _ = (∑ p ∈ S, (∏ q ∈ S, q) / p) * Q := (Finset.sum_mul S _ Q).symm
    _ ≤ (K * ∏ q ∈ S, q) * Q := Nat.mul_le_mul_right Q hS
    _ = K * ∏ q ∈ T, q := by rw [hQ, mul_assoc]

end Bridge377

namespace OMA.R_Erdos377_erdos_377_R1_H2_R2

/-- Small-prime Kummer no-carry bound up to `Y(n) = 2 ^ (Nat.log 2 (Nat.log 2 n) ^ 12)`
with `p ^ 4 <= n`, using purely bounded base-`p` carries (no `centralBinom`). -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 3 n).filter (fun p => p.Prime ∧
      p ≤ 2 ^ (Nat.log 2 (Nat.log 2 n) ^ 12) ∧ p ^ 4 ≤ n ∧
      ∀ i ∈ Finset.Icc 1 (Nat.log p (2 * n)), 2 * (n % p ^ i) < p ^ i)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P

/-- Boundary-regime Kummer no-carry bound for `Y(n) < p <= n ^ (1 / 4)`,
using purely bounded base-`p` carries (no `centralBinom`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 3 n).filter (fun p => p.Prime ∧
      2 ^ (Nat.log 2 (Nat.log 2 n) ^ 12) < p ∧ p ^ 4 ≤ n ∧
      ∀ i ∈ Finset.Icc 1 (Nat.log p (2 * n)), 2 * (n % p ^ i) < p ^ i)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P

theorem main : H1 → H2 → OMA.R_Erdos377_erdos_377_R1.H2 := by
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  refine ⟨K₁ + K₂ + 8, fun n => ?_⟩
  dsimp only
  let S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
  let P := ∏ p ∈ S, p
  let Y := 2 ^ (Nat.log 2 (Nat.log 2 n) ^ 12)
  let S_tail := S.filter (fun p => n < p ^ 4)
  let S_small := S.filter (fun p => ¬ n < p ^ 4)
  let S_low := S_small.filter (fun p => p ≤ Y)
  let S_mid := S_small.filter (fun p => ¬ p ≤ Y)
  have hsplit1 : ∑ p ∈ S_tail, P / p + ∑ p ∈ S_small, P / p = ∑ p ∈ S, P / p :=
    Finset.sum_filter_add_sum_filter_not S (fun p => n < p ^ 4) (fun p => P / p)
  have hsplit2 : ∑ p ∈ S_low, P / p + ∑ p ∈ S_mid, P / p = ∑ p ∈ S_small, P / p :=
    Finset.sum_filter_add_sum_filter_not S_small (fun p => p ≤ Y) (fun p => P / p)
  have hposS : ∀ p ∈ S, 0 < p := fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have htail : ∑ p ∈ S_tail, P / p ≤ 8 * P := by
    have htb := Theory377.tail_bound n 4 P S_tail (by
      intro p hp
      obtain ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIcc, hpPrime, _⟩ := Finset.mem_filter.mp hpS
      exact ⟨hpPrime, (Finset.mem_Icc.mp hpIcc).2, hgt,
        Finset.dvd_prod_of_mem (fun q => q) hpS⟩)
    omega
  have hS1_eq : S_low = (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ≤ Y ∧ p ^ 4 ≤ n ∧
      ∀ i ∈ Finset.Icc 1 (Nat.log p (2 * n)), 2 * (n % p ^ i) < p ^ i) := by
    ext p
    simp only [S_low, S_small, S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hpIcc, hp, hndvd⟩, hnotgt⟩, hpY⟩
      obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hpIcc
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact hndvd (Bridge377.two_dvd_centralBinom (by omega))
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp, hpY, by omega,
        (Bridge377.not_dvd_centralBinom_iff_no_carry hp).mp hndvd⟩
    · rintro ⟨hpIcc, hp, hpY, hp4, hall⟩
      obtain ⟨h3, hle⟩ := Finset.mem_Icc.mp hpIcc
      exact ⟨⟨⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp,
        (Bridge377.not_dvd_centralBinom_iff_no_carry hp).mpr hall⟩, by omega⟩, hpY⟩
  have hS2_eq : S_mid = (Finset.Icc 3 n).filter (fun p => p.Prime ∧ Y < p ∧ p ^ 4 ≤ n ∧
      ∀ i ∈ Finset.Icc 1 (Nat.log p (2 * n)), 2 * (n % p ^ i) < p ^ i) := by
    ext p
    simp only [S_mid, S_small, S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hpIcc, hp, hndvd⟩, hnotgt⟩, hpY⟩
      obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hpIcc
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact hndvd (Bridge377.two_dvd_centralBinom (by omega))
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp, by omega, by omega,
        (Bridge377.not_dvd_centralBinom_iff_no_carry hp).mp hndvd⟩
    · rintro ⟨hpIcc, hp, hpY, hp4, hall⟩
      obtain ⟨h3, hle⟩ := Finset.mem_Icc.mp hpIcc
      exact ⟨⟨⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp,
        (Bridge377.not_dvd_centralBinom_iff_no_carry hp).mpr hall⟩, by omega⟩, by omega⟩
  have hlow : ∑ p ∈ S_low, P / p ≤ K₁ * P := by
    have hsub : S_low ⊆ S := (Finset.filter_subset _ S_small).trans (Finset.filter_subset _ S)
    have h1 := hK₁ n
    dsimp only at h1
    rw [← hS1_eq] at h1
    exact Bridge377.cleared_sum_scale hsub hposS h1
  have hmid : ∑ p ∈ S_mid, P / p ≤ K₂ * P := by
    have hsub : S_mid ⊆ S := (Finset.filter_subset _ S_small).trans (Finset.filter_subset _ S)
    have h2 := hK₂ n
    dsimp only at h2
    rw [← hS2_eq] at h2
    exact Bridge377.cleared_sum_scale hsub hposS h2
  change ∑ p ∈ S, P / p ≤ (K₁ + K₂ + 8) * P
  linarith

end OMA.R_Erdos377_erdos_377_R1_H2_R2
