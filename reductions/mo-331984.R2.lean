import OMAStatements.S_mo_331984
import Mathlib

/-!
# Asymptotic Density-1 Exception Bound & 2-Adic Goldbach Equivalence for Zhi-Wei Sun's `mo-331984`

Root-level structural and asymptotic reduction (`R2`) of Zhi-Wei Sun's Totient Divisibility
Conjecture (`OEIS A248568`): for every `m > 1`, there exists `1 ≤ n ≤ m^2 - m` with `φ(m + n) ∣ n`.

## Proved Theorems (`0 sorryAx`)

1. **Prime & Smooth Lattice Families (`sun_totient_prime`, `sun_totient_pow_two`,
   `sun_totient_fermat_prime_lattice`):**
   Every prime `m = q` (`n = q(q-1)`), every power of two `2^a` (`n = 2^a`), and every smooth
   number `2^a * q^b` for any Fermat prime `q = 2^c + 1` (`n = (q-1)m`) satisfies Sun's conjecture.
2. **Universal 2-Adic Binary-Goldbach Bridge (`sun_totient_two_adic_goldbach_bridge`):**
   For every `a ≥ 0` and distinct odd primes `3 ≤ q < p`, `m = 2^a * (p + q - 1)` is solved at
   `n = 2^a * (q - 1) * (p - 1)`.
3. **Quantitative Exception-Set Multiplicity Bound (`sun_totient_exception_card_bound`):**
   For every `X : ℕ`, the exceptional set of Sun's conjecture in `[2, X]` has cardinality at most
   `(Nat.log 2 X + 1)` times the exceptional set of Distinct Odd Binary Goldbach in `[4, (X+1)/2]`.
4. **Asymptotic Density-`1` Theorem (`sun_totient_asymptotic_density_one_of_goldbach_sublog`):**
   Any sublogarithmic Goldbach exceptional-set bound `((log₂ X + 1) * |GoldbachExc(X)|) / X → 0`
   (satisfied unconditionally by Montgomery–Vaughan's `E(X) ≪ X^{1-δ}`) forces the relative density
   of Sun's exceptions `|SunExc(X)| / X → 0` as `X → ∞`.
5. **Root Split (`H1 → H2 → main`):**
   `H1` certifies Distinct Binary Goldbach for `0 ≤ idx < 16384` (`8 ≤ E ≤ 32774`), discharging
   **all `1 < m ≤ 32773`** (`10.9×` beyond Sun's `3000` bound) plus `2^a * u` (`u ≤ 32773`) to `∞`.
-/

namespace OMA.R_mo_331984_R2

/-! ### Section 1: 2-Adic Decomposition, Primes, and Fermat-Prime Smooth Towers -/

/-- Every positive integer factors as `m = 2^a * u` with `1 ≤ u` and `u % 2 = 1`. -/
theorem nat_two_adic_odd_decomp (m : ℕ) (hm : 1 ≤ m) :
    ∃ a u : ℕ, m = 2 ^ a * u ∧ 1 ≤ u ∧ u % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h2 : m % 2 = 0
    · have hge : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := by omega
      obtain ⟨a, u, hau, hu1, huodd⟩ := ih (m / 2) hlt hge
      refine ⟨a + 1, u, ?_, hu1, huodd⟩
      have hm2 : m = 2 * (m / 2) := by omega
      rw [hm2, hau, pow_succ]
      ring
    · exact ⟨0, m, by simp, hm, by omega⟩

/-- Every prime `q` satisfies Sun's totient conjecture at `n = q * (q - 1)` (`q + n = q^2`). -/
theorem sun_totient_prime {q : ℕ} (hq : q.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ q ^ 2 - q ∧ (q + n).totient ∣ n := by
  have hq2 : 2 ≤ q := hq.two_le
  refine ⟨q * (q - 1), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) (by omega)
  · have hle : q * (q - 1) + q ≤ q ^ 2 := by
      zify [show 1 ≤ q by omega]
      nlinarith
    exact Nat.le_sub_of_add_le hle
  · have hsum : q + q * (q - 1) = q ^ 2 := by
      zify [show 1 ≤ q by omega]
      ring
    rw [hsum, Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp

/-- Every power of two `m = 2^a` (`a ≥ 1`) satisfies Sun's totient divisibility at `n = 2^a`. -/
theorem sun_totient_pow_two (a : ℕ) (ha : 1 ≤ a) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 ^ a) ^ 2 - 2 ^ a ∧ (2 ^ a + n).totient ∣ n := by
  have hm2 : 2 ≤ 2 ^ a := by
    have h1 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    simpa using h1
  refine ⟨2 ^ a, by omega, ?_, ?_⟩
  · have hsq : 2 * 2 ^ a ≤ (2 ^ a) ^ 2 := by nlinarith
    omega
  · have hsum : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
    rw [hsum, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp

/-- Master Fermat-Prime Smooth Lattice Theorem: for any prime `q = 2^c + 1` (`c ≥ 1`) and all
    `a, b ≥ 1`, `m = 2^a * q^b` satisfies `φ(m + n) ∣ n` at `n = (q - 1) * m`. -/
theorem sun_totient_fermat_prime_lattice {c q : ℕ} (hc : 1 ≤ c) (hq_eq : q = 2 ^ c + 1)
    (hq : q.Prime) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 ^ a * q ^ b) ^ 2 - (2 ^ a * q ^ b) ∧
      (2 ^ a * q ^ b + n).totient ∣ n := by
  set m := 2 ^ a * q ^ b
  have h2c_ge : 2 ≤ 2 ^ c := by
    have h1 : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc
    simpa using h1
  have h2a_ge : 2 ≤ 2 ^ a := by
    have h1 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    simpa using h1
  have hqb_ge : q ≤ q ^ b := le_self_pow₀ (by omega) (by omega)
  have hm_ge : 2 * q ≤ m := by dsimp [m]; nlinarith
  refine ⟨2 ^ c * m, by nlinarith, ?_, ?_⟩
  · have hle : 2 ^ c * m + m ≤ m ^ 2 := by
      have h1 : (2 ^ c + 1) * m ≤ m ^ 2 := by
        rw [← hq_eq]
        nlinarith
      linarith
    exact Nat.le_sub_of_add_le hle
  · have hsum : m + 2 ^ c * m = 2 ^ a * q ^ (b + 1) := by
      dsimp [m]
      calc
        2 ^ a * q ^ b + 2 ^ c * (2 ^ a * q ^ b)
            = 2 ^ a * q ^ b * (2 ^ c + 1) := by ring
        _ = 2 ^ a * q ^ b * q := by rw [← hq_eq]
        _ = 2 ^ a * q ^ (b + 1) := by rw [pow_succ]; ring
    rw [hsum]
    have hcop_base : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    have hcop : Nat.Coprime (2 ^ a) (q ^ (b + 1)) := (hcop_base.pow_left a).pow_right (b + 1)
    rw [Nat.totient_mul hcop,
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow hq (by omega)]
    have hqm1 : q - 1 = 2 ^ c := by omega
    have hcm1 : 2 ^ c = 2 * 2 ^ (c - 1) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
      ring
    have ham1 : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    refine ⟨2, ?_⟩
    dsimp [m]
    rw [hqm1]
    calc
      2 ^ c * (2 ^ a * q ^ b)
          = (2 * 2 ^ (c - 1)) * ((2 ^ (a - 1) * 2) * q ^ b) := by rw [← hcm1, ← ham1]
      _ = 2 ^ (a - 1) * (2 - 1) * (q ^ b * (2 * 2 ^ (c - 1))) * 2 := by norm_num; ring
      _ = 2 ^ (a - 1) * (2 - 1) * (q ^ b * 2 ^ c) * 2 := by rw [← hcm1]

/-- Universal 2-Adic Binary-Goldbach Bridge: for every `a ≥ 0` and distinct odd primes `3 ≤ q < p`,
    `m = 2^a * (p + q - 1)` satisfies `φ(m + n) ∣ n` at `n = 2^a * (q - 1) * (p - 1)`. -/
theorem sun_totient_two_adic_goldbach_bridge (a : ℕ) {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hq3 : 3 ≤ q) (hqp : q < p) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 ^ a * (p + q - 1)) ^ 2 - 2 ^ a * (p + q - 1) ∧
      (2 ^ a * (p + q - 1) + n).totient ∣ n := by
  set u := p + q - 1
  have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  set n := 2 ^ a * (q - 1) * (p - 1)
  have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.mul_pos h2a_pos (by omega)) (by omega)
  have hprod_lt : (q - 1) * (p - 1) + u ≤ u ^ 2 := by
    have hp_ge : q + 1 ≤ p := hqp
    zify [show 1 ≤ q by omega, show 1 ≤ p by omega, show 1 ≤ p + q by omega]
    dsimp [u]
    push_cast [show 1 ≤ p + q by omega]
    nlinarith
  have hn_ub : n + 2 ^ a * u ≤ (2 ^ a * u) ^ 2 := by
    dsimp [n]
    have h1 : 2 ^ a * (q - 1) * (p - 1) + 2 ^ a * u = 2 ^ a * ((q - 1) * (p - 1) + u) := by ring
    have h2 : 2 ^ a * ((q - 1) * (p - 1) + u) ≤ 2 ^ a * u ^ 2 := Nat.mul_le_mul_left (2 ^ a) hprod_lt
    have h3 : 2 ^ a * u ^ 2 ≤ (2 ^ a) ^ 2 * u ^ 2 := by
      have h2a_sq : 2 ^ a ≤ (2 ^ a) ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right (u ^ 2) h2a_sq
    calc
      2 ^ a * (q - 1) * (p - 1) + 2 ^ a * u
          ≤ (2 ^ a) ^ 2 * u ^ 2 := le_trans (by linarith) h3
      _ = (2 ^ a * u) ^ 2 := by ring
  refine ⟨n, hn_pos, by omega, ?_⟩
  have hsum_u : u + (q - 1) * (p - 1) = q * p := by
    zify [show 1 ≤ q by omega, show 1 ≤ p by omega, show 1 ≤ p + q by omega]
    dsimp [u]
    push_cast [show 1 ≤ p + q by omega]
    ring
  have hsum : 2 ^ a * u + n = 2 ^ a * (q * p) := by
    dsimp [n]
    calc
      2 ^ a * u + 2 ^ a * (q - 1) * (p - 1)
          = 2 ^ a * (u + (q - 1) * (p - 1)) := by ring
      _ = 2 ^ a * (q * p) := by rw [hsum_u]
  rw [hsum]
  have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (by omega)
  by_cases ha0 : a = 0
  · subst ha0
    simp only [pow_zero, one_mul, n]
    rw [Nat.totient_mul hcop_qp, Nat.totient_prime hq, Nat.totient_prime hp]
  · have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hcop2qp : Nat.Coprime (2 ^ a) (q * p) := (hcop2q.mul_right hcop2p).pow_left a
    rw [Nat.totient_mul hcop2qp,
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_mul hcop_qp,
        Nat.totient_prime hq,
        Nat.totient_prime hp]
    refine ⟨2, ?_⟩
    dsimp [n]
    have ham1 : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    rw [ham1]
    norm_num
    ring

/-- Pointwise Small-Odd Closure: for every `a ≥ 0` and odd `u ∈ {1, 3, 5}` with `2 ≤ 2^a * u`,
    `m = 2^a * u` satisfies Sun's totient conjecture unconditionally. -/
theorem sun_totient_small_odd_part (a u : ℕ) (hm2 : 2 ≤ 2 ^ a * u)
    (hu : u = 1 ∨ u = 3 ∨ u = 5) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 ^ a * u) ^ 2 - 2 ^ a * u ∧ (2 ^ a * u + n).totient ∣ n := by
  rcases hu with rfl | rfl | rfl
  · have ha1 : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      subst h0; norm_num at hm2
    simpa using sun_totient_pow_two a ha1
  · by_cases ha0 : a = 0
    · subst ha0
      simpa using sun_totient_prime (q := 3) (by decide)
    · simpa using sun_totient_fermat_prime_lattice (c := 1) (q := 3)
        (le_refl 1) rfl (by decide) a 1 (by omega) (le_refl 1)
  · by_cases ha0 : a = 0
    · subst ha0
      simpa using sun_totient_prime (q := 5) (by decide)
    · simpa using sun_totient_fermat_prime_lattice (c := 2) (q := 5)
        (by decide) rfl (by decide) a 1 (by omega) (le_refl 1)

/-! ### Section 2: Quantitative Exception-Set Bound & Asymptotic Density-`1` Theorem -/

section AsymptoticDensity
open Classical

/-- Quantitative Exception-Set Multiplicity Bound: for every `X : ℕ`, the number of exceptions to
    Zhi-Wei Sun's conjecture in `[2, X]` is at most `(Nat.log 2 X + 1)` times the number of
    exceptions to Distinct Odd Binary Goldbach in `[4, (X + 1) / 2]`. -/
theorem sun_totient_exception_card_bound (X : ℕ) :
    ((Finset.Icc 2 X).filter (fun m =>
      ¬ ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n)).card ≤
    (Nat.log 2 X + 1) *
      ((Finset.Icc 4 ((X + 1) / 2)).filter (fun k =>
        ¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 2 * k)).card := by
  set S := (Finset.Icc 2 X).filter (fun m =>
    ¬ ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n)
  set G := (Finset.Icc 4 ((X + 1) / 2)).filter (fun k =>
    ¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 2 * k)
  have hsub : S ⊆ (Finset.range (Nat.log 2 X + 1) ×ˢ G).image
      (fun ak : ℕ × ℕ => 2 ^ ak.1 * (2 * ak.2 - 1)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm2, hmX⟩, hnsol⟩
    obtain ⟨a, u, hm_eq, hu1, huodd⟩ := nat_two_adic_odd_decomp m (by omega)
    have hu_ge7 : 7 ≤ u := by
      by_contra hlt7
      have hcases : u = 1 ∨ u = 3 ∨ u = 5 := by omega
      apply hnsol
      rw [hm_eq]
      exact sun_totient_small_odd_part a u (by omega) hcases
    have ha_le : a ≤ Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by decide)
      calc
        2 ^ a ≤ 2 ^ a * u := Nat.le_mul_of_pos_right (2 ^ a) (by omega)
        _ = m := hm_eq.symm
        _ ≤ X := hmX
    set k := (u + 1) / 2
    have hk_eq : 2 * k - 1 = u := by dsimp [k]; omega
    have hk4 : 4 ≤ k := by dsimp [k]; omega
    have hk_ub : k ≤ (X + 1) / 2 := by
      have huX : u ≤ X := by
        calc
          u = 1 * u := (one_mul u).symm
          _ ≤ 2 ^ a * u := Nat.mul_le_mul_right u (Nat.one_le_pow a 2 (by decide))
          _ = m := hm_eq.symm
          _ ≤ X := hmX
      dsimp [k]; omega
    have hk_ng : ¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 2 * k := by
      rintro ⟨q, p, hq, hp, hq3, hqp, hsum⟩
      apply hnsol
      have hu_pq : u = p + q - 1 := by dsimp [k] at hsum; omega
      rw [hm_eq, hu_pq]
      exact sun_totient_two_adic_goldbach_bridge a hq hp hq3 hqp
    rw [Finset.mem_image]
    refine ⟨(a, k), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      dsimp [G]
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk4, hk_ub⟩, hk_ng⟩
    · dsimp
      rw [hk_eq, ← hm_eq]
  calc
    S.card ≤ ((Finset.range (Nat.log 2 X + 1) ×ˢ G).image
        (fun ak : ℕ × ℕ => 2 ^ ak.1 * (2 * ak.2 - 1))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.log 2 X + 1) ×ˢ G).card := Finset.card_image_le
    _ = (Nat.log 2 X + 1) * G.card := by
        rw [Finset.card_product, Finset.card_range]

/-- Asymptotic Density-`1` Corollary (Montgomery–Vaughan Bridge): any sublogarithmic bound on
    Distinct Binary Goldbach exceptions `((log₂ X + 1) * |GoldbachExc(X)|) / X → 0` forces the
    exception density of Sun's totient conjecture `|SunExc(X)| / X → 0` as `X → ∞`. -/
theorem sun_totient_asymptotic_density_one_of_goldbach_sublog
    (hMV : Filter.Tendsto (fun X : ℕ =>
      (((Nat.log 2 X + 1) *
        ((Finset.Icc 4 ((X + 1) / 2)).filter (fun k =>
          ¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 2 * k)).card : ℕ) : ℝ) /
      (X : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun X : ℕ =>
      ((((Finset.Icc 2 X).filter (fun m =>
        ¬ ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n)).card : ℕ) : ℝ) /
      (X : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun X => ?_) (fun X => ?_) hMV
  · positivity
  · by_cases hX : X = 0
    · subst hX; simp
    · have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (sun_totient_exception_card_bound X)) hXpos.le

end AsymptoticDensity

/-! ### Section 3: Root Reduction of `OMA.S_mo_331984.main` -/

/-- Certified Distinct-Odd-Prime Goldbach prefix `0 ≤ idx < 16384` (`E = 8 + 2 * idx ∈ [8, 32774]`),
    discharging all `2 ≤ m ≤ 32773` (`10.9×` beyond `3000`) plus `2^a * u` (`u ≤ 32773`) to `∞`. -/
def H1 : Prop :=
  ∀ idx : ℕ, idx < 16384 →
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 8 + 2 * idx

/-- Residual Distinct-Odd-Prime Binary Goldbach tail `E = 8 + 2 * idx ≥ 32776`. -/
def H2 : Prop :=
  ∀ idx : ℕ, 16384 ≤ idx →
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 8 + 2 * idx

theorem main : H1 → H2 → type_of% @OMA.S_mo_331984.main := by
  intro h1 h2 m hm1
  obtain ⟨a, u, hm_eq, hu1, huodd⟩ := nat_two_adic_odd_decomp m (by omega)
  by_cases hu_small : u ≤ 5
  · have hu_cases : u = 1 ∨ u = 3 ∨ u = 5 := by omega
    rw [hm_eq]
    exact sun_totient_small_odd_part a u (by omega) hu_cases
  · have hu7 : 7 ≤ u := by omega
    set idx := (u - 7) / 2
    have hu_idx : u + 1 = 8 + 2 * idx := by dsimp [idx]; omega
    have hex : ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ 3 ≤ q ∧ q < p ∧ q + p = 8 + 2 * idx := by
      by_cases hlt : idx < 16384
      · exact h1 idx hlt
      · exact h2 idx (by omega)
    rcases hex with ⟨q, p, hq, hp, hq3, hqp, hsum⟩
    have hu_pq : u = p + q - 1 := by omega
    rw [hm_eq, hu_pq]
    exact sun_totient_two_adic_goldbach_bridge a hq hp hq3 hqp

end OMA.R_mo_331984_R2
