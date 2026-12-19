import OMAStatements.S_mo_194927
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_194927

open OMA.S_mo_194927

/-! ### Section 1: Basic `q`-Pochhammer identities -/

private lemma qPoch_zero {K : Type} [Field K] (a q : K) : qPoch a q 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ {K : Type} [Field K] (a q : K) (k : ℕ) :
    qPoch a q (k + 1) = qPoch a q k * (1 - a * q ^ k) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_zero_left {K : Type} [Field K] (q : K) (k : ℕ) : qPoch 0 q k = 1 := by
  simp [qPoch]

private lemma qPoch_add {K : Type} [Field K] (a q : K) (m n : ℕ) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, qPoch_succ, qPoch_succ, ih, mul_assoc]
    congr 2
    ring

private lemma qPoch_succ_left {K : Type} [Field K] (a q : K) (k : ℕ) :
    qPoch a q (k + 1) = (1 - a) * qPoch (a * q) q k := by
  have h := qPoch_add a q 1 k
  rw [Nat.add_comm] at h
  simpa [qPoch_succ, qPoch_zero] using h

private lemma qPoch_ne_zero {K : Type} [Field K] {a q : K} {k : ℕ}
    (h : ∀ j < k, a * q ^ j ≠ 1) : qPoch a q k ≠ 0 := by
  rw [qPoch]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact sub_ne_zero.mpr (h j hj).symm

private lemma qPoch_q_ne_zero {K : Type} [Field K] {q : K} {k : ℕ}
    (h : ∀ j < k, q ^ (j + 1) ≠ 1) : qPoch q q k ≠ 0 := by
  refine qPoch_ne_zero fun j hj => ?_
  have := h j hj
  simpa [pow_succ'] using this

private lemma qPoch_qsq_ne_zero {K : Type} [Field K] {q : K} {k : ℕ}
    (h : ∀ j < 2 * k, q ^ (j + 1) ≠ 1) : qPoch (q ^ 2) (q ^ 2) k ≠ 0 := by
  refine qPoch_ne_zero fun j hj => ?_
  have h1 := h (2 * j + 1) (by omega)
  have hpow : q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 1 + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  rw [hpow]
  exact h1

private lemma qPoch_two_mul {K : Type} [Field K] (a q : K) (k : ℕ) :
    qPoch a q (2 * k) = qPoch a (q ^ 2) k * qPoch (a * q) (q ^ 2) k := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, qPoch_succ, qPoch_succ, ih, qPoch_succ, qPoch_succ]
    have hp1 : q ^ (2 * k) = (q ^ 2) ^ k := by rw [← pow_mul]
    have hp2 : q ^ (2 * k + 1) = q * (q ^ 2) ^ k := by rw [pow_succ, ← pow_mul]; ring
    rw [hp1, hp2]
    ring

private lemma qPoch_q_inv_exceed {K : Type} [Field K] {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hk : n < k) : qPoch (q ^ n)⁻¹ q k = 0 := by
  rw [qPoch]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_
  rw [inv_mul_cancel₀ (pow_ne_zero n hq), sub_self]

/-- Reversal identity for `q`-Pochhammer symbols without negative exponents. -/
private lemma qPoch_inv_shift {K : Type} [Field K] {a q : K} (ha : a ≠ 0) (hq : q ≠ 0)
    {n k : ℕ} (hk : k ≤ n) :
    qPoch a q (n - k) * qPoch (q / (a * q ^ n)) q k * (a ^ k * q ^ (n * k)) =
      qPoch a q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have ih' := ih hkn
    have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have hdiv : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have hdiv2 : 2 ∣ (k + 1) * (k + 1 + 1) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      have hlin : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    have hfac : (1 - q / (a * q ^ n) * q ^ k) * (a * q ^ n) =
        -(q ^ (k + 1)) * (1 - a * q ^ (n - (k + 1))) := by
      have hqn : q ^ n = q ^ (k + 1) * q ^ (n - (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hqne : a * q ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero n hq)
      field_simp [hqne]
      rw [hqn]
      ring
    rw [qPoch_succ]
    calc qPoch a q (n - (k + 1)) * (qPoch (q / (a * q ^ n)) q k * (1 - q / (a * q ^ n) * q ^ k)) *
          (a ^ (k + 1) * q ^ (n * (k + 1)))
        = (qPoch a q (n - (k + 1)) * ((1 - q / (a * q ^ n) * q ^ k) * (a * q ^ n))) *
          qPoch (q / (a * q ^ n)) q k * (a ^ k * q ^ (n * k)) := by
          rw [pow_succ, Nat.mul_succ, pow_add]; ring
      _ = -(q ^ (k + 1)) * (qPoch a q (n - k) * qPoch (q / (a * q ^ n)) q k *
          (a ^ k * q ^ (n * k))) := by
          rw [hfac, hsub, qPoch_succ]; ring
      _ = -(q ^ (k + 1)) * (qPoch a q n * ((-1) ^ k * q ^ (k * (k + 1) / 2))) := by rw [ih']
      _ = qPoch a q n * ((-1) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2)) := by
          rw [htri, pow_add, pow_succ]; ring

private lemma qPoch_q_inv_self {K : Type} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    qPoch (q ^ n)⁻¹ q n * q ^ (n * (n + 1) / 2) = (-1) ^ n * qPoch q q n := by
  have h := qPoch_inv_shift (a := q) hq hq (le_refl n)
  have hqsimp : q / (q * q ^ n) = (q ^ n)⁻¹ := by
    field_simp [hq, pow_ne_zero n hq]
  rw [Nat.sub_self, qPoch_zero, one_mul, hqsimp] at h
  have hexp : q ^ n * q ^ (n * n) = q ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have hdiv : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hlin : n + n * n = n * (n + 1) := by ring
    omega
  rw [hexp] at h
  have hne : q ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ hq
  apply mul_right_cancel₀ hne
  calc qPoch (q ^ n)⁻¹ q n * q ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2)
      = qPoch (q ^ n)⁻¹ q n * (q ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2)) := by ring
    _ = qPoch q q n * ((-1) ^ n * q ^ (n * (n + 1) / 2)) := h
    _ = (-1) ^ n * qPoch q q n * q ^ (n * (n + 1) / 2) := by ring

private lemma sum_range_rev {K : Type} [AddCommMonoid K] (f : ℕ → K) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (n - 1 - k) = ∑ k ∈ Finset.range n, f k := by
  refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-! ### Section 2: Part 1 — General Reversal Reduction (`₃φ₁ → ₃φ₂`) -/

private theorem phi31_reversal {K : Type} [Field K] (n : ℕ) (a b c q z : K)
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (hqpow : ∀ j < n, q ^ (j + 1) ≠ 1)
    (hapow : ∀ j < n, a * q ^ j ≠ 1)
    (hbpow : ∀ j < n, b * q ^ j ≠ 1)
    (hcpow : ∀ j < n, c * q ^ j ≠ 1) :
    phi31 n (q ^ n)⁻¹ a b c q z =
      qPoch a q n * qPoch b q n / qPoch c q n * ((q ^ (n * n))⁻¹ * z ^ n) *
        phi32 n (q ^ n)⁻¹ (q / (c * q ^ n)) 0 (q / (a * q ^ n)) (q / (b * q ^ n)) q
          (c * q ^ (n + 1) / (a * b * z)) := by
  rw [phi31, ← sum_range_rev, phi32, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  have hsub_eq : n + 1 - 1 - k = n - k := by omega
  rw [hsub_eq, qPoch_zero_left, mul_one]
  have hq_k : qPoch q q k ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
  have hq_nk : qPoch q q (n - k) ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
  have hq_n : qPoch q q n ≠ 0 := qPoch_q_ne_zero hqpow
  have hc_nk : qPoch c q (n - k) ≠ 0 := qPoch_ne_zero fun j hj => hcpow j (by omega)
  have hc_n : qPoch c q n ≠ 0 := qPoch_ne_zero hcpow
  have ha_rev : qPoch (q / (a * q ^ n)) q k ≠ 0 := by
    refine qPoch_ne_zero fun j hj => ?_
    intro heq
    have hqn : q ^ n = q ^ (j + 1) * q ^ (n - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have hne : a * q ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero n hq)
    have h1 : q * q ^ j = a * q ^ n := by
      have := congrArg (· * (a * q ^ n)) heq
      simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
    rw [hqn, ← pow_succ'] at h1
    have h2 : a * q ^ (n - 1 - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (j + 1) hq)
      calc q ^ (j + 1) * (a * q ^ (n - 1 - j))
          = a * (q ^ (j + 1) * q ^ (n - 1 - j)) := by ring
        _ = q ^ (j + 1) * 1 := by rw [← h1]; ring
    exact hapow (n - 1 - j) (by omega) h2
  have hb_rev : qPoch (q / (b * q ^ n)) q k ≠ 0 := by
    refine qPoch_ne_zero fun j hj => ?_
    intro heq
    have hqn : q ^ n = q ^ (j + 1) * q ^ (n - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have hne : b * q ^ n ≠ 0 := mul_ne_zero hb (pow_ne_zero n hq)
    have h1 : q * q ^ j = b * q ^ n := by
      have := congrArg (· * (b * q ^ n)) heq
      simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
    rw [hqn, ← pow_succ'] at h1
    have h2 : b * q ^ (n - 1 - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (j + 1) hq)
      calc q ^ (j + 1) * (b * q ^ (n - 1 - j))
          = b * (q ^ (j + 1) * q ^ (n - 1 - j)) := by ring
        _ = q ^ (j + 1) * 1 := by rw [← h1]; ring
    exact hbpow (n - 1 - j) (by omega) h2
  have hA := qPoch_inv_shift ha hq hkn
  have hB := qPoch_inv_shift hb hq hkn
  have hC := qPoch_inv_shift hc hq hkn
  have hQ := qPoch_inv_shift hq hq hkn
  have hqsimp : q / (q * q ^ n) = (q ^ n)⁻¹ := by field_simp [hq, pow_ne_zero n hq]
  rw [hqsimp] at hQ
  have hQinv := qPoch_inv_shift (inv_ne_zero (pow_ne_zero n hq)) hq hkn
  have hqinvsimp : q / ((q ^ n)⁻¹ * q ^ n) = q := by
    rw [inv_mul_cancel₀ (pow_ne_zero n hq), div_one]
  rw [hqinvsimp] at hQinv
  have hQinv_cancel : ((q ^ n)⁻¹) ^ k * q ^ (n * k) = 1 := by
    rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hq)]
  rw [hQinv_cancel, mul_one] at hQinv
  have hQself := qPoch_q_inv_self hq n
  have hA_eq : qPoch a q (n - k) =
      qPoch a q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) /
        (qPoch (q / (a * q ^ n)) q k * (a ^ k * q ^ (n * k))) := by
    rw [← hA]; field_simp [ha_rev, pow_ne_zero k ha, pow_ne_zero (n * k) hq]
  have hB_eq : qPoch b q (n - k) =
      qPoch b q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) /
        (qPoch (q / (b * q ^ n)) q k * (b ^ k * q ^ (n * k))) := by
    rw [← hB]; field_simp [hb_rev, pow_ne_zero k hb, pow_ne_zero (n * k) hq]
  have hQinv_eq : qPoch (q ^ n)⁻¹ q (n - k) =
      qPoch (q ^ n)⁻¹ q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) / qPoch q q k := by
    rw [← hQinv]; field_simp [hq_k]
  have hQself_eq : qPoch (q ^ n)⁻¹ q n = (-1) ^ n * qPoch q q n / q ^ (n * (n + 1) / 2) := by
    rw [← hQself]; field_simp [pow_ne_zero _ hq]
  have hz_split : z ^ n = z ^ (n - k) * z ^ k := by rw [← pow_add]; congr 1; omega
  have hsign : (-1 : K) ^ (n - k) * (-1) ^ n = (-1) ^ k := by
    rw [← pow_add]
    have h2 : n - k + n = k + 2 * (n - k) := by omega
    rw [h2, pow_add, pow_mul]
    norm_num
  have hq_nat :
      (n - k) * (n - k - 1) / 2 + n * (n + 1) / 2 + k * (n + 1) =
        n * n + k * (k + 1) / 2 + k := by
    have hd1 : 2 ∣ (n - k) * (n - k - 1) := by
      cases hnk : n - k with
      | zero => simp
      | succ m => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hd2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hd3 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have hnn : (n - k) * (n - k - 1) + n * (n + 1) + 2 * (k * (n + 1)) =
        2 * (n * n) + k * (k + 1) + 2 * k := by
      cases hnk : n - k with
      | zero =>
        have hk' : k = n := by omega
        subst hk'; simp; ring
      | succ m =>
        simp only [Nat.add_sub_cancel]
        zify
        have hm : (m : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
        rw [hm]; ring
    omega
  have hq_pow_eq :
      q ^ ((n - k) * (n - k - 1) / 2) * q ^ (n * (n + 1) / 2) * q ^ (k * (n + 1)) =
        q ^ (n * n) * q ^ (k * (k + 1) / 2) * q ^ k := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hq_nat]
  rw [hA_eq, hB_eq, hQinv_eq, hQself_eq]
  have hC_sub : qPoch (q / (c * q ^ n)) q k =
      qPoch c q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) /
        (qPoch c q (n - k) * (c ^ k * q ^ (n * k))) := by
    rw [← hC]; field_simp [hc_nk, pow_ne_zero k hc, pow_ne_zero (n * k) hq]
  have hQ_sub : qPoch (q ^ n)⁻¹ q k =
      qPoch q q n * ((-1) ^ k * q ^ (k * (k + 1) / 2)) /
        (qPoch q q (n - k) * (q ^ k * q ^ (n * k))) := by
    rw [← hQ]; field_simp [hq_nk, pow_ne_zero k hq, pow_ne_zero (n * k) hq]
  rw [hC_sub, hQ_sub]
  have hmul_pow : (c * q ^ (n + 1) / (a * b * z)) ^ k =
      c ^ k * q ^ (k * (n + 1)) / (a ^ k * b ^ k * z ^ k) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (n + 1) k]
  rw [hmul_pow, hz_split]
  have hq_ne1 : q ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ hq
  have hq_ne2 : q ^ ((n - k) * (n - k - 1) / 2) ≠ 0 := pow_ne_zero _ hq
  have hq_ne3 : q ^ (n * n) ≠ 0 := pow_ne_zero _ hq
  have hq_ne4 : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hq_ne5 : q ^ k ≠ 0 := pow_ne_zero _ hq
  have ha_k : a ^ k ≠ 0 := pow_ne_zero k ha
  have hb_k : b ^ k ≠ 0 := pow_ne_zero k hb
  have hc_k : c ^ k ≠ 0 := pow_ne_zero k hc
  have hz_k : z ^ k ≠ 0 := pow_ne_zero k hz
  generalize qPoch (q / (a * q ^ n)) q k = Arev at ha_rev ⊢
  generalize qPoch (q / (b * q ^ n)) q k = Brev at hb_rev ⊢
  have hq_sub : q ^ (n * n) =
      q ^ ((n - k) * (n - k - 1) / 2) * q ^ (n * (n + 1) / 2) * q ^ (k * (n + 1)) /
        (q ^ (k * (k + 1) / 2) * q ^ k) := by
    rw [hq_pow_eq]; field_simp [pow_ne_zero _ hq]
  have hsign_sub : (-1 : K) ^ (n - k) =
      (-1) ^ k / ((-1) ^ n * ((-1) ^ k) ^ 2) := by
    have hk2 : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hk2, mul_one, ← hsign]
    field_simp [pow_ne_zero n (show (-1 : K) ≠ 0 by norm_num)]
  rw [hq_sub, hsign_sub]
  field_simp [hq_k, hq_nk, hq_n, hc_nk, hc_n, ha_rev, hb_rev,
    hq_ne1, hq_ne2, hq_ne3, hq_ne4, hq_ne5, ha_k, hb_k, hc_k, hz_k,
    pow_ne_zero _ hq, pow_ne_zero n (show (-1 : K) ≠ 0 by norm_num),
    pow_ne_zero k (show (-1 : K) ≠ 0 by norm_num)]

/-! ### Section 3: Finite `q`-Binomial Theorem & `q`-Chu–Vandermonde (II.7) -/

/-- Finite `q`-binomial theorem: `(x; q)_n = ∑_{m=0}^n ((q^{-n}; q)_m / (q; q)_m) (x q^n)^m`. -/
private lemma qPoch_eq_sum_qbinom {K : Type} [Field K] (n : ℕ) (x q : K)
    (hq : q ≠ 0) (hqpow : ∀ j < n, q ^ (j + 1) ≠ 1) :
    qPoch x q n =
      ∑ m ∈ Finset.range (n + 1), qPoch (q ^ n)⁻¹ q m / qPoch q q m * (x * q ^ n) ^ m := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    have hqpow' : ∀ j < n, q ^ (j + 1) ≠ 1 := fun j hj => hqpow j (by omega)
    rw [qPoch_succ, ih hqpow', mul_sub, mul_one, Finset.sum_mul]
    rw [Finset.sum_range_succ' (f := fun m => qPoch (q ^ (n + 1))⁻¹ q m / qPoch q q m * (x * q ^ (n + 1)) ^ m)]
    have h_zero : qPoch (q ^ (n + 1))⁻¹ q 0 / qPoch q q 0 * (x * q ^ (n + 1)) ^ 0 =
        qPoch (q ^ n)⁻¹ q 0 / qPoch q q 0 * (x * q ^ n) ^ 0 := by
      simp [qPoch_zero]
    have h_top : qPoch (q ^ (n + 1))⁻¹ q (n + 1) / qPoch q q (n + 1) * (x * q ^ (n + 1)) ^ (n + 1) =
        -(qPoch (q ^ n)⁻¹ q n / qPoch q q n * (x * q ^ n) ^ n * (x * q ^ n)) := by
      have h1 := qPoch_q_inv_self hq (n + 1)
      have h2 := qPoch_q_inv_self hq n
      have hqn1 : qPoch q q (n + 1) ≠ 0 := qPoch_q_ne_zero hqpow
      have hqn : qPoch q q n ≠ 0 := qPoch_q_ne_zero hqpow'
      have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
        have hdiv : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
        have hdiv2 : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
        have hlin : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      have hratio1 : qPoch (q ^ (n + 1))⁻¹ q (n + 1) / qPoch q q (n + 1) =
          (-1) ^ (n + 1) / q ^ ((n + 1) * (n + 1 + 1) / 2) := by
        generalize qPoch (q ^ (n + 1))⁻¹ q (n + 1) = P1 at h1 ⊢
        field_simp [hqn1, pow_ne_zero _ hq]; rw [h1]; ring
      have hratio2 : qPoch (q ^ n)⁻¹ q n / qPoch q q n =
          (-1) ^ n / q ^ (n * (n + 1) / 2) := by
        generalize qPoch (q ^ n)⁻¹ q n = P2 at h2 ⊢
        field_simp [hqn, pow_ne_zero _ hq]; rw [h2]; ring
      rw [hratio1, hratio2, htri, pow_add, pow_succ, mul_pow, mul_pow]
      have hp1 : (q ^ (n + 1)) ^ (n + 1) = q ^ (n + 1) * (q ^ n) ^ n * q ^ n := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring
      rw [hp1]
      field_simp [pow_ne_zero _ hq]
      ring
    rw [Finset.sum_range_succ' (f := fun m => qPoch (q ^ n)⁻¹ q m / qPoch q q m * (x * q ^ n) ^ m)]
    rw [Finset.sum_range_succ (f := fun m => qPoch (q ^ n)⁻¹ q m / qPoch q q m * (x * q ^ n) ^ m * (x * q ^ n))]
    rw [Finset.sum_range_succ (f := fun m => qPoch (q ^ (n + 1))⁻¹ q (m + 1) / qPoch q q (m + 1) * (x * q ^ (n + 1)) ^ (m + 1))]
    rw [← h_zero, h_top]
    have hmid :
        ∑ m ∈ Finset.range n,
          qPoch (q ^ n)⁻¹ q (m + 1) / qPoch q q (m + 1) * (x * q ^ n) ^ (m + 1) -
        ∑ m ∈ Finset.range n,
          qPoch (q ^ n)⁻¹ q m / qPoch q q m * (x * q ^ n) ^ m * (x * q ^ n) =
        ∑ m ∈ Finset.range n,
          qPoch (q ^ (n + 1))⁻¹ q (m + 1) / qPoch q q (m + 1) * (x * q ^ (n + 1)) ^ (m + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hqm : qPoch q q m ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
      have hstep : qPoch (q ^ (n + 1))⁻¹ q (m + 1) = (1 - (q ^ (n + 1))⁻¹) * qPoch (q ^ n)⁻¹ q m := by
        rw [qPoch_succ_left]
        congr 1
        have hinv : (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ := by
          rw [pow_succ]; field_simp [hq, pow_ne_zero n hq]
        rw [hinv]
      have hstep2 : qPoch (q ^ n)⁻¹ q (m + 1) = qPoch (q ^ n)⁻¹ q m * (1 - (q ^ n)⁻¹ * q ^ m) :=
        qPoch_succ _ _ _
      rw [hstep, hstep2, qPoch_succ q q m]
      have h1qm : 1 - q * q ^ m ≠ 0 := sub_ne_zero.mpr (by
        have := hqpow m (by omega); simpa [pow_succ'] using this.symm)
      have hpow_m1 : (x * q ^ (n + 1)) ^ (m + 1) = (x * q ^ n) ^ m * (x * q ^ n) * q ^ (m + 1) := by
        rw [mul_pow, mul_pow, pow_succ q n, mul_pow]; ring
      rw [hpow_m1]
      have hden1 : qPoch q q m * (1 - q * q ^ m) ≠ 0 := mul_ne_zero hqm h1qm
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
      have hterm1 : qPoch (q ^ n)⁻¹ q m * (1 - (q ^ n)⁻¹ * q ^ m) /
          (qPoch q q m * (1 - q * q ^ m)) * (x * q ^ n) ^ (m + 1) =
          qPoch (q ^ n)⁻¹ q m * (q ^ n - q ^ m) * (x * q ^ n) ^ m * x /
          (qPoch q q m * (1 - q * q ^ m)) := by
        rw [pow_succ]; field_simp [hden1, hqn]
      have hterm2 : qPoch (q ^ n)⁻¹ q m / qPoch q q m * (x * q ^ n) ^ m * (x * q ^ n) =
          qPoch (q ^ n)⁻¹ q m * (1 - q * q ^ m) * (x * q ^ n) ^ m * (x * q ^ n) /
          (qPoch q q m * (1 - q * q ^ m)) := by
        field_simp [hqm, h1qm]
      have hterm3 : (1 - (q ^ (n + 1))⁻¹) * qPoch (q ^ n)⁻¹ q m /
          (qPoch q q m * (1 - q * q ^ m)) * ((x * q ^ n) ^ m * (x * q ^ n) * q ^ (m + 1)) =
          qPoch (q ^ n)⁻¹ q m * (q ^ (n + 1) - 1) * (x * q ^ n) ^ m * x * q ^ m /
          (qPoch q q m * (1 - q * q ^ m)) := by
        rw [pow_succ q n, pow_succ q m]; field_simp [hden1, hqn, hq]
      rw [hterm1, hterm2, hterm3, ← sub_div]
      congr 1
      rw [pow_succ q n]
      ring
    rw [← hmid]
    ring

/-- Terminating `q`-Chu–Vandermonde summation (Gasper–Rahman II.7). -/
private lemma phi21_qChuVandermonde_alt {K : Type} [Field K] (n : ℕ) (b c q : K)
    (hq : q ≠ 0) (hb : b ≠ 0)
    (hqpow : ∀ j < n, q ^ (j + 1) ≠ 1)
    (hcpow : ∀ j < n, c * q ^ j ≠ 1) :
    phi21 n (q ^ n)⁻¹ b c q (c * q ^ n / b) = qPoch (c / b) q n / qPoch c q n := by
  induction n generalizing b c with
  | zero => simp [phi21, qPoch_zero]
  | succ n ih =>
    have hqpow' : ∀ j < n, q ^ (j + 1) ≠ 1 := fun j hj => hqpow j (by omega)
    have hcpow' : ∀ j < n, c * q ^ j ≠ 1 := fun j hj => hcpow j (by omega)
    have hcpow_shift : ∀ j < n, c * q * q ^ j ≠ 1 := fun j hj => by
      have := hcpow (j + 1) (by omega)
      simpa [pow_succ', mul_assoc] using this
    have hb_shift : b * q ≠ 0 := mul_ne_zero hb hq
    have hsplit : ∀ k ∈ Finset.range (n + 1 + 1),
        qPoch (q ^ (n + 1))⁻¹ q k * qPoch b q k / (qPoch q q k * qPoch c q k) *
          (c * q ^ (n + 1) / b) ^ k =
        (if k ≤ n then
          qPoch (q ^ n)⁻¹ q k * qPoch b q k / (qPoch q q k * qPoch c q k) * (c * q ^ n / b) ^ k
        else 0) +
        (if 1 ≤ k then
          -(qPoch (q ^ n)⁻¹ q (k - 1) * qPoch b q k / (qPoch q q (k - 1) * qPoch c q k) *
            (c * q ^ n / b) ^ k)
        else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      cases k with
      | zero => simp [qPoch_zero]
      | succ k =>
        have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
        have hck1 : qPoch c q (k + 1) ≠ 0 := qPoch_ne_zero fun j hj => hcpow j (by omega)
        have h1qk : 1 - q * q ^ k ≠ 0 := sub_ne_zero.mpr (by
          have := hqpow k (by omega); simpa [pow_succ'] using this.symm)
        have hstep1 : qPoch (q ^ (n + 1))⁻¹ q (k + 1) =
            (1 - (q ^ (n + 1))⁻¹) * qPoch (q ^ n)⁻¹ q k := by
          rw [qPoch_succ_left]
          congr 1; rw [pow_succ]; field_simp [hq, pow_ne_zero n hq]
        have hpow_z : (c * q ^ (n + 1) / b) ^ (k + 1) = (c * q ^ n / b) ^ (k + 1) * q ^ (k + 1) := by
          have : c * q ^ (n + 1) / b = (c * q ^ n / b) * q := by rw [pow_succ]; ring
          rw [this, mul_pow]
        by_cases hkn : k + 1 ≤ n
        · simp only [hkn, ↓reduceIte, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
          have hstep2 : qPoch (q ^ n)⁻¹ q (k + 1) = qPoch (q ^ n)⁻¹ q k * (1 - (q ^ n)⁻¹ * q ^ k) :=
            qPoch_succ _ _ _
          rw [hstep1, hstep2, qPoch_succ q q k, hpow_z]
          field_simp [hqk, h1qk, hck1, hq, pow_ne_zero n hq, pow_ne_zero (n + 1) hq]
          rw [pow_succ q n, pow_succ q k]
          ring
        · have hkeq : k = n := by omega
          subst k
          simp only [hkn, ↓reduceIte, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, zero_add]
          rw [hstep1, qPoch_succ q q n, hpow_z, pow_succ' q n]
          field_simp [hqk, h1qk, hck1, hq, pow_ne_zero n hq]
          ring
    rw [phi21, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1 + 1),
          (if k ≤ n then
            qPoch (q ^ n)⁻¹ q k * qPoch b q k / (qPoch q q k * qPoch c q k) * (c * q ^ n / b) ^ k
          else 0) = phi21 n (q ^ n)⁻¹ b c q (c * q ^ n / b) := by
      rw [Finset.sum_range_succ, if_neg (by omega), add_zero, phi21]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos (by omega)]
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1 + 1),
          (if 1 ≤ k then
            -(qPoch (q ^ n)⁻¹ q (k - 1) * qPoch b q k / (qPoch q q (k - 1) * qPoch c q k) *
              (c * q ^ n / b) ^ k)
          else 0) =
        -((1 - b) / (1 - c) * (c * q ^ n / b) *
          phi21 n (q ^ n)⁻¹ (b * q) (c * q) q ((c * q) * q ^ n / (b * q))) := by
      rw [Finset.sum_range_succ', if_neg (by omega), add_zero, phi21, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
      rw [qPoch_succ_left b q j, qPoch_succ_left c q j, pow_succ']
      have harg : c * q * q ^ n / (b * q) = c * q ^ n / b := by
        field_simp [hb, hq]
      rw [harg]
      have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (by simpa using (hcpow 0 (by omega)).symm)
      have hqj : qPoch q q j ≠ 0 := qPoch_q_ne_zero fun i hi => hqpow' i (by omega)
      have hqcj : qPoch (c * q) q j ≠ 0 := qPoch_ne_zero fun i hi => hcpow_shift i (by omega)
      field_simp [hb, h1c, hqj, hqcj]
    rw [hsum1, hsum2, ih b c hb hqpow' hcpow', ih (b * q) (c * q) hb_shift hqpow' hcpow_shift]
    have hcb : c * q / (b * q) = c / b := by field_simp [hb, hq]
    rw [hcb]
    have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (by simpa using (hcpow 0 (by omega)).symm)
    have hcn : qPoch c q n ≠ 0 := qPoch_ne_zero hcpow'
    have hcn_shift : qPoch (c * q) q n ≠ 0 := qPoch_ne_zero hcpow_shift
    have hcn1 : qPoch c q (n + 1) ≠ 0 := qPoch_ne_zero hcpow
    rw [qPoch_succ (c / b) q n]
    have hc_eq1 : qPoch c q (n + 1) = qPoch c q n * (1 - c * q ^ n) := qPoch_succ c q n
    have hc_eq2 : qPoch c q (n + 1) = (1 - c) * qPoch (c * q) q n := qPoch_succ_left c q n
    have hqcs : qPoch (c * q) q n = qPoch c q n * (1 - c * q ^ n) / (1 - c) := by
      have hceq : (1 - c) * qPoch (c * q) q n = qPoch c q n * (1 - c * q ^ n) :=
        hc_eq2.symm.trans hc_eq1
      rw [← hceq]; field_simp [h1c]
    have h1cqn : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hcpow n (by omega)).symm
    rw [hc_eq2, hqcs]
    field_simp [h1c, hcn, hb, h1cqn]
    ring

/-! ### Section 4: Part 2 — Jackson's Transformation III.8 (`₂φ₁ ↔ ₃φ₁`) -/

private theorem phi21_eq_phi31 {K : Type} [Field K] (n : ℕ) (b c q z : K)
    (hq : q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (hqpow : ∀ j < n, q ^ (j + 1) ≠ 1)
    (hcpow : ∀ j < n, c * q ^ j ≠ 1)
    (hbc : ∀ j < n, b * q ^ (j + 1) ≠ c * q ^ n) :
    phi21 n (q ^ n)⁻¹ b c q z =
      qPoch (c / b) q n / qPoch c q n * b ^ n *
        phi31 n (q ^ n)⁻¹ b (q / z) (b * q / (c * q ^ n)) q (z / c) := by
  have hc_n : qPoch c q n ≠ 0 := qPoch_ne_zero hcpow
  have hexp :
      phi31 n (q ^ n)⁻¹ b (q / z) (b * q / (c * q ^ n)) q (z / c) =
      ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1),
        qPoch (q ^ n)⁻¹ q j * qPoch b q j / (qPoch q q j * qPoch (b * q / (c * q ^ n)) q j) *
          ((-1) ^ j * (q ^ (j * (j - 1) / 2))⁻¹) * (z / c) ^ j *
          (qPoch (q ^ j)⁻¹ q m / qPoch q q m * ((q / z) * q ^ j) ^ m) := by
    rw [phi31]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qPoch_eq_sum_qbinom j (q / z) q hq (fun i hi => hqpow i (by omega))]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hexp]
  have hswap :
      ∀ (N : ℕ) (f : ℕ → ℕ → K),
        (∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (j + 1), f j m) =
        ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - k + 1), f (k + m) m := by
    intro N
    induction N with
    | zero => intro f; simp
    | succ N ih =>
      intro f
      rw [Finset.sum_range_succ (n := N + 1), ih f]
      rw [Finset.sum_range_succ (n := N + 1) (f := fun k => ∑ m ∈ Finset.range (N + 1 - k + 1), f (k + m) m)]
      have hsplit_rhs :
          (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1 - k + 1), f (k + m) m) =
          (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - k + 1), f (k + m) m) +
          ∑ k ∈ Finset.range (N + 1), f (N + 1) (N - k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [show N + 1 - k = (N - k) + 1 by omega, Finset.sum_range_succ]
        congr 1; congr 1; omega
      rw [hsplit_rhs, Nat.sub_self, Finset.sum_range_one, add_zero]
      rw [add_assoc (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - k + 1), f (k + m) m)]
      congr 1
      rw [Finset.sum_range_succ' (n := N + 1)]
      congr 1
      simpa [Nat.add_sub_cancel] using (sum_range_rev (fun m => f (N + 1) (m + 1)) (N + 1)).symm
  rw [hswap n, phi21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
  have hck : qPoch c q k ≠ 0 := qPoch_ne_zero fun j hj => hcpow j (by omega)
  have hden_k : qPoch (b * q / (c * q ^ n)) q k ≠ 0 := by
    refine qPoch_ne_zero fun j hj => ?_
    intro heq
    have hne : c * q ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero n hq)
    have h1 : b * q * q ^ j = c * q ^ n := by
      have := congrArg (· * (c * q ^ n)) heq
      simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
    rw [mul_assoc, ← pow_succ'] at h1
    exact hbc j (by omega) h1
  have hinner :
      (∑ m ∈ Finset.range (n - k + 1),
        qPoch (q ^ n)⁻¹ q (k + m) * qPoch b q (k + m) /
          (qPoch q q (k + m) * qPoch (b * q / (c * q ^ n)) q (k + m)) *
          ((-1) ^ (k + m) * (q ^ ((k + m) * (k + m - 1) / 2))⁻¹) * (z / c) ^ (k + m) *
          (qPoch (q ^ (k + m))⁻¹ q m / qPoch q q m * (q / z * q ^ (k + m)) ^ m)) =
      qPoch (q ^ n)⁻¹ q k * qPoch b q k /
        (qPoch q q k * qPoch (b * q / (c * q ^ n)) q k) *
        ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (z / c) ^ k *
        phi21 (n - k) (q ^ (n - k))⁻¹ (b * q ^ k) (b * q / (c * q ^ n) * q ^ k) q
          (b * q / (c * q ^ n) * q ^ k * q ^ (n - k) / (b * q ^ k)) := by
    rw [phi21, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hqm : qPoch q q m ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
    have hqkm : qPoch q q (k + m) ≠ 0 := qPoch_q_ne_zero fun j hj => hqpow j (by omega)
    have hden_m : qPoch (b * q / (c * q ^ n) * q ^ k) q m ≠ 0 := by
      refine qPoch_ne_zero fun j hj => ?_
      intro heq
      have hne : c * q ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero n hq)
      have h1 : b * q * q ^ k * q ^ j = c * q ^ n := by
        have := congrArg (· * (c * q ^ n)) heq
        simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
      have h2 : b * q ^ (k + j + 1) = c * q ^ n := by
        rw [← h1, pow_succ, pow_add]; ring
      exact hbc (k + j) (by omega) h2
    rw [qPoch_add (q ^ n)⁻¹ q k m, qPoch_add b q k m, qPoch_add (b * q / (c * q ^ n)) q k m]
    have hq_inv_shift : (q ^ n)⁻¹ * q ^ k = (q ^ (n - k))⁻¹ := by
      have hqn : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add]; congr 1; omega
      rw [hqn]; field_simp [pow_ne_zero _ hq]
    rw [hq_inv_shift]
    have hQrev := qPoch_inv_shift (a := q) hq hq (show m ≤ k + m by omega)
    have hqsimp' : q / (q * q ^ (k + m)) = (q ^ (k + m))⁻¹ := by
      field_simp [hq, pow_ne_zero _ hq]
    rw [hqsimp', Nat.add_sub_cancel] at hQrev
    have hQrev_eq : qPoch (q ^ (k + m))⁻¹ q m / qPoch q q (k + m) =
        (-1) ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q k * (q ^ m * q ^ ((k + m) * m))) := by
      generalize qPoch (q ^ (k + m))⁻¹ q m = Qrev at hQrev ⊢
      field_simp [hqk, hqkm, pow_ne_zero m hq, pow_ne_zero ((k + m) * m) hq]
      calc Qrev * qPoch q q k * q ^ m * q ^ ((k + m) * m)
          = qPoch q q k * Qrev * (q ^ m * q ^ ((k + m) * m)) := by ring
        _ = qPoch q q (k + m) * ((-1) ^ m * q ^ (m * (m + 1) / 2)) := hQrev
        _ = _ := by ring
    have harg : b * q / (c * q ^ n) * q ^ k * q ^ (n - k) / (b * q ^ k) = q / (c * q ^ k) := by
      have hqn : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add]; congr 1; omega
      rw [hqn]; field_simp [hb, hc, pow_ne_zero _ hq]
    rw [harg]
    have hq_nat2 :
        k * (k - 1) / 2 + m * (m + 1) / 2 + m * k = (k + m) * (k + m - 1) / 2 + m := by
      have hd1 : 2 ∣ k * (k - 1) := by
        cases k with
        | zero => simp
        | succ k' => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k').two_dvd
      have hd2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      have hd3 : 2 ∣ (k + m) * (k + m - 1) := by
        cases hkm0 : k + m with
        | zero => simp
        | succ t => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have hlin : k * (k - 1) + m * (m + 1) + 2 * (m * k) = (k + m) * (k + m - 1) + 2 * m := by
        cases k with
        | zero =>
          cases m with
          | zero => simp
          | succ m' => simp; ring
        | succ k' =>
          have h1 : k' + 1 + m - 1 = k' + m := by omega
          rw [h1]; simp; ring
      omega
    have hq_pow2 :
        q ^ (k * (k - 1) / 2) * q ^ (m * (m + 1) / 2) * q ^ (m * k) =
          q ^ ((k + m) * (k + m - 1) / 2) * q ^ m := by
      rw [← pow_add, ← pow_add, ← pow_add, hq_nat2]
    have hpow_qm : (q / z * q ^ (k + m)) ^ m = q ^ m * q ^ ((k + m) * m) / z ^ m := by
      rw [mul_pow, div_pow, ← pow_mul]; ring
    have hpow_zc : (z / c) ^ (k + m) = (z / c) ^ k * (z ^ m / c ^ m) := by
      rw [pow_add, div_pow z c m]
    have hpow_arg : (q / (c * q ^ k)) ^ m = q ^ m / (c ^ m * q ^ (m * k)) := by
      rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm k m]
    have hsign_m : (-1 : K) ^ (k + m) * (-1) ^ m = (-1) ^ k := by
      rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    have hrearr :
        qPoch (q ^ n)⁻¹ q k * qPoch (q ^ (n - k))⁻¹ q m * (qPoch b q k * qPoch (b * q ^ k) q m) /
          (qPoch q q (k + m) * (qPoch (b * q / (c * q ^ n)) q k * qPoch (b * q / (c * q ^ n) * q ^ k) q m)) *
          ((-1) ^ (k + m) * (q ^ ((k + m) * (k + m - 1) / 2))⁻¹) * (z / c) ^ (k + m) *
          (qPoch (q ^ (k + m))⁻¹ q m / qPoch q q m * (q / z * q ^ (k + m)) ^ m) =
        (qPoch (q ^ (k + m))⁻¹ q m / qPoch q q (k + m)) *
          (qPoch (q ^ n)⁻¹ q k * qPoch (q ^ (n - k))⁻¹ q m * (qPoch b q k * qPoch (b * q ^ k) q m) /
          (qPoch q q m * (qPoch (b * q / (c * q ^ n)) q k * qPoch (b * q / (c * q ^ n) * q ^ k) q m)) *
          ((-1) ^ (k + m) * (q ^ ((k + m) * (k + m - 1) / 2))⁻¹) * (z / c) ^ (k + m) *
          (q / z * q ^ (k + m)) ^ m) := by ring
    rw [hrearr, hQrev_eq, hpow_qm, hpow_zc, hpow_arg]
    generalize qPoch (b * q / (c * q ^ n)) q k = Dk at hden_k ⊢
    generalize qPoch (b * q / (c * q ^ n) * q ^ k) q m = Dm at hden_m ⊢
    generalize qPoch (q ^ n)⁻¹ q k = Q1
    generalize qPoch (q ^ (n - k))⁻¹ q m = Q2
    generalize qPoch b q k = B1
    generalize qPoch (b * q ^ k) q m = B2
    field_simp [hqk, hqm, hden_k, hden_m, pow_ne_zero _ hq, pow_ne_zero _ hc, pow_ne_zero _ hz]
    have hq_lhs : q ^ ((k + m) * (k + m - 1) / 2) =
        q ^ (k * (k - 1) / 2) * q ^ (m * (m + 1) / 2) * q ^ (m * k) / q ^ m := by
      rw [hq_pow2]; field_simp [pow_ne_zero m hq]
    rw [hq_lhs, ← hsign_m]
    field_simp [pow_ne_zero m hq]
  rw [hinner]
  have hcv := phi21_qChuVandermonde_alt (n - k) (b * q ^ k) (b * q / (c * q ^ n) * q ^ k) q hq
    (mul_ne_zero hb (pow_ne_zero k hq))
    (fun j hj => hqpow j (by omega))
    (fun j hj => by
      intro heq
      have hne : c * q ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero n hq)
      have h1 : b * q * q ^ k * q ^ j = c * q ^ n := by
        have := congrArg (· * (c * q ^ n)) heq
        simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
      have h2 : b * q ^ (k + j + 1) = c * q ^ n := by
        rw [← h1, pow_succ, pow_add]; ring
      exact hbc (k + j) (by omega) h2)
  rw [hcv]
  have hratio_cb : b * q / (c * q ^ n) * q ^ k / (b * q ^ k) = q / (c * q ^ n) := by
    field_simp [hb, hc, pow_ne_zero _ hq]
  rw [hratio_cb]
  have hmerge :
      qPoch (b * q / (c * q ^ n)) q k * qPoch (b * q / (c * q ^ n) * q ^ k) q (n - k) =
      qPoch (b * q / (c * q ^ n)) q n := by
    rw [← qPoch_add, Nat.add_sub_of_le hkn]
  have hC_rev := qPoch_inv_shift (a := c) hc hq (show n - k ≤ n by omega)
  have hsub_sub : n - (n - k) = k := by omega
  rw [hsub_sub] at hC_rev
  have hCB_rev := qPoch_inv_shift (a := c / b) (div_ne_zero hc hb) hq (le_refl n)
  rw [Nat.sub_self, qPoch_zero, one_mul] at hCB_rev
  have hcb_simp : q / (c / b * q ^ n) = b * q / (c * q ^ n) := by
    field_simp [hb, hc, pow_ne_zero n hq]
  rw [hcb_simp] at hCB_rev
  have hden_n : qPoch (b * q / (c * q ^ n)) q n ≠ 0 := by
    refine qPoch_ne_zero fun j hj => ?_
    intro heq
    have hne : c * q ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero n hq)
    have h1 : b * q * q ^ j = c * q ^ n := by
      have := congrArg (· * (c * q ^ n)) heq
      simpa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] using this
    rw [mul_assoc, ← pow_succ'] at h1
    exact hbc j hj h1
  have hden_nk : qPoch (b * q / (c * q ^ n) * q ^ k) q (n - k) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmerge
    exact hden_n hmerge.symm
  have hCB_eq : qPoch (c / b) q n =
      qPoch (b * q / (c * q ^ n)) q n * ((c / b) ^ n * q ^ (n * n)) /
        ((-1) ^ n * q ^ (n * (n + 1) / 2)) := by
    rw [hCB_rev]
    field_simp [pow_ne_zero _ hq]
  have hC_eq : qPoch (q / (c * q ^ n)) q (n - k) =
      qPoch c q n * ((-1) ^ (n - k) * q ^ ((n - k) * (n - k + 1) / 2)) /
        (qPoch c q k * (c ^ (n - k) * q ^ (n * (n - k)))) := by
    rw [← hC_rev]
    field_simp [hck, pow_ne_zero _ hc, pow_ne_zero _ hq]
  rw [hCB_eq, hC_eq, ← hmerge]
  have hpow_c : c ^ n = c ^ k * c ^ (n - k) := by rw [← pow_add]; congr 1; omega
  have hsign2 : (-1 : K) ^ k * (-1) ^ (n - k) = (-1) ^ n := by
    rw [← pow_add]; congr 1; omega
  have hq_nat3 :
      n * n + (n - k) * (n - k + 1) / 2 =
        n * (n + 1) / 2 + k * (k - 1) / 2 + n * (n - k) := by
    have hd1 : 2 ∣ (n - k) * (n - k + 1) := (Nat.even_mul_succ_self (n - k)).two_dvd
    have hd2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hd3 : 2 ∣ k * (k - 1) := by
      cases k with
      | zero => simp
      | succ k' => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k').two_dvd
    have hlin : 2 * (n * n) + (n - k) * (n - k + 1) =
        n * (n + 1) + k * (k - 1) + 2 * (n * (n - k)) := by
      cases k with
      | zero => simp; ring
      | succ k' =>
        have hk' : k' + 1 ≤ n := hkn
        simp only [Nat.add_sub_cancel]
        zify [hk']
        ring
    omega
  have hq_pow3 :
      q ^ (n * n) * q ^ ((n - k) * (n - k + 1) / 2) =
        q ^ (n * (n + 1) / 2) * q ^ (k * (k - 1) / 2) * q ^ (n * (n - k)) := by
    rw [← pow_add, ← pow_add, ← pow_add, hq_nat3]
  rw [div_pow c b n, div_pow z c k]
  generalize qPoch (q ^ n)⁻¹ q k = Qk
  generalize qPoch (b * q / (c * q ^ n)) q k = Dk at hden_k ⊢
  generalize qPoch (b * q / (c * q ^ n) * q ^ k) q (n - k) = Dnk at hden_nk ⊢
  field_simp [hqk, hck, hc_n, hden_k, hden_nk, pow_ne_zero _ hb, pow_ne_zero _ hc, pow_ne_zero _ hq]
  rw [hpow_c]
  calc Qk * qPoch b q k * (-1) ^ n * q ^ (n * (n + 1) / 2) * q ^ (k * (k - 1) / 2) *
        c ^ k * c ^ (n - k) * q ^ (n * (n - k))
      = Qk * qPoch b q k *
        ((-1) ^ n * (q ^ (n * (n + 1) / 2) * q ^ (k * (k - 1) / 2) * q ^ (n * (n - k)))) *
        (c ^ k * c ^ (n - k)) := by ring
    _ = Qk * qPoch b q k *
        (((-1) ^ k * (-1) ^ (n - k)) * (q ^ (n * n) * q ^ ((n - k) * (n - k + 1) / 2))) *
        (c ^ k * c ^ (n - k)) := by rw [hsign2, hq_pow3]
    _ = _ := by ring

/-! ### Section 5: Parts 3–5 — Quadratic Transformation & Closed-Form Summation -/

/-- Expansion of `(y; q⁻¹)_k / (q; q)_k` in the base-`q⁻²` Pochhammer basis `(y; q⁻²)_m`. -/
private lemma qPoch_inv_expand {K : Type} [Field K] (k : ℕ) (y q : K)
    (hq : q ≠ 0) (hqpow : ∀ j < 2 * k, q ^ (j + 1) ≠ 1) :
    qPoch y q⁻¹ k / qPoch q q k =
      ∑ m ∈ Finset.range (k + 1),
        if k ≤ 2 * m then
          q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
            (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
            qPoch y (q ^ 2)⁻¹ m
        else 0 := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    have hqpow' : ∀ j < 2 * k, q ^ (j + 1) ≠ 1 := fun j hj => hqpow j (by omega)
    have h1qk : 1 - q * q ^ k ≠ 0 := sub_ne_zero.mpr (by
      have := hqpow k (by omega); simpa [pow_succ'] using this.symm)
    rw [qPoch_succ y q⁻¹ k, qPoch_succ q q k, div_mul_eq_div_div, mul_div_right_comm,
      ih hqpow', Finset.sum_mul, Finset.sum_div]
    have hstep_term : ∀ m ∈ Finset.range (k + 1),
        (if k ≤ 2 * m then
          q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
            (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
            qPoch y (q ^ 2)⁻¹ m
        else 0) * (1 - y * q⁻¹ ^ k) / (1 - q * q ^ k) =
        (if k + 1 ≤ 2 * m then
          q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
            (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k - 1)) *
            qPoch y (q ^ 2)⁻¹ m / (1 - q * q ^ k)
        else 0) +
        (if k ≤ 2 * m then
          q ^ ((2 * m - k) * (2 * m - k - 1) / 2 + (2 * m - k)) /
            (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
            qPoch y (q ^ 2)⁻¹ (m + 1) / (1 - q * q ^ k)
        else 0) := by
      intro m hm
      rw [Finset.mem_range] at hm
      by_cases hle : k ≤ 2 * m
      · have hlin : qPoch y (q ^ 2)⁻¹ m * (1 - y * q⁻¹ ^ k) =
            (1 - q ^ (2 * m - k)) * qPoch y (q ^ 2)⁻¹ m +
              q ^ (2 * m - k) * qPoch y (q ^ 2)⁻¹ (m + 1) := by
          rw [qPoch_succ y (q ^ 2)⁻¹ m]
          have hqinv : q ^ (2 * m - k) * ((q ^ 2)⁻¹) ^ m = q⁻¹ ^ k := by
            rw [inv_pow, inv_pow, ← pow_mul]
            have h2m : q ^ (2 * m) = q ^ k * q ^ (2 * m - k) := by
              rw [← pow_add]; congr 1; omega
            rw [h2m]
            field_simp [pow_ne_zero _ hq]
          calc qPoch y (q ^ 2)⁻¹ m * (1 - y * q⁻¹ ^ k)
              = qPoch y (q ^ 2)⁻¹ m * (1 - y * (q ^ (2 * m - k) * ((q ^ 2)⁻¹) ^ m)) := by
                rw [hqinv]
            _ = _ := by ring
        by_cases hlt : k + 1 ≤ 2 * m
        · simp only [hle, hlt, ↓reduceIte]
          have hsub1 : 2 * m - k = (2 * m - k - 1) + 1 := by omega
          have hqpoch_r : qPoch q q (2 * m - k) =
              qPoch q q (2 * m - k - 1) * (1 - q ^ (2 * m - k)) := by
            conv_lhs => rw [hsub1, qPoch_succ]
            congr 2; rw [← pow_succ', ← hsub1]
          have h1qr : 1 - q ^ (2 * m - k) ≠ 0 := sub_ne_zero.mpr (by
            have := hqpow (2 * m - k - 1) (by omega)
            rw [← hsub1] at this; exact this.symm)
          have hqr1 : qPoch q q (2 * m - k - 1) ≠ 0 :=
            qPoch_q_ne_zero fun j hj => hqpow j (by omega)
          have hqkm : qPoch (q ^ 2) (q ^ 2) (k - m) ≠ 0 :=
            qPoch_qsq_ne_zero fun j hj => hqpow j (by omega)
          rw [mul_assoc, hlin, mul_add, add_div, pow_add]
          congr 1
          · rw [hqpoch_r]; field_simp [h1qr, hqr1, hqkm, h1qk]
          · ring
        · have heq : 2 * m = k := by omega
          simp only [hle, hlt, ↓reduceIte, zero_add]
          rw [heq, Nat.sub_self] at hlin ⊢
          simp only [pow_zero, sub_self, zero_mul, zero_add, one_mul] at hlin
          rw [add_zero, mul_assoc, hlin]
      · have hlt : ¬ (k + 1 ≤ 2 * m) := by omega
        simp [hle, hlt]
    rw [Finset.sum_congr rfl hstep_term, Finset.sum_add_distrib]
    have hshift :
        (∑ m ∈ Finset.range (k + 1),
          if k ≤ 2 * m then
            q ^ ((2 * m - k) * (2 * m - k - 1) / 2 + (2 * m - k)) /
              (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
              qPoch y (q ^ 2)⁻¹ (m + 1) / (1 - q * q ^ k)
          else 0) =
        ∑ m ∈ Finset.range (k + 1 + 1),
          if 1 ≤ m ∧ k + 2 ≤ 2 * m then
            q ^ ((2 * (m - 1) - k) * (2 * (m - 1) - k - 1) / 2 + (2 * (m - 1) - k)) /
              (qPoch (q ^ 2) (q ^ 2) (k - (m - 1)) * qPoch q q (2 * (m - 1) - k)) *
              qPoch y (q ^ 2)⁻¹ m / (1 - q * q ^ k)
          else 0 := by
      rw [Finset.sum_range_succ' (n := k + 1)]
      simp only [show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : (k ≤ 2 * m) ↔ (1 ≤ m + 1 ∧ k + 2 ≤ 2 * (m + 1)) := by omega
      by_cases h : k ≤ 2 * m
      · rw [if_pos h, if_pos (hiff.mp h)]; simp only [Nat.add_sub_cancel]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    have hpad :
        (∑ m ∈ Finset.range (k + 1),
          if k + 1 ≤ 2 * m then
            q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
              (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k - 1)) *
              qPoch y (q ^ 2)⁻¹ m / (1 - q * q ^ k)
          else 0) =
        ∑ m ∈ Finset.range (k + 1 + 1),
          if m ≤ k ∧ k + 1 ≤ 2 * m then
            q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
              (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k - 1)) *
              qPoch y (q ^ 2)⁻¹ m / (1 - q * q ^ k)
          else 0 := by
      rw [Finset.sum_range_succ (n := k + 1)]
      simp only [show ¬(k + 1 ≤ k) by omega, false_and, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hmk : m ≤ k := by omega
      simp [hmk]
    rw [hpad, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases h1 : k + 1 ≤ 2 * m
    · rw [if_pos h1]
      by_cases hmk : m ≤ k
      · by_cases h2 : 1 ≤ m ∧ k + 2 ≤ 2 * m
        · rw [if_pos ⟨hmk, h1⟩, if_pos h2]
          set r := 2 * m - (k + 1) with hr_def
          set j := k - m with hj_def
          have hr1 : 2 * m - k = r + 1 := by omega
          have hr2 : 2 * m - k - 1 = r := by omega
          have hr3 : 2 * (m - 1) - k = r - 1 := by omega
          have hj1 : k + 1 - m = j + 1 := by omega
          have hj2 : k - (m - 1) = j + 1 := by omega
          have htri1 : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
            have hd1 : 2 ∣ r * (r - 1) := by
              cases r with
              | zero => omega
              | succ r' => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self r').two_dvd
            have hd2 : 2 ∣ (r + 1) * r := by
              simpa [Nat.mul_comm] using (Nat.even_mul_succ_self r).two_dvd
            have hlin : (r + 1) * r = r * (r - 1) + 2 * r := by
              cases r with
              | zero => omega
              | succ r' => simp; ring
            omega
          have htri2 : (r - 1) * (r - 1 - 1) / 2 + (r - 1) = r * (r - 1) / 2 := by
            cases r with
            | zero => omega
            | succ r' =>
              cases r' with
              | zero => simp
              | succ r'' =>
                have hd1 : 2 ∣ (r'' + 1) * r'' := by
                  simpa [Nat.mul_comm] using (Nat.even_mul_succ_self r'').two_dvd
                have hd2 : 2 ∣ (r'' + 1 + 1) * (r'' + 1) := by
                  simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (r'' + 1)).two_dvd
                have hlin : (r'' + 1) * r'' + 2 * (r'' + 1) = (r'' + 1 + 1) * (r'' + 1) := by ring
                simp only [Nat.add_sub_cancel]
                omega
          rw [hr2, hr1, hr3, hj1, hj2, htri1, htri2]
          have hqsq_j : qPoch (q ^ 2) (q ^ 2) j ≠ 0 :=
            qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
          have hqsq_j1 : qPoch (q ^ 2) (q ^ 2) (j + 1) ≠ 0 :=
            qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
          have hq_r : qPoch q q r ≠ 0 := qPoch_q_ne_zero fun i hi => hqpow i (by omega)
          have hq_r1 : qPoch q q (r - 1) ≠ 0 := qPoch_q_ne_zero fun i hi => hqpow i (by omega)
          have hpoch_j : qPoch (q ^ 2) (q ^ 2) (j + 1) =
              qPoch (q ^ 2) (q ^ 2) j * (1 - q ^ 2 * (q ^ 2) ^ j) := qPoch_succ _ _ _
          have hpoch_r : qPoch q q r = qPoch q q (r - 1) * (1 - q * q ^ (r - 1)) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, qPoch_succ]
          have h1qj : 1 - q ^ 2 * (q ^ 2) ^ j ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hpoch_j; exact hqsq_j1 hpoch_j
          have h1qr : 1 - q * q ^ (r - 1) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hpoch_r; exact hq_r hpoch_r
          rw [hpoch_j, hpoch_r, pow_add]
          field_simp [hqsq_j, hq_r1, h1qj, h1qr, h1qk]
          have hsum_exp : q ^ r * (q ^ 2 * (q ^ 2) ^ j) = q * q ^ k := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
            congr 1; omega
          have hqr_eq : q * q ^ (r - 1) = q ^ r := by
            rw [← pow_succ']; congr 1; omega
          rw [hqr_eq, ← hsum_exp]
          ring
        · have h2m : 2 * m = k + 1 := by omega
          rw [if_pos ⟨hmk, h1⟩, if_neg h2, add_zero]
          have hr0 : 2 * m - (k + 1) = 0 := by omega
          have hr1 : 2 * m - k = 1 := by omega
          have hj1 : k + 1 - m = (k - m) + 1 := by omega
          rw [hr0, hr1, hj1]
          simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, qPoch_zero, mul_one]
          rw [qPoch_succ (q ^ 2) (q ^ 2) (k - m)]
          have hqsq_j : qPoch (q ^ 2) (q ^ 2) (k - m) ≠ 0 :=
            qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
          have hmatch : q ^ 2 * (q ^ 2) ^ (k - m) = q * q ^ k := by
            rw [← pow_mul, ← pow_add, ← pow_succ']
            congr 1; omega
          rw [hmatch]
          field_simp [hqsq_j, h1qk]
          simp
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        have h2 : 1 ≤ k + 1 ∧ k + 2 ≤ 2 * (k + 1) := by omega
        rw [if_neg (by omega), if_pos h2, zero_add]
        have hr1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
        have hr2 : 2 * k - k = k := by omega
        simp only [Nat.add_sub_cancel, Nat.sub_self, hr1, hr2, qPoch_zero, one_mul]
        have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
          have hd1 : 2 ∣ k * (k - 1) := by
            cases k with
            | zero => simp
            | succ k' => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k').two_dvd
          have hd2 : 2 ∣ (k + 1) * k := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
          have hlin : k * (k - 1) + 2 * k = (k + 1) * k := by
            cases k with
            | zero => simp
            | succ k' => simp; ring
          omega
        rw [htri, qPoch_succ q q k]
        have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero fun i hi => hqpow i (by omega)
        field_simp [hqk, h1qk]
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega), add_zero]

/-- Pure algebraic telescoping step for `inner_quad_sum`. -/
private lemma inner_quad_step_alg {K : Type} [Field K]
    (A d q X Y Z Pa Pb Pab Pq2 Pq s : K)
    (hPab : Pab ≠ 0) (hPq2 : Pq2 ≠ 0) (hPq : Pq ≠ 0)
    (hD1 : 1 + A * q * (d * q) * (X * Y * Y * q) ≠ 0)
    (hD2 : 1 - Y * Y * q ^ 2 ≠ 0)
    (hD3 : 1 - X * q ≠ 0)
    (hD4 : 1 - X * X * Y * Y * q ^ 4 ≠ 0) :
    Pa * (1 - A * q * (X * Y * Y * q)) * (Pb * (1 - d * q * (X * Y * Y * q))) /
        (Pab * (1 + A * q * (d * q) * (X * Y * Y * q))) *
        (1 + A * d * (X * Y * Y * q ^ 3)) * (s * (-1) * (Z * X)) /
        (Pq2 * (1 - Y * Y * q ^ 2) * (Pq * (1 - X * q))) -
      (1 + A) * (1 + d) / (1 - X * X * Y * Y * q ^ 4) * (X * X * Y * Y * q ^ 3) *
        (Pa * (1 - A * q * (X * Y * Y * q)) * (Pb * (1 - d * q * (X * Y * Y * q))) /
          (Pab * (1 + A * q * (d * q) * (X * Y * Y * q))) * (s * (-1) * Z) /
          (Pq2 * (1 - Y * Y * q ^ 2) * Pq)) =
    Pa * (1 - A * q * (X * Y * Y * q)) * (Pb * (1 - d * q * (X * Y * Y * q))) /
        (Pab * (1 + A * q * (d * q) * (X * Y * Y * q))) * (s * (-1) * Z) /
        (Pq2 * (1 - Y * Y * q ^ 2) * Pq) *
        (1 - A * q * (X * Y * Y * q ^ 2)) * (1 - d * q * (X * Y * Y * q ^ 2)) /
        (1 - X * X * Y * Y * q ^ 4) * X -
      Pa * Pb / Pab * (s * (Z * X)) / (Pq2 * (Pq * (1 - X * q))) *
        (1 - A * q * (X * Y * Y * q)) * (1 - d * q * (X * Y * Y * q)) /
        (1 - X * X * Y * Y * q ^ 4) * (X * q) := by
  generalize h1 : 1 + A * q * (d * q) * (X * Y * Y * q) = D1 at hD1 ⊢
  generalize h2 : 1 - Y * Y * q ^ 2 = D2 at hD2 ⊢
  generalize h3 : 1 - X * q = D3 at hD3 ⊢
  generalize h4 : 1 - X * X * Y * Y * q ^ 4 = D4 at hD4 ⊢
  field_simp [hPab, hPq2, hPq, hD1, hD2, hD3, hD4]
  rw [← h1, ← h2, ← h3, ← h4]
  ring

/-- Inner `j`-sum for the quadratic transformation, proved by creative telescoping. -/
private lemma inner_quad_sum {K : Type} [Field K] (m : ℕ) (A d q : K)
    (hqpow : ∀ j < 2 * m, q ^ (j + 1) ≠ 1)
    (hden : ∀ j < 2 * m, -(A * d) * q ^ j ≠ 1) :
    (∑ j ∈ Finset.range (m + 1),
      qPoch A q (m + j) * qPoch d q (m + j) / qPoch (-(A * d)) q (m + j) *
        ((-1) ^ j * q ^ ((m - j) * (m - j - 1) / 2)) /
        (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m - j))) =
      qPoch (A ^ 2) (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m /
        (qPoch (q ^ 2) (q ^ 2) m * qPoch (-(A * d)) q (2 * m)) * q ^ (m * m) := by
  induction m generalizing A d with
  | zero => simp [qPoch_zero]
  | succ m ih =>
    have hqpow' : ∀ j < 2 * m, q ^ (j + 1) ≠ 1 := fun j hj => hqpow j (by omega)
    have hden' : ∀ j < 2 * m, -(A * q * (d * q)) * q ^ j ≠ 1 := fun j hj => by
      have := hden (j + 2) (by omega)
      have hpow : -(A * q * (d * q)) * q ^ j = -(A * d) * q ^ (j + 2) := by
        rw [pow_succ, pow_succ]; ring
      rw [hpow]; exact this
    have h1q2m2 : 1 - q ^ (2 * m + 2) ≠ 0 := sub_ne_zero.mpr (by
      have := hqpow (2 * m + 1) (by omega); exact this.symm)
    have h1ad0 : 1 + A * d ≠ 0 := by
      have := hden 0 (by omega)
      rw [pow_zero, mul_one] at this
      intro h0
      have h1 : A * d = -1 := eq_neg_of_add_eq_zero_right h0
      rw [h1, neg_neg] at this
      exact this rfl
    have h1ad1 : 1 + A * d * q ≠ 0 := by
      have := hden 1 (by omega)
      rw [pow_one] at this
      intro h0
      have h1 : A * d * q = -1 := eq_neg_of_add_eq_zero_right h0
      have h2 : -(A * d) * q = -(A * d * q) := by ring
      rw [h2, h1, neg_neg] at this
      exact this rfl
    let a := A * q
    let b := d * q
    let U : ℕ → K := fun j =>
      if j ≤ m then
        qPoch a q (m + j) * qPoch b q (m + j) / qPoch (-(a * b)) q (m + j) *
          ((-1) ^ j * q ^ ((m - j) * (m - j - 1) / 2)) /
          (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m - j))
      else 0
    let V : ℕ → K := fun j =>
      if j ≤ m then
        qPoch a q (m + j) * qPoch b q (m + j) / qPoch (-(a * b)) q (m + j) *
          (1 + A * d * q ^ (m + j + 1)) *
          ((-1) ^ j * q ^ ((m + 1 - j) * (m - j) / 2)) /
          (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m + 1 - j))
      else
        qPoch a q (2 * m + 1) * qPoch b q (2 * m + 1) / qPoch (-(a * b)) q (2 * m) *
          (-1) ^ (m + 1) / qPoch (q ^ 2) (q ^ 2) (m + 1)
    let W : ℕ → K := fun j =>
      if j ≤ m then
        U j * (1 - a * q ^ (m + j)) * (1 - b * q ^ (m + j)) / (1 - q ^ (2 * m + 2)) *
          q ^ (m - j)
      else 0
    let c : K := (1 + A) * (1 + d) / (1 - q ^ (2 * m + 2)) * q ^ (2 * m + 1)
    have hLHS_fac :
        (∑ j ∈ Finset.range (m + 1 + 1),
          qPoch A q (m + 1 + j) * qPoch d q (m + 1 + j) / qPoch (-(A * d)) q (m + 1 + j) *
            ((-1) ^ j * q ^ ((m + 1 - j) * (m + 1 - j - 1) / 2)) /
            (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m + 1 - j))) =
        (1 - A) * (1 - d) / ((1 + A * d) * (1 + A * d * q)) *
          ∑ j ∈ Finset.range (m + 1 + 1), V j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub1 : m + 1 - j - 1 = m - j := by omega
      rw [hsub1]
      have hA_sh : qPoch A q (m + 1 + j) = (1 - A) * qPoch a q (m + j) := by
        rw [show m + 1 + j = (m + j) + 1 by omega, qPoch_succ_left]
      have hd_sh : qPoch d q (m + 1 + j) = (1 - d) * qPoch b q (m + j) := by
        rw [show m + 1 + j = (m + j) + 1 by omega, qPoch_succ_left]
      have hden_mj : qPoch (-(A * d)) q (m + 1 + j) ≠ 0 :=
        qPoch_ne_zero fun i hi => hden i (by omega)
      have hqsq_j : qPoch (q ^ 2) (q ^ 2) j ≠ 0 :=
        qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
      have hq_mj : qPoch q q (m + 1 - j) ≠ 0 :=
        qPoch_q_ne_zero fun i hi => hqpow i (by omega)
      by_cases hjm : j ≤ m
      · have had_sh :
            qPoch (-(A * d)) q (m + 1 + j) * (1 + A * d * q ^ (m + j + 1)) =
            (1 + A * d) * (1 + A * d * q) * qPoch (-(a * b)) q (m + j) := by
          have h1 : qPoch (-(A * d)) q (m + 2 + j) =
              qPoch (-(A * d)) q (m + 1 + j) * (1 + A * d * q ^ (m + j + 1)) := by
            rw [show m + 2 + j = (m + 1 + j) + 1 by omega, qPoch_succ]
            congr 1; rw [show m + 1 + j = m + j + 1 by omega]; ring
          have h2 : qPoch (-(A * d)) q (m + 2 + j) =
              (1 + A * d) * (1 + A * d * q) * qPoch (-(a * b)) q (m + j) := by
            rw [show m + 2 + j = 2 + (m + j) by omega, qPoch_add]
            have h2a : qPoch (-(A * d)) q 2 = (1 + A * d) * (1 + A * d * q) := by
              rw [qPoch_succ, qPoch_succ, qPoch_zero]; ring
            have h2b : -(A * d) * q ^ 2 = -(a * b) := by dsimp [a, b]; ring
            rw [h2a, h2b]
          rw [← h1, h2]
        have hden_ab : qPoch (-(a * b)) q (m + j) ≠ 0 :=
          qPoch_ne_zero fun i hi => hden' i (by omega)
        have h1ad_mj : 1 + A * d * q ^ (m + j + 1) ≠ 0 := by
          have := hden (m + j + 1) (by omega)
          intro h0
          have h1 : A * d * q ^ (m + j + 1) = -1 := eq_neg_of_add_eq_zero_right h0
          have h2 : -(A * d) * q ^ (m + j + 1) = -(A * d * q ^ (m + j + 1)) := by ring
          rw [h2, h1, neg_neg] at this
          exact this rfl
        have had_div :
            1 / qPoch (-(A * d)) q (m + 1 + j) =
              (1 + A * d * q ^ (m + j + 1)) / qPoch (-(a * b)) q (m + j) /
                ((1 + A * d) * (1 + A * d * q)) := by
          rw [div_div, mul_comm (qPoch (-(a * b)) q (m + j)), ← had_sh]
          field_simp [hden_mj, hden_ab, h1ad0, h1ad1, h1ad_mj]
        rw [hA_sh, hd_sh]
        dsimp only [V]; rw [if_pos hjm]
        calc (1 - A) * qPoch a q (m + j) * ((1 - d) * qPoch b q (m + j)) /
              qPoch (-(A * d)) q (m + 1 + j) *
              ((-1) ^ j * q ^ ((m + 1 - j) * (m - j) / 2)) /
              (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m + 1 - j))
            = (1 - A) * qPoch a q (m + j) * ((1 - d) * qPoch b q (m + j)) *
              (1 / qPoch (-(A * d)) q (m + 1 + j)) *
              ((-1) ^ j * q ^ ((m + 1 - j) * (m - j) / 2)) /
              (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m + 1 - j)) := by ring
          _ = (1 - A) * qPoch a q (m + j) * ((1 - d) * qPoch b q (m + j)) *
              ((1 + A * d * q ^ (m + j + 1)) / qPoch (-(a * b)) q (m + j) /
                ((1 + A * d) * (1 + A * d * q))) *
              ((-1) ^ j * q ^ ((m + 1 - j) * (m - j) / 2)) /
              (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m + 1 - j)) := by rw [had_div]
          _ = _ := by ring
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        have had_top :
            qPoch (-(A * d)) q (m + 1 + (m + 1)) =
            (1 + A * d) * (1 + A * d * q) * qPoch (-(a * b)) q (2 * m) := by
          rw [show m + 1 + (m + 1) = 2 + 2 * m by omega, qPoch_add]
          have h2a : qPoch (-(A * d)) q 2 = (1 + A * d) * (1 + A * d * q) := by
            rw [qPoch_succ, qPoch_succ, qPoch_zero]; ring
          have h2b : -(A * d) * q ^ 2 = -(a * b) := by dsimp [a, b]; ring
          rw [h2a, h2b]
        have hden_ab : qPoch (-(a * b)) q (2 * m) ≠ 0 :=
          qPoch_ne_zero fun i hi => hden' i hi
        rw [hA_sh, hd_sh, had_top]
        dsimp only [V]; rw [if_neg hjm]
        have hm21 : m + (m + 1) = 2 * m + 1 := by omega
        rw [hm21, Nat.sub_self]
        simp only [zero_mul, Nat.zero_div, pow_zero, mul_one, qPoch_zero]
        field_simp [hden_ab, hqsq_j, h1ad0, h1ad1]
    have htele : ∀ j ∈ Finset.range (m + 1 + 1),
        V j - c * U j = W j - (if j = 0 then 0 else W (j - 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hqsq_j : qPoch (q ^ 2) (q ^ 2) j ≠ 0 :=
        qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
      have hq_mj1 : qPoch q q (m + 1 - j) ≠ 0 :=
        qPoch_q_ne_zero fun i hi => hqpow i (by omega)
      by_cases hjm : j ≤ m
      · have hden_ab : qPoch (-(a * b)) q (m + j) ≠ 0 :=
          qPoch_ne_zero fun i hi => hden' i (by omega)
        have hq_mj : qPoch q q (m - j) ≠ 0 :=
          qPoch_q_ne_zero fun i hi => hqpow i (by omega)
        have h1qmj : 1 - q ^ (m + 1 - j) ≠ 0 := sub_ne_zero.mpr (by
          have := hqpow (m - j) (by omega)
          rw [show m - j + 1 = m + 1 - j by omega] at this; exact this.symm)
        have hqpoch_mj : qPoch q q (m + 1 - j) = qPoch q q (m - j) * (1 - q ^ (m + 1 - j)) := by
          conv_lhs => rw [show m + 1 - j = (m - j) + 1 by omega, qPoch_succ]
          congr 2; rw [← pow_succ', show m - j + 1 = m + 1 - j by omega]
        have htri_mj : (m + 1 - j) * (m - j) / 2 = (m - j) * (m - j - 1) / 2 + (m - j) := by
          have hd1 : 2 ∣ (m + 1 - j) * (m - j) := by
            rw [show m + 1 - j = (m - j) + 1 by omega]
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m - j)).two_dvd
          have hd2 : 2 ∣ (m - j) * (m - j - 1) := by
            cases hmj : m - j with
            | zero => simp
            | succ r => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self r).two_dvd
          have hlin : (m + 1 - j) * (m - j) = (m - j) * (m - j - 1) + 2 * (m - j) := by
            cases hmj : m - j with
            | zero => simp
            | succ r =>
              rw [show m + 1 - j = r + 2 by omega]; simp; ring
          omega
        cases j with
        | zero =>
          simp only [↓reduceIte, sub_zero]
          dsimp only [V, U, W, c]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero, pow_zero, qPoch_zero, one_mul]
          simp only [Nat.sub_zero, Nat.add_zero] at htri_mj hqpoch_mj h1qmj hden_ab hq_mj
          rw [htri_mj, pow_add, hqpoch_mj]
          have h1qm1 : 1 - q ^ (m + 1) ≠ 0 := by simpa using h1qmj
          field_simp [hden_ab, hq_mj, h1qm1, h1q2m2]
          have hq2m2 : q ^ (2 * m + 2) = q ^ (m + 1) * q ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          have hq2m1 : q ^ (2 * m + 1) = q ^ m * q ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          have hqm1 : q ^ (m + 1) = q ^ m * q := pow_succ q m
          dsimp only [a, b]
          rw [hq2m2, hq2m1, hqm1]
          ring
        | succ j =>
          have hj_le : j ≤ m := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          dsimp only [V, U, W, c]
          simp only [hjm, hj_le, ↓reduceIte]
          have hden_ab_prev : qPoch (-(a * b)) q (m + j) ≠ 0 :=
            qPoch_ne_zero fun i hi => hden' i (by omega)
          have hqsq_prev : qPoch (q ^ 2) (q ^ 2) j ≠ 0 :=
            qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
          have hq_mj_prev : qPoch q q (m - j) ≠ 0 :=
            qPoch_q_ne_zero fun i hi => hqpow i (by omega)
          have hqpoch_a : qPoch a q (m + (j + 1)) = qPoch a q (m + j) * (1 - a * q ^ (m + j)) := by
            rw [show m + (j + 1) = (m + j) + 1 by omega, qPoch_succ]
          have hqpoch_b : qPoch b q (m + (j + 1)) = qPoch b q (m + j) * (1 - b * q ^ (m + j)) := by
            rw [show m + (j + 1) = (m + j) + 1 by omega, qPoch_succ]
          have hqpoch_ab : qPoch (-(a * b)) q (m + (j + 1)) =
              qPoch (-(a * b)) q (m + j) * (1 + a * b * q ^ (m + j)) := by
            rw [show m + (j + 1) = (m + j) + 1 by omega, qPoch_succ]
            congr 1; ring
          have hqpoch_sq : qPoch (q ^ 2) (q ^ 2) (j + 1) =
              qPoch (q ^ 2) (q ^ 2) j * (1 - q ^ (2 * j + 2)) := by
            rw [qPoch_succ]
            congr 2; rw [← pow_mul, ← pow_add]; congr 1; omega
          have hqpoch_mj_prev : qPoch q q (m - j) =
              qPoch q q (m - (j + 1)) * (1 - q ^ (m - j)) := by
            conv_lhs => rw [show m - j = (m - (j + 1)) + 1 by omega, qPoch_succ]
            congr 2; rw [← pow_succ', show m - (j + 1) + 1 = m - j by omega]
          have h1q2j2 : 1 - q ^ (2 * j + 2) ≠ 0 := sub_ne_zero.mpr (by
            have := hqpow (2 * j + 1) (by omega); exact this.symm)
          have h1qmj_prev : 1 - q ^ (m - j) ≠ 0 := sub_ne_zero.mpr (by
            have := hqpow (m - j - 1) (by omega)
            rw [show m - j - 1 + 1 = m - j by omega] at this; exact this.symm)
          have h1ab_mj : 1 + a * b * q ^ (m + j) ≠ 0 := by
            have := hden' (m + j) (by omega)
            intro h0
            have h1 : a * b * q ^ (m + j) = -1 := eq_neg_of_add_eq_zero_right h0
            have h2 : -(a * b) * q ^ (m + j) = -(a * b * q ^ (m + j)) := by ring
            rw [h2, h1, neg_neg] at this
            exact this rfl
          have htri_prev : (m - j) * (m - j - 1) / 2 =
              (m - (j + 1)) * (m - (j + 1) - 1) / 2 + (m - (j + 1)) := by
            have hmj' : m - j = (m - (j + 1)) + 1 := by omega
            have hd1 : 2 ∣ (m - j) * (m - j - 1) := by
              rw [hmj']; simp only [Nat.add_sub_cancel]
              simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m - (j + 1))).two_dvd
            have hd2 : 2 ∣ (m - (j + 1)) * (m - (j + 1) - 1) := by
              cases h : m - (j + 1) with
              | zero => simp
              | succ r => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self r).two_dvd
            have hlin : (m - j) * (m - j - 1) =
                (m - (j + 1)) * (m - (j + 1) - 1) + 2 * (m - (j + 1)) := by
              cases h : m - (j + 1) with
              | zero => simp [hmj', h]
              | succ r => rw [hmj', h]; simp; ring
            omega
          have hsub_eq2 : m + 1 - (j + 1) = m - j := by omega
          have hq_mj_split : q ^ (m - j) = q ^ (m - (j + 1)) * q := by
            rw [← pow_succ]; congr 1; omega
          have hq_m_split : q ^ (m + j) = q ^ (m - (j + 1)) * q ^ j * q ^ j * q := by
            rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
          have hq_m_split2 : q ^ (m + (j + 1)) = q ^ (m - (j + 1)) * q ^ j * q ^ j * q ^ 2 := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hq_m_split3 : q ^ (m + (j + 1) + 1) = q ^ (m - (j + 1)) * q ^ j * q ^ j * q ^ 3 := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hq_2j2 : q ^ (2 * j + 2) = q ^ j * q ^ j * q ^ 2 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hq_2m1 : q ^ (2 * m + 1) =
              q ^ (m - (j + 1)) * q ^ (m - (j + 1)) * q ^ j * q ^ j * q ^ 3 := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hq_2m2 : q ^ (2 * m + 2) =
              q ^ (m - (j + 1)) * q ^ (m - (j + 1)) * q ^ j * q ^ j * q ^ 4 := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          rw [htri_mj, htri_prev, hqpoch_mj, hqpoch_a, hqpoch_b, hqpoch_ab, hqpoch_sq,
            hqpoch_mj_prev, hsub_eq2, pow_add q ((m - (j + 1)) * (m - (j + 1) - 1) / 2),
            pow_succ (-1 : K) j]
          have h1ab_mj' : 1 + a * b * (q ^ (m - (j + 1)) * q ^ j * q ^ j * q) ≠ 0 := by
            rw [← hq_m_split]; exact h1ab_mj
          have h1q2j2' : 1 - q ^ j * q ^ j * q ^ 2 ≠ 0 := by
            rw [← hq_2j2]; exact h1q2j2
          have h1qmj_prev' : 1 - q ^ (m - (j + 1)) * q ≠ 0 := by
            rw [← hq_mj_split]; exact h1qmj_prev
          have h1q2m2' : 1 - q ^ (m - (j + 1)) * q ^ (m - (j + 1)) * q ^ j * q ^ j * q ^ 4 ≠ 0 := by
            rw [← hq_2m2]; exact h1q2m2
          rw [hq_mj_split, hq_m_split, hq_m_split2, hq_m_split3, hq_2j2, hq_2m1, hq_2m2]
          dsimp only [a, b] at h1ab_mj' hden_ab_prev ⊢
          exact inner_quad_step_alg A d q (q ^ (m - (j + 1))) (q ^ j)
            (q ^ ((m - (j + 1)) * (m - (j + 1) - 1) / 2))
            (qPoch (A * q) q (m + j)) (qPoch (d * q) q (m + j))
            (qPoch (-(A * q * (d * q))) q (m + j)) (qPoch (q ^ 2) (q ^ 2) j)
            (qPoch q q (m - (j + 1))) ((-1) ^ j)
            hden_ab_prev hqsq_prev hq_mj h1ab_mj' h1q2j2' h1qmj_prev' h1q2m2'
      · -- j = m + 1: V (m + 1) - 0 = 0 - W m
        have hjeq : j = m + 1 := by omega
        subst hjeq
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [V, U, W]
        simp only [hjm, le_refl, ↓reduceIte, mul_zero, sub_zero, zero_sub, Nat.sub_self, pow_zero,
          qPoch_zero, mul_one]
        have hden_ab : qPoch (-(a * b)) q (2 * m) ≠ 0 :=
          qPoch_ne_zero fun i hi => hden' i hi
        have hqsq_m : qPoch (q ^ 2) (q ^ 2) m ≠ 0 :=
          qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
        have hqpoch_a : qPoch a q (2 * m + 1) = qPoch a q (2 * m) * (1 - a * q ^ (2 * m)) :=
          qPoch_succ _ _ _
        have hqpoch_b : qPoch b q (2 * m + 1) = qPoch b q (2 * m) * (1 - b * q ^ (2 * m)) :=
          qPoch_succ _ _ _
        have hqpoch_sq : qPoch (q ^ 2) (q ^ 2) (m + 1) =
            qPoch (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * m + 2)) := by
          rw [qPoch_succ]; congr 2; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hm2 : m + m = 2 * m := by omega
        rw [hm2, hqpoch_a, hqpoch_b, hqpoch_sq, pow_succ (-1 : K) m]
        field_simp [hden_ab, hqsq_m, h1q2m2]
        ring
    -- Step 3: Sum telescoping identity over j = 0 .. m + 1
    have hsum_tele :
        (∑ j ∈ Finset.range (m + 1 + 1), (V j - c * U j)) = 0 := by
      rw [Finset.sum_congr rfl htele]
      have hsub_sum :
          ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), (W j - if j = 0 then 0 else W (j - 1))) = W N := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN]
          simp
      rw [hsub_sum (m + 1)]
      dsimp only [W]
      rw [if_neg (by omega)]
    have hV_eq : (∑ j ∈ Finset.range (m + 1 + 1), V j) =
        c * ∑ j ∈ Finset.range (m + 1), U j := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_tele
      have hU_pad : (∑ j ∈ Finset.range (m + 1 + 1), U j) = ∑ j ∈ Finset.range (m + 1), U j := by
        rw [Finset.sum_range_succ]
        have hUm1 : U (m + 1) = 0 := by dsimp only [U]; rw [if_neg (by omega)]
        rw [hUm1, add_zero]
      rw [hU_pad] at hsum_tele
      exact sub_eq_zero.mp hsum_tele
    have hU_ih :
        (∑ j ∈ Finset.range (m + 1), U j) =
        qPoch (a ^ 2) (q ^ 2) m * qPoch (b ^ 2) (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m * qPoch (-(a * b)) q (2 * m)) * q ^ (m * m) := by
      have hU_eq : (∑ j ∈ Finset.range (m + 1), U j) =
          ∑ j ∈ Finset.range (m + 1),
            qPoch a q (m + j) * qPoch b q (m + j) / qPoch (-(a * b)) q (m + j) *
              ((-1) ^ j * q ^ ((m - j) * (m - j - 1) / 2)) /
              (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m - j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        dsimp only [U]; rw [if_pos (by omega)]
      rw [hU_eq]
      exact ih a b hqpow' hden'
    -- Step 4: Combine everything and match RHS(m + 1)
    rw [hLHS_fac, hV_eq, hU_ih]
    have hA2 : qPoch (A ^ 2) (q ^ 2) (m + 1) = (1 - A ^ 2) * qPoch (a ^ 2) (q ^ 2) m := by
      rw [qPoch_succ_left, show A ^ 2 * q ^ 2 = a ^ 2 by dsimp [a]; ring]
    have hd2 : qPoch (d ^ 2) (q ^ 2) (m + 1) = (1 - d ^ 2) * qPoch (b ^ 2) (q ^ 2) m := by
      rw [qPoch_succ_left, show d ^ 2 * q ^ 2 = b ^ 2 by dsimp [b]; ring]
    have hqsq_m1 : qPoch (q ^ 2) (q ^ 2) (m + 1) =
        qPoch (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * m + 2)) := by
      rw [qPoch_succ]; congr 2; rw [← pow_mul, ← pow_add]; congr 1; omega
    have had_2m2 : qPoch (-(A * d)) q (2 * (m + 1)) =
        (1 + A * d) * (1 + A * d * q) * qPoch (-(a * b)) q (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, qPoch_add]
      have h2a : qPoch (-(A * d)) q 2 = (1 + A * d) * (1 + A * d * q) := by
        rw [qPoch_succ, qPoch_succ, qPoch_zero]; ring
      have h2b : -(A * d) * q ^ 2 = -(a * b) := by dsimp [a, b]; ring
      rw [h2a, h2b]
    have hqsq_m : qPoch (q ^ 2) (q ^ 2) m ≠ 0 :=
      qPoch_qsq_ne_zero fun i hi => hqpow i (by omega)
    have hden_ab : qPoch (-(a * b)) q (2 * m) ≠ 0 :=
      qPoch_ne_zero fun i hi => hden' i hi
    have hq_sq : q ^ ((m + 1) * (m + 1)) = q ^ (2 * m + 1) * q ^ (m * m) := by
      rw [← pow_add]; congr 1; ring
    rw [hA2, hd2, hqsq_m1, had_2m2, hq_sq]
    dsimp only [c]
    field_simp [h1ad0, h1ad1, h1q2m2, hqsq_m, hden_ab]
    ring

/-- Relating `(x; q)_k * (-1)^k * q^{-k(k-1)/2} * (-x⁻¹)^k` to `(-1)^k * (x⁻¹; q⁻¹)_k`. -/
private lemma qPoch_x_to_inv {K : Type} [Field K] (k : ℕ) (x q : K)
    (hx : x ≠ 0) (hq : q ≠ 0) :
    qPoch x q k * ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (-x⁻¹) ^ k =
      (-1) ^ k * qPoch x⁻¹ q⁻¹ k := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      simp only [Nat.add_sub_cancel]
      have hd1 : 2 ∣ k * (k - 1) := by
        cases k with
        | zero => simp
        | succ k' => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k').two_dvd
      have hd2 : 2 ∣ (k + 1) * k := by
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have hlin : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ k' => simp; ring
      omega
    rw [qPoch_succ x q k, qPoch_succ x⁻¹ q⁻¹ k, htri, pow_add q, mul_inv,
      pow_succ (-1 : K) k, pow_succ (-x⁻¹) k]
    calc qPoch x q k * (1 - x * q ^ k) *
          ((-1) ^ k * (-1) * ((q ^ (k * (k - 1) / 2))⁻¹ * (q ^ k)⁻¹)) *
          ((-x⁻¹) ^ k * (-x⁻¹))
        = (qPoch x q k * ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (-x⁻¹) ^ k) *
          ((1 - x * q ^ k) * (-1) * (q ^ k)⁻¹ * (-x⁻¹)) := by ring
      _ = ((-1) ^ k * qPoch x⁻¹ q⁻¹ k) *
          ((1 - x * q ^ k) * (-1) * (q ^ k)⁻¹ * (-x⁻¹)) := by rw [ih]
      _ = (-1) ^ k * (-1) * (qPoch x⁻¹ q⁻¹ k * (1 - x⁻¹ * q⁻¹ ^ k)) := by
          rw [inv_pow]
          field_simp [hx, pow_ne_zero k hq]
          ring

/-- Relating `(x; q²)_m * (q / x)^m` to `(-1)^m * q^{m^2} * (x⁻¹; q⁻²)_m`. -/
private lemma qPoch_x_to_inv_sq {K : Type} [Field K] (m : ℕ) (x q : K)
    (hx : x ≠ 0) (hq : q ≠ 0) :
    qPoch x (q ^ 2) m * (q / x) ^ m = (-1) ^ m * q ^ (m * m) * qPoch x⁻¹ (q ^ 2)⁻¹ m := by
  induction m with
  | zero => simp [qPoch_zero]
  | succ m ih =>
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    rw [qPoch_succ x (q ^ 2) m, qPoch_succ x⁻¹ (q ^ 2)⁻¹ m, pow_succ (q / x) m,
      pow_succ (-1 : K) m, hsq, pow_add, pow_add, pow_one]
    calc qPoch x (q ^ 2) m * (1 - x * (q ^ 2) ^ m) * ((q / x) ^ m * (q / x))
        = (qPoch x (q ^ 2) m * (q / x) ^ m) * ((1 - x * (q ^ 2) ^ m) * (q / x)) := by ring
      _ = ((-1) ^ m * q ^ (m * m) * qPoch x⁻¹ (q ^ 2)⁻¹ m) *
          ((1 - x * (q ^ 2) ^ m) * (q / x)) := by rw [ih]
      _ = (-1) ^ m * (-1) * (q ^ (m * m) * q ^ (2 * m) * q) *
          (qPoch x⁻¹ (q ^ 2)⁻¹ m * (1 - x⁻¹ * (q ^ 2)⁻¹ ^ m)) := by
          rw [inv_pow, ← pow_mul]
          field_simp [hx, pow_ne_zero (2 * m) hq]
          ring

/-- Part 3: Quadratic transformation `₃φ₁(base q) = ₃φ₂(base q²)` (limiting Singh III.21). -/
private theorem phi31_eq_phi32_qsq {K : Type} [Field K] (n : ℕ) (d x q : K)
    (hq : q ≠ 0) (hx : x ≠ 0)
    (hqpow : ∀ j < 2 * n, q ^ (j + 1) ≠ 1)
    (hden : ∀ j < 2 * n, -(d * q ^ j) ≠ q ^ n) :
    phi31 n (q ^ n)⁻¹ d x (-(d * (q ^ n)⁻¹)) q (-x⁻¹) =
      phi32 n ((q ^ 2) ^ n)⁻¹ (d ^ 2) x (-(d * (q ^ n)⁻¹)) (-(d * q * (q ^ n)⁻¹)) (q ^ 2)
        (q / x) := by
  have hden' : ∀ j < 2 * n, -((q ^ n)⁻¹ * d) * q ^ j ≠ 1 := by
    intro j hj heq
    have h1 : -(d * q ^ j) = q ^ n := by
      have := congrArg (· * q ^ n) heq
      rw [one_mul] at this
      have hne : q ^ n ≠ 0 := pow_ne_zero n hq
      have hlhs : -((q ^ n)⁻¹ * d) * q ^ j * q ^ n = -(d * q ^ j) := by
        field_simp [hne]
      rw [hlhs] at this
      exact this
    exact hden j hj h1
  -- Rewrite LHS using qPoch_x_to_inv and qPoch_inv_expand
  have hLHS :
      phi31 n (q ^ n)⁻¹ d x (-(d * (q ^ n)⁻¹)) q (-x⁻¹) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        if m ≤ k ∧ k ≤ 2 * m then
          qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
            (-1) ^ k *
            (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
              (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
              qPoch x⁻¹ (q ^ 2)⁻¹ m)
        else 0 := by
    rw [phi31]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hrearr :
        qPoch (q ^ n)⁻¹ q k * qPoch d q k * qPoch x q k /
          (qPoch q q k * qPoch (-(d * (q ^ n)⁻¹)) q k) *
          ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (-x⁻¹) ^ k =
        qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
          (-1) ^ k * (qPoch x⁻¹ q⁻¹ k / qPoch q q k) := by
      have hxi := qPoch_x_to_inv k x q hx hq
      calc qPoch (q ^ n)⁻¹ q k * qPoch d q k * qPoch x q k /
            (qPoch q q k * qPoch (-(d * (q ^ n)⁻¹)) q k) *
            ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (-x⁻¹) ^ k
          = qPoch (q ^ n)⁻¹ q k * qPoch d q k /
            (qPoch q q k * qPoch (-(d * (q ^ n)⁻¹)) q k) *
            (qPoch x q k * ((-1) ^ k * (q ^ (k * (k - 1) / 2))⁻¹) * (-x⁻¹) ^ k) := by ring
        _ = qPoch (q ^ n)⁻¹ q k * qPoch d q k /
            (qPoch q q k * qPoch (-(d * (q ^ n)⁻¹)) q k) *
            ((-1) ^ k * qPoch x⁻¹ q⁻¹ k) := by rw [hxi]
        _ = _ := by ring
    rw [hrearr, qPoch_inv_expand k x⁻¹ q hq (fun j hj => hqpow j (by omega)), Finset.mul_sum]
    -- Extend inner sum from range (k + 1) to range (n + 1)
    symm
    calc (∑ m ∈ Finset.range (n + 1),
            if m ≤ k ∧ k ≤ 2 * m then
              qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
                (-1) ^ k *
                (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                  (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                  qPoch x⁻¹ (q ^ 2)⁻¹ m)
            else 0)
        = ∑ m ∈ Finset.range (k + 1),
            if m ≤ k ∧ k ≤ 2 * m then
              qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
                (-1) ^ k *
                (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                  (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                  qPoch x⁻¹ (q ^ 2)⁻¹ m)
            else 0 := by
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun m _ hm => ?_
          rw [Finset.mem_range] at hm
          rw [if_neg (by omega)]
      _ = _ := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          have hmk : m ≤ k := by omega
          by_cases h2 : k ≤ 2 * m
          · rw [if_pos ⟨hmk, h2⟩, if_pos h2]
          · rw [if_neg (by omega), if_neg h2, mul_zero]
  have hsum_comm : ∀ (N : ℕ) (f : ℕ → ℕ → K),
      (∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), f k m) =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range N, f k m := by
    intro N f
    induction N with
    | zero => simp
    | succ N ihN =>
      rw [Finset.sum_range_succ, ihN, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => (Finset.sum_range_succ _ N).symm
  rw [hLHS, hsum_comm, phi32]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
  -- Reindex k = m + j for j ∈ range (m + 1), noting qPoch (q ^ n)⁻¹ q (m + j) = 0 when m + j > n!
  have hreindex :
      (∑ k ∈ Finset.range (n + 1),
        if m ≤ k ∧ k ≤ 2 * m then
          qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
            (-1) ^ k *
            (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
              (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
              qPoch x⁻¹ (q ^ 2)⁻¹ m)
        else 0) =
      ((-1) ^ m * qPoch x⁻¹ (q ^ 2)⁻¹ m) *
        ∑ j ∈ Finset.range (m + 1),
          qPoch (q ^ n)⁻¹ q (m + j) * qPoch d q (m + j) / qPoch (-((q ^ n)⁻¹ * d)) q (m + j) *
            ((-1) ^ j * q ^ ((m - j) * (m - j - 1) / 2)) /
            (qPoch (q ^ 2) (q ^ 2) j * qPoch q q (m - j)) := by
    -- Extend k-sum to range (2 * m + 1) using qPoch_q_inv_exceed for k > n
    have hext :
        (∑ k ∈ Finset.range (n + 1),
          if m ≤ k ∧ k ≤ 2 * m then
            qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
              (-1) ^ k *
              (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                qPoch x⁻¹ (q ^ 2)⁻¹ m)
          else 0) =
        ∑ k ∈ Finset.range (max n (2 * m) + 1),
          if m ≤ k ∧ k ≤ 2 * m then
            qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
              (-1) ^ k *
              (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                qPoch x⁻¹ (q ^ 2)⁻¹ m)
          else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hc : m ≤ k ∧ k ≤ 2 * m
      · rw [if_pos hc, qPoch_q_inv_exceed hq (by omega)]
        simp
      · rw [if_neg hc]
    have hrestrict :
        (∑ k ∈ Finset.range (max n (2 * m) + 1),
          if m ≤ k ∧ k ≤ 2 * m then
            qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
              (-1) ^ k *
              (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                qPoch x⁻¹ (q ^ 2)⁻¹ m)
          else 0) =
        ∑ k ∈ Finset.range (2 * m + 1),
          if m ≤ k ∧ k ≤ 2 * m then
            qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
              (-1) ^ k *
              (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                qPoch x⁻¹ (q ^ 2)⁻¹ m)
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [hext, hrestrict, Finset.mul_sum]
    have hsplit : 2 * m + 1 = m + (m + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hlow :
        (∑ k ∈ Finset.range m,
          if m ≤ k ∧ k ≤ 2 * m then
            qPoch (q ^ n)⁻¹ q k * qPoch d q k / qPoch (-(d * (q ^ n)⁻¹)) q k *
              (-1) ^ k *
              (q ^ ((2 * m - k) * (2 * m - k - 1) / 2) /
                (qPoch (q ^ 2) (q ^ 2) (k - m) * qPoch q q (2 * m - k)) *
                qPoch x⁻¹ (q ^ 2)⁻¹ m)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
    have h1 : m + j - m = j := by omega
    have h2 : 2 * m - (m + j) = m - j := by omega
    have hcomm : -(d * (q ^ n)⁻¹) = -((q ^ n)⁻¹ * d) := by ring
    rw [h1, h2, hcomm, pow_add (-1 : K) m j]
    ring
  rw [hreindex, inner_quad_sum m (q ^ n)⁻¹ d q (fun j hj => hqpow j (by omega))
    (fun j hj => hden' j (by omega))]
  -- Match the RHS term using qPoch_two_mul and qPoch_x_to_inv_sq!
  have hcomm : -((q ^ n)⁻¹ * d) = -(d * (q ^ n)⁻¹) := by ring
  have hq2n : ((q ^ n)⁻¹) ^ 2 = ((q ^ 2) ^ n)⁻¹ := by
    rw [inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  have htwo := qPoch_two_mul (-(d * (q ^ n)⁻¹)) q m
  have hmulq : -(d * (q ^ n)⁻¹) * q = -(d * q * (q ^ n)⁻¹) := by ring
  rw [hmulq] at htwo
  rw [hcomm, hq2n, htwo]
  have hxsq := qPoch_x_to_inv_sq m x q hx hq
  calc (-1) ^ m * qPoch x⁻¹ (q ^ 2)⁻¹ m *
        (qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m *
            (qPoch (-(d * (q ^ n)⁻¹)) (q ^ 2) m * qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m)) *
          q ^ (m * m))
      = qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m *
            qPoch (-(d * (q ^ n)⁻¹)) (q ^ 2) m * qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m) *
          ((-1) ^ m * q ^ (m * m) * qPoch x⁻¹ (q ^ 2)⁻¹ m) := by ring
    _ = qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m *
            qPoch (-(d * (q ^ n)⁻¹)) (q ^ 2) m * qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m) *
          (qPoch x (q ^ 2) m * (q / x) ^ m) := by rw [← hxsq]
    _ = _ := by ring

/-- Part 4: Direct two-parameter quadratic transformation `₃φ₁(base q) = ₂φ₁(base q²)`. -/
private theorem phi31_eq_phi21_qsq {K : Type} [Field K] (n : ℕ) (d q : K)
    (hq : q ≠ 0) (hd : d ≠ 0)
    (hqpow : ∀ j < 2 * n, q ^ (j + 1) ≠ 1)
    (hden : ∀ j < 2 * n, -(d * q ^ j) ≠ q ^ n) :
    phi31 n (q ^ n)⁻¹ d (-(d * q * (q ^ n)⁻¹)) (-(d * (q ^ n)⁻¹)) q (q ^ n / (d * q)) =
      phi21 n ((q ^ 2) ^ n)⁻¹ (d ^ 2) (-(d * (q ^ n)⁻¹)) (q ^ 2) (-(q ^ n / d)) := by
  have hx : -(d * q * (q ^ n)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd hq) (inv_ne_zero (pow_ne_zero n hq)))
  have h := phi31_eq_phi32_qsq n d (-(d * q * (q ^ n)⁻¹)) q hq hx hqpow hden
  have harg1 : -(-(d * q * (q ^ n)⁻¹))⁻¹ = q ^ n / (d * q) := by
    field_simp [hd, hq, pow_ne_zero n hq]
  have harg2 : q / (-(d * q * (q ^ n)⁻¹)) = -(q ^ n / d) := by
    field_simp [hd, hq, pow_ne_zero n hq]
  rw [harg1, harg2] at h
  rw [h, phi32, phi21]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hcancel : qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m ≠ 0 := by
    refine qPoch_ne_zero fun j hj => ?_
    intro heq
    have h1 : -(d * q ^ (2 * j + 1)) = q ^ n := by
      have := congrArg (· * q ^ n) heq
      rw [one_mul] at this
      have hne : q ^ n ≠ 0 := pow_ne_zero n hq
      have hlhs : -(d * q * (q ^ n)⁻¹) * (q ^ 2) ^ j * q ^ n = -(d * q ^ (2 * j + 1)) := by
        rw [← pow_mul, pow_succ]
        field_simp [hne]
      rw [hlhs] at this
      exact this
    exact hden (2 * j + 1) (by omega) h1
  have hstep :
      qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m *
        qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m /
        (qPoch (q ^ 2) (q ^ 2) m * qPoch (-(d * (q ^ n)⁻¹)) (q ^ 2) m *
          qPoch (-(d * q * (q ^ n)⁻¹)) (q ^ 2) m) =
      qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch (d ^ 2) (q ^ 2) m /
        (qPoch (q ^ 2) (q ^ 2) m * qPoch (-(d * (q ^ n)⁻¹)) (q ^ 2) m) :=
    mul_div_mul_right _ _ hcancel
  rw [hstep]

/-- Part 5: Closed-form terminating `₃φ₁` summation formula as a `q²`-Pochhammer quotient. -/
private theorem phi31_closed_sum {K : Type} [Field K] (n : ℕ) (x q : K)
    (hq : q ≠ 0) (hx : x ≠ 0)
    (hqpow : ∀ j < 2 * n, q ^ (j + 1) ≠ 1) :
    phi31 n (q ^ n)⁻¹ (-(q ^ n)⁻¹) x ((q ^ (2 * n))⁻¹) q (-x⁻¹) =
      qPoch (q / (x * (q ^ 2) ^ n)) (q ^ 2) n / qPoch (q / (q ^ 2) ^ n) (q ^ 2) n := by
  have hden : ∀ j < 2 * n, -(-(q ^ n)⁻¹ * q ^ j) ≠ q ^ n := by
    intro j hj heq
    rw [neg_mul, neg_neg] at heq
    have h1 : q ^ j = q ^ (2 * n) := by
      have := congrArg (· * q ^ n) heq
      have hne : q ^ n ≠ 0 := pow_ne_zero n hq
      have hlhs : (q ^ n)⁻¹ * q ^ j * q ^ n = q ^ j := by field_simp [hne]
      have hrhs : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add]; congr 1; omega
      rw [hlhs, hrhs] at this
      exact this
    have h2 : q ^ (2 * n - j) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero j hq)
      rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, h1]
    have h3 := hqpow (2 * n - j - 1) (by omega)
    rw [show 2 * n - j - 1 + 1 = 2 * n - j by omega] at h3
    exact h3 h2
  have h := phi31_eq_phi32_qsq n (-(q ^ n)⁻¹) x q hq hx hqpow hden
  have hpar1 : -(-(q ^ n)⁻¹ * (q ^ n)⁻¹) = (q ^ (2 * n))⁻¹ := by
    rw [neg_mul, neg_neg, ← mul_inv, ← pow_add, show n + n = 2 * n by omega]
  have hpar2 : (-(q ^ n)⁻¹) ^ 2 = ((q ^ 2) ^ n)⁻¹ := by
    rw [neg_sq, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  have hpar3 : -(-(q ^ n)⁻¹ * q * (q ^ n)⁻¹) = q / (q ^ 2) ^ n := by
    rw [neg_mul, neg_mul, neg_neg, ← pow_mul, show 2 * n = n + n by omega, pow_add]
    field_simp [pow_ne_zero n hq]
  have hpar4 : (q ^ (2 * n))⁻¹ = ((q ^ 2) ^ n)⁻¹ := by rw [pow_mul]
  rw [hpar1] at h
  rw [h, hpar2, hpar3, hpar4]
  -- Cancel the matching qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m factor in phi32 to get phi21!
  have hphi21 :
      phi32 n ((q ^ 2) ^ n)⁻¹ ((q ^ 2) ^ n)⁻¹ x ((q ^ 2) ^ n)⁻¹ (q / (q ^ 2) ^ n) (q ^ 2) (q / x) =
      phi21 n ((q ^ 2) ^ n)⁻¹ x (q / (q ^ 2) ^ n) (q ^ 2) (q / (q ^ 2) ^ n * (q ^ 2) ^ n / x) := by
    rw [phi32, phi21]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have harg : q / (q ^ 2) ^ n * (q ^ 2) ^ n / x = q / x := by
      field_simp [pow_ne_zero _ hq, hx]
    rw [harg]
    have hne : qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m ≠ 0 := by
      refine qPoch_ne_zero fun j hj => ?_
      intro heq
      have h1 : (q ^ 2) ^ j = (q ^ 2) ^ n := by
        have := congrArg (· * (q ^ 2) ^ n) heq
        rw [one_mul] at this
        have hqn : (q ^ 2) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 2 hq)
        have hlhs : ((q ^ 2) ^ n)⁻¹ * (q ^ 2) ^ j * (q ^ 2) ^ n = (q ^ 2) ^ j := by
          field_simp [hqn]
        rw [hlhs] at this
        exact this
      rw [← pow_mul, ← pow_mul] at h1
      have h2 : q ^ (2 * n - 2 * j) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * j) hq)
        rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, h1]
      have h3 := hqpow (2 * n - 2 * j - 1) (by omega)
      rw [show 2 * n - 2 * j - 1 + 1 = 2 * n - 2 * j by omega] at h3
      exact h3 h2
    have hstep :
        qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch x (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m * qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m *
            qPoch (q / (q ^ 2) ^ n) (q ^ 2) m) =
        qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch x (q ^ 2) m /
          (qPoch (q ^ 2) (q ^ 2) m * qPoch (q / (q ^ 2) ^ n) (q ^ 2) m) := by
      have hnum :
          qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch x (q ^ 2) m =
          (qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m * qPoch x (q ^ 2) m) *
            qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m := by ring
      have hden' :
          qPoch (q ^ 2) (q ^ 2) m * qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m *
            qPoch (q / (q ^ 2) ^ n) (q ^ 2) m =
          (qPoch (q ^ 2) (q ^ 2) m * qPoch (q / (q ^ 2) ^ n) (q ^ 2) m) *
            qPoch ((q ^ 2) ^ n)⁻¹ (q ^ 2) m := by ring
      rw [hnum, hden', mul_div_mul_right _ _ hne]
    rw [hstep]
  rw [hphi21]
  have hcv := phi21_qChuVandermonde_alt n x (q / (q ^ 2) ^ n) (q ^ 2) (pow_ne_zero 2 hq) hx
    (fun j hj => by
      have h1 := hqpow (2 * j + 1) (by omega)
      have hpow : (q ^ 2) ^ (j + 1) = q ^ (2 * j + 1 + 1) := by
        rw [← pow_mul, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      rw [hpow]; exact h1)
    (fun j hj => by
      intro heq
      have h1 : q * (q ^ 2) ^ j = (q ^ 2) ^ n := by
        have := congrArg (· * (q ^ 2) ^ n) heq
        rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero n (pow_ne_zero 2 hq))] at this
        exact this
      have h2 : q ^ (2 * j + 1) = q ^ (2 * n) := by
        rw [← pow_mul, ← pow_mul] at h1
        rw [pow_succ', h1]
      have h3 : q ^ (2 * n - (2 * j + 1)) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * j + 1) hq)
        rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, h2]
      have h4 := hqpow (2 * n - (2 * j + 1) - 1) (by omega)
      rw [show 2 * n - (2 * j + 1) - 1 + 1 = 2 * n - (2 * j + 1) by omega] at h4
      exact h4 h3)
  rw [hcv]
  congr 1
  rw [div_div, mul_comm ((q ^ 2) ^ n) x]

end OMA.P_mo_194927

theorem OMA.solution : type_of% @OMA.S_mo_194927.main := by
  intro K _
  exact ⟨OMA.P_mo_194927.phi31_reversal, OMA.P_mo_194927.phi21_eq_phi31,
    OMA.P_mo_194927.phi31_eq_phi32_qsq, OMA.P_mo_194927.phi31_eq_phi21_qsq,
    OMA.P_mo_194927.phi31_closed_sum⟩
