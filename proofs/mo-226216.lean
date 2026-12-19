import OMAStatements.S_mo_226216

/-!
# Proof of the Conjugate Bailey Lemma (MO 226216)

Proves `OMA.S_mo_226216.main`:
1. Elementary `q`-Pochhammer identities, terminating `q`-Chu-Vandermonde (direct and reversed),
   and terminating `q`-Pfaff-Saalschütz over arbitrary fields.
2. Unconditional polynomial / fraction-field transfer for the Bailey matrix identity
   `(M B)_{n, k} = (B D)_{n, k}`.
3. Bounded algebraic conjugate Bailey lemma, ordinary Bailey lemma, and Bailey-transform
   duality over any field `K`.
4. Uniform `q`-Pochhammer norm bounds for `‖q‖ < 1` and Fubini interchange for the analytic
   conjugate Bailey lemma over `ℂ` when `‖a * q / (ρ₁ * ρ₂)‖ < 1`.
-/

namespace OMA.S_mo_226216

open Finset

section Algebraic

private theorem qPoch_zero {R : Type*} [CommRing R] (q a : R) : qPoch q a 0 = 1 :=
  Finset.prod_range_zero _

private theorem qPoch_succ {R : Type*} [CommRing R] (q a : R) (n : ℕ) :
    qPoch q a (n + 1) = qPoch q a n * (1 - a * q ^ n) :=
  Finset.prod_range_succ _ _

private theorem qPoch_succ_shift {R : Type*} [CommRing R] (q a : R) (n : ℕ) :
    qPoch q a (n + 1) = (1 - a) * qPoch q (a * q) n := by
  rw [qPoch, Finset.prod_range_succ']
  simp only [pow_zero, mul_one, mul_comm (1 - a)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ', mul_assoc]

private theorem qPoch_add {R : Type*} [CommRing R] (q a : R) (m n : ℕ) :
    qPoch q a (m + n) = qPoch q a m * qPoch q (a * q ^ m) n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 2
    rw [pow_add, mul_assoc]

private theorem qPoch_ne_zero_of_add {R : Type*} [CommRing R] [IsDomain R]
    (q a : R) (m n : ℕ) (h : qPoch q a (m + n) ≠ 0) :
    qPoch q a m ≠ 0 ∧ qPoch q (a * q ^ m) n ≠ 0 := by
  rw [qPoch_add] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

private theorem inv_pow_eq_zpow {K : Type*} [Field K] (q : K) (n : ℕ) :
    (q⁻¹) ^ n = q ^ (-(n : ℤ)) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]

private theorem qPoch_inv {K : Type*} [Field K] (q u : K) (hq : q ≠ 0) (hu : u ≠ 0) (n : ℕ) :
    qPoch q⁻¹ u⁻¹ n =
      (-u⁻¹) ^ n * q ^ (-(((∑ i ∈ Finset.range n, i : ℕ) : ℤ))) * qPoch q u n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ, ih, qPoch_succ, Finset.sum_range_succ, Nat.cast_add, neg_add,
      zpow_add₀ hq, pow_succ]
    have hfac : 1 - u⁻¹ * (q⁻¹) ^ n = (-u⁻¹ * q ^ (-(n : ℤ))) * (1 - u * q ^ n) := by
      rw [inv_pow_eq_zpow]
      have hz : q ^ (-(n : ℤ)) * q ^ n = 1 := by
        rw [← zpow_natCast q n, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
      calc 1 - u⁻¹ * q ^ (-(n : ℤ))
          = (u * u⁻¹) * (q ^ (-(n : ℤ)) * q ^ n) - u⁻¹ * q ^ (-(n : ℤ)) := by
              rw [mul_inv_cancel₀ hu, hz, mul_one]
        _ = (-u⁻¹ * q ^ (-(n : ℤ))) * (1 - u * q ^ n) := by ring
    rw [hfac]
    ring

private theorem qPoch_rev {K : Type*} [Field K] (q x : K) (hq : q ≠ 0) (hx : x ≠ 0)
    {m k : ℕ} (hk : k ≤ m) :
    qPoch q (x * q ^ ((1 : ℤ) - m)) k * qPoch q x⁻¹ (m - k) =
      (-x) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - m + i)) * qPoch q x⁻¹ m := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hmk : m - k = (m - (k + 1)) + 1 := by omega
    rw [qPoch_succ, pow_succ, Finset.sum_range_succ, zpow_add₀ hq]
    have ih' := ih hk'
    rw [hmk, qPoch_succ] at ih'
    have hstep : 1 - x * q ^ ((1 : ℤ) - m) * q ^ k =
        (-x * q ^ ((1 : ℤ) - m + k)) * (1 - x⁻¹ * q ^ (m - (k + 1))) := by
      have hexp : ((1 : ℤ) - m + k) + ((m - (k + 1) : ℕ) : ℤ) = 0 := by omega
      have hz : q ^ ((1 : ℤ) - m + k) * q ^ (m - (k + 1)) = 1 := by
        rw [← zpow_natCast q (m - (k + 1)), ← zpow_add₀ hq, hexp, zpow_zero]
      have hz2 : x * q ^ ((1 : ℤ) - m) * q ^ k = x * q ^ ((1 : ℤ) - m + k) := by
        rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq]
      rw [hz2]
      calc 1 - x * q ^ ((1 : ℤ) - m + k)
          = (q ^ ((1 : ℤ) - m + k) * q ^ (m - (k + 1))) - x * q ^ ((1 : ℤ) - m + k) := by rw [hz]
        _ = (-x * q ^ ((1 : ℤ) - m + k)) * (1 - x⁻¹ * q ^ (m - (k + 1))) := by
              field_simp [hx]
              ring
    calc qPoch q (x * q ^ ((1 : ℤ) - m)) k * (1 - x * q ^ ((1 : ℤ) - m) * q ^ k) *
          qPoch q x⁻¹ (m - (k + 1))
        = (1 - x * q ^ ((1 : ℤ) - m) * q ^ k) *
            (qPoch q (x * q ^ ((1 : ℤ) - m)) k * qPoch q x⁻¹ (m - (k + 1))) := by ring
      _ = (-x * q ^ ((1 : ℤ) - m + k)) *
            (qPoch q (x * q ^ ((1 : ℤ) - m)) k *
              (qPoch q x⁻¹ (m - (k + 1)) * (1 - x⁻¹ * q ^ (m - (k + 1))))) := by
            rw [hstep]; ring
      _ = (-x * q ^ ((1 : ℤ) - m + k)) *
            ((-x) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - m + i)) * qPoch q x⁻¹ m) := by
            rw [ih']
      _ = (-x) ^ k * (-x) *
            (q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - m + i)) * q ^ ((1 : ℤ) - m + k)) *
            qPoch q x⁻¹ m := by ring

private theorem qPoch_ne_zero_of_succ {K : Type*} [Field K] (q c : K) {m : ℕ}
    (hc : ∀ j ≤ m + 1, qPoch q c j ≠ 0) :
    (1 - c ≠ 0) ∧ (∀ j ≤ m, qPoch q (c * q) j ≠ 0) := by
  have h1 : 1 - c ≠ 0 := by
    have h := hc 1 (by omega)
    simpa [qPoch_succ, qPoch_zero] using h
  refine ⟨h1, fun j hj => ?_⟩
  have h := hc (j + 1) (by omega)
  rw [qPoch_succ_shift] at h
  exact right_ne_zero_of_mul h

private theorem qPoch_neg_q_succ_eq_zero {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    qPoch q (q ^ (-(m : ℤ))) (m + 1) = 0 := by
  rw [qPoch_succ]
  have hz : 1 - q ^ (-(m : ℤ)) * q ^ m = 0 := by
    rw [← zpow_natCast q m, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, sub_self]
  rw [hz, mul_zero]

private theorem qChuVandermonde_mul {K : Type*} [Field K] (q : K) (hq : q ≠ 0) :
    ∀ (m : ℕ) (a c : K),
      (∀ j ≤ m, qPoch q q j ≠ 0) →
      (∀ j ≤ m, qPoch q c j ≠ 0) →
      ∑ j ∈ Finset.range (m + 1),
          qPoch q (q ^ (-(m : ℤ))) j * qPoch q a j * q ^ j / (qPoch q q j * qPoch q c j) =
        (∏ i ∈ Finset.range m, (a - c * q ^ i)) / qPoch q c m := by
  intro m
  induction m with
  | zero =>
    intro a c _ _
    simp [qPoch_zero]
  | succ m ih =>
    intro a c hqq hc
    obtain ⟨hc1, hcq⟩ := qPoch_ne_zero_of_succ q c hc
    have hcm : qPoch q c m ≠ 0 := hc m (Nat.le_succ m)
    have hcm1 : qPoch q c (m + 1) ≠ 0 := hc (m + 1) le_rfl
    have hqq' : ∀ j ≤ m, qPoch q q j ≠ 0 := fun j hj => hqq j (Nat.le_trans hj (Nat.le_succ m))
    have hc' : ∀ j ≤ m, qPoch q c j ≠ 0 := fun j hj => hc j (Nat.le_trans hj (Nat.le_succ m))
    have ih1 := ih a c hqq' hc'
    have ih2 := ih (a * q) (c * q) hqq' hcq
    let g : ℕ → K := fun j =>
      qPoch q (q ^ (-(m : ℤ))) j * qPoch q a j * q ^ j / (qPoch q q j * qPoch q c j)
    let h : ℕ → K := fun j =>
      qPoch q (q ^ (-(m : ℤ))) j * qPoch q (a * q) j * q ^ j /
        (qPoch q q j * qPoch q (c * q) j)
    have hdiff : ∀ j ∈ Finset.range (m + 1),
        qPoch q (q ^ (-((m + 1 : ℕ) : ℤ))) (j + 1) * qPoch q a (j + 1) * q ^ (j + 1) /
            (qPoch q q (j + 1) * qPoch q c (j + 1)) - g (j + 1) =
          -(q ^ (-(m : ℤ)) * ((1 - a) / (1 - c))) * h j := by
      intro j hj
      have hjle : j + 1 ≤ m + 1 := Finset.mem_range.mp hj
      have hqj : qPoch q q (j + 1) ≠ 0 := hqq (j + 1) hjle
      have hcj : qPoch q c (j + 1) ≠ 0 := hc (j + 1) hjle
      have hqj0 : qPoch q q j ≠ 0 := hqq j (Nat.le_trans (Nat.le_succ j) hjle)
      have hcj0 : qPoch q c j ≠ 0 := hc j (Nat.le_trans (Nat.le_succ j) hjle)
      have hcqj : qPoch q (c * q) j ≠ 0 := hcq j (Nat.lt_succ_iff.mp hjle)
      have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
        rw [qPoch_succ] at hqj
        have hqmul : 1 - q * q ^ j ≠ 0 := right_ne_zero_of_mul hqj
        rwa [← pow_succ'] at hqmul
      have hqm : q ^ (-((m + 1 : ℕ) : ℤ)) * q = q ^ (-(m : ℤ)) := by
        calc q ^ (-((m + 1 : ℕ) : ℤ)) * q
            = q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (1 : ℤ) := by rw [zpow_one]
          _ = q ^ (-(m : ℤ)) := by rw [← zpow_add₀ hq]; congr 1; omega
      have hp1 : qPoch q (q ^ (-((m + 1 : ℕ) : ℤ))) (j + 1) =
          (1 - q ^ (-((m + 1 : ℕ) : ℤ))) * qPoch q (q ^ (-(m : ℤ))) j := by
        rw [qPoch_succ_shift, hqm]
      have hp2 : qPoch q (q ^ (-(m : ℤ))) (j + 1) =
          qPoch q (q ^ (-(m : ℤ))) j * (1 - q ^ (-(m : ℤ)) * q ^ j) := qPoch_succ _ _ _
      have hsub : (1 - q ^ (-((m + 1 : ℕ) : ℤ))) - (1 - q ^ (-(m : ℤ)) * q ^ j) =
          -(q ^ (-((m + 1 : ℕ) : ℤ))) * (1 - q ^ (j + 1)) := by
        have hz1 : q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (j + 1) = q ^ (-(m : ℤ)) * q ^ j := by
          rw [← zpow_natCast q (j + 1), ← zpow_natCast q j, ← zpow_add₀ hq, ← zpow_add₀ hq]
          congr 1
          omega
        rw [← hz1]
        ring
      have hqp : qPoch q q (j + 1) = qPoch q q j * (1 - q ^ (j + 1)) := by
        rw [qPoch_succ, ← pow_succ']
      have ha_s : qPoch q a (j + 1) = (1 - a) * qPoch q (a * q) j := qPoch_succ_shift _ _ _
      have hc_s : qPoch q c (j + 1) = (1 - c) * qPoch q (c * q) j := qPoch_succ_shift _ _ _
      simp only [g, h]
      rw [hp1, hp2]
      calc (1 - q ^ (-((m + 1 : ℕ) : ℤ))) * qPoch q (q ^ (-(m : ℤ))) j * qPoch q a (j + 1) *
              q ^ (j + 1) / (qPoch q q (j + 1) * qPoch q c (j + 1)) -
            qPoch q (q ^ (-(m : ℤ))) j * (1 - q ^ (-(m : ℤ)) * q ^ j) * qPoch q a (j + 1) *
              q ^ (j + 1) / (qPoch q q (j + 1) * qPoch q c (j + 1))
          = ((1 - q ^ (-((m + 1 : ℕ) : ℤ))) - (1 - q ^ (-(m : ℤ)) * q ^ j)) *
              qPoch q (q ^ (-(m : ℤ))) j * qPoch q a (j + 1) * q ^ (j + 1) /
              (qPoch q q (j + 1) * qPoch q c (j + 1)) := by ring
        _ = (-(q ^ (-((m + 1 : ℕ) : ℤ))) * q) * (1 - q ^ (j + 1)) *
              qPoch q (q ^ (-(m : ℤ))) j * ((1 - a) * qPoch q (a * q) j) * q ^ j /
              ((qPoch q q j * (1 - q ^ (j + 1))) * ((1 - c) * qPoch q (c * q) j)) := by
              rw [hsub, ha_s, hc_s, hqp, pow_succ]
              ring
        _ = -(q ^ (-(m : ℤ)) * ((1 - a) / (1 - c))) *
              (qPoch q (q ^ (-(m : ℤ))) j * qPoch q (a * q) j * q ^ j /
                (qPoch q q j * qPoch q (c * q) j)) := by
              rw [neg_mul, hqm]
              field_simp [h1qj, hc1, hqj0, hcj0, hcqj]
    have hg_last : g (m + 1) = 0 := by
      dsimp only [g]
      rw [qPoch_neg_q_succ_eq_zero q hq m]
      simp
    have hsplit : ∑ j ∈ Finset.range (m + 2),
          qPoch q (q ^ (-((m + 1 : ℕ) : ℤ))) j * qPoch q a j * q ^ j /
            (qPoch q q j * qPoch q c j) =
        ∑ j ∈ Finset.range (m + 1), g j -
          q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) * ∑ j ∈ Finset.range (m + 1), h j := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      have h0 : qPoch q (q ^ (-((m + 1 : ℕ) : ℤ))) 0 * qPoch q a 0 * q ^ 0 /
          (qPoch q q 0 * qPoch q c 0) = g 0 := by simp [g, qPoch_zero]
      have hsum_d :
          ∑ j ∈ Finset.range (m + 1),
              (qPoch q (q ^ (-((m + 1 : ℕ) : ℤ))) (j + 1) * qPoch q a (j + 1) * q ^ (j + 1) /
                (qPoch q q (j + 1) * qPoch q c (j + 1)) - g (j + 1)) =
            ∑ j ∈ Finset.range (m + 1),
              (-(q ^ (-(m : ℤ)) * ((1 - a) / (1 - c))) * h j) :=
        Finset.sum_congr rfl hdiff
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_d
      have hg_shift : g 0 + ∑ j ∈ Finset.range (m + 1), g (j + 1) =
          ∑ j ∈ Finset.range (m + 1), g j := by
        rw [add_comm, ← Finset.sum_range_succ' g (m + 1), Finset.sum_range_succ, hg_last, add_zero]
      linear_combination h0 + hsum_d + hg_shift
    rw [hsplit, ih1, ih2]
    have hprod_q : (∏ i ∈ Finset.range m, (a * q - c * q * q ^ i)) =
        q ^ m * ∏ i ∈ Finset.range m, (a - c * q ^ i) := by
      calc (∏ i ∈ Finset.range m, (a * q - c * q * q ^ i))
          = ∏ i ∈ Finset.range m, (q * (a - c * q ^ i)) := by
              refine Finset.prod_congr rfl fun i _ => by ring
        _ = (∏ _ ∈ Finset.range m, q) * ∏ i ∈ Finset.range m, (a - c * q ^ i) :=
              Finset.prod_mul_distrib
        _ = q ^ m * ∏ i ∈ Finset.range m, (a - c * q ^ i) := by simp
    have hcs : qPoch q c (m + 1) = (1 - c) * qPoch q (c * q) m := qPoch_succ_shift _ _ _
    have hcs' : qPoch q c (m + 1) = qPoch q c m * (1 - c * q ^ m) := qPoch_succ _ _ _
    have h1mc : 1 - c * q ^ m ≠ 0 := right_ne_zero_of_mul (by rwa [← hcs'])
    have hqm : q ^ (-(m : ℤ)) * q ^ m = 1 := by
      rw [← zpow_natCast q m, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    have hcqm : qPoch q (c * q) m ≠ 0 := hcq m le_rfl
    rw [hprod_q, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range m, (a - c * q ^ i))]
    have h1_eq : (1 - c) * qPoch q (c * q) m = qPoch q c m * (1 - c * q ^ m) :=
      hcs.symm.trans hcs'
    have hsecond : q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) *
        ((q ^ m * ∏ i ∈ Finset.range m, (a - c * q ^ i)) / qPoch q (c * q) m) =
        (1 - a) * (∏ i ∈ Finset.range m, (a - c * q ^ i)) / (qPoch q c m * (1 - c * q ^ m)) := by
      have hdiv_eq :
          q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) *
              ((q ^ m * ∏ i ∈ Finset.range m, (a - c * q ^ i)) / qPoch q (c * q) m) =
            ((q ^ (-(m : ℤ)) * q ^ m) * ((1 - a) * ∏ i ∈ Finset.range m, (a - c * q ^ i))) /
              ((1 - c) * qPoch q (c * q) m) := by
        field_simp [hc1, hcqm]
      rw [hdiv_eq, hqm, one_mul, h1_eq]
    rw [hsecond, hcs']
    field_simp [hcm, h1mc]
    ring

private theorem qChuVandermonde {K : Type*} [Field K] (q a c : K) (m : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0)
    (hqq : ∀ j ≤ m, qPoch q q j ≠ 0) (hc : ∀ j ≤ m, qPoch q c j ≠ 0) :
    ∑ j ∈ Finset.range (m + 1),
        qPoch q (q ^ (-(m : ℤ))) j * qPoch q a j * q ^ j / (qPoch q q j * qPoch q c j) =
      qPoch q (c / a) m * a ^ m / qPoch q c m := by
  rw [qChuVandermonde_mul q hq m a c hqq hc]
  congr 1
  calc ∏ i ∈ Finset.range m, (a - c * q ^ i)
      = ∏ i ∈ Finset.range m, (a * (1 - (c / a) * q ^ i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          field_simp [ha]
    _ = (∏ _ ∈ Finset.range m, a) * qPoch q (c / a) m := Finset.prod_mul_distrib
    _ = qPoch q (c / a) m * a ^ m := by simp [mul_comm]

private theorem qChuVandermonde_rev {K : Type*} [Field K] (q x c : K) (m : ℕ)
    (hq : q ≠ 0) (hx : x ≠ 0) (hc0 : c ≠ 0)
    (hqq : ∀ j ≤ m, qPoch q q j ≠ 0) (hc : ∀ j ≤ m, qPoch q c j ≠ 0) :
    ∑ j ∈ Finset.range (m + 1),
        qPoch q (q ^ (-(m : ℤ))) j * qPoch q x j * (c * q ^ m / x) ^ j /
          (qPoch q q j * qPoch q c j) =
      qPoch q (c / x) m / qPoch q c m := by
  have hqi : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hqq_inv : ∀ j ≤ m, qPoch q⁻¹ q⁻¹ j ≠ 0 := fun j hj => by
    rw [qPoch_inv q q hq hq j]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hqi)) (zpow_ne_zero _ hq))
      (hqq j hj)
  have hc_inv : ∀ j ≤ m, qPoch q⁻¹ c⁻¹ j ≠ 0 := fun j hj => by
    rw [qPoch_inv q c hq hc0 j]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hci)) (zpow_ne_zero _ hq))
      (hc j hj)
  have hmain := qChuVandermonde q⁻¹ x⁻¹ c⁻¹ m hqi hxi hqq_inv hc_inv
  have hqm_inv : (q⁻¹) ^ (-(m : ℤ)) = q ^ m := by
    rw [← zpow_neg_one, ← zpow_mul, neg_mul, one_mul, neg_neg, zpow_natCast]
  have hlhs :
      ∑ j ∈ Finset.range (m + 1),
          qPoch q⁻¹ ((q⁻¹) ^ (-(m : ℤ))) j * qPoch q⁻¹ x⁻¹ j * (q⁻¹) ^ j /
            (qPoch q⁻¹ q⁻¹ j * qPoch q⁻¹ c⁻¹ j) =
        ∑ j ∈ Finset.range (m + 1),
          qPoch q (q ^ (-(m : ℤ))) j * qPoch q x j * (c * q ^ m / x) ^ j /
            (qPoch q q j * qPoch q c j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqmj : qPoch q⁻¹ ((q⁻¹) ^ (-(m : ℤ))) j =
        (-1 : K) ^ j * q ^ (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
          qPoch q (q ^ (-(m : ℤ))) j := by
      rw [hqm_inv]
      have hinv := qPoch_inv q (q ^ (-(m : ℤ))) hq (zpow_ne_zero _ hq) j
      have hqmi : (q ^ (-(m : ℤ)))⁻¹ = q ^ m := by
        rw [← zpow_neg, neg_neg, zpow_natCast]
      rw [hqmi] at hinv
      rw [hinv]
      have hpow : (-q ^ m) ^ j = (-1 : K) ^ j * q ^ ((j : ℤ) * (m : ℤ)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← zpow_natCast q (m * j)]
        congr 2; push_cast; ring
      rw [hpow]
      calc ((-1 : K) ^ j * q ^ ((j : ℤ) * (m : ℤ))) *
              q ^ (-(((∑ i ∈ Finset.range j, i : ℕ) : ℤ))) * qPoch q (q ^ (-(m : ℤ))) j
          = (-1 : K) ^ j *
              (q ^ ((j : ℤ) * (m : ℤ)) * q ^ (-(((∑ i ∈ Finset.range j, i : ℕ) : ℤ)))) *
              qPoch q (q ^ (-(m : ℤ))) j := by ring
        _ = (-1 : K) ^ j * q ^ (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
              qPoch q (q ^ (-(m : ℤ))) j := by
            rw [← zpow_add₀ hq, ← sub_eq_add_neg]
    rw [hqmj, qPoch_inv q x hq hx j, qPoch_inv q q hq hq j, qPoch_inv q c hq hc0 j]
    have h_tri : q ^ (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
        q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) /
        (q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
          q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ))) = (q ^ m) ^ j := by
      rw [← zpow_natCast q m, ← zpow_natCast (q ^ (m : ℤ)) j, ← zpow_mul]
      have hexp1 : (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) +
          (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) =
          (m : ℤ) * j + 2 * (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) := by ring
      rw [← zpow_add₀ hq, hexp1]
      have h2t : q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
          q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) =
          q ^ (2 * (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ))) := by
        rw [← zpow_add₀ hq, two_mul]
      rw [h2t, zpow_add₀ hq, mul_div_cancel_right₀ _ (zpow_ne_zero _ hq)]
    have h_scalar :
        ((-1 : K) ^ j * (-x⁻¹) ^ j * (q⁻¹) ^ j) / ((-q⁻¹) ^ j * (-c⁻¹) ^ j) = (c / x) ^ j := by
      have hneg1 : (-x⁻¹) ^ j = (-1 : K) ^ j * (x⁻¹) ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
      have hneg2 : (-q⁻¹) ^ j = (-1 : K) ^ j * (q⁻¹) ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
      have hneg3 : (-c⁻¹) ^ j = (-1 : K) ^ j * (c⁻¹) ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
      have hneg1_ne : (-1 : K) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hinv_x : (x⁻¹) ^ j = (x ^ j)⁻¹ := inv_pow x j
      have hinv_c : (c⁻¹) ^ j = (c ^ j)⁻¹ := inv_pow c j
      have hinv_q : (q⁻¹) ^ j = (q ^ j)⁻¹ := inv_pow q j
      rw [hneg1, hneg2, hneg3, hinv_x, hinv_c, hinv_q, div_pow]
      field_simp [hx, hc0, hq, hneg1_ne]
    have hqj0 : qPoch q q j ≠ 0 := hqq j hjle
    have hcj0 : qPoch q c j ≠ 0 := hc j hjle
    calc ((-1 : K) ^ j * q ^ (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
            qPoch q (q ^ (-(m : ℤ))) j) *
          ((-x⁻¹) ^ j * q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) * qPoch q x j) * (q⁻¹) ^ j /
          (((-q⁻¹) ^ j * q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) * qPoch q q j) *
            ((-c⁻¹) ^ j * q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) * qPoch q c j))
        = (qPoch q (q ^ (-(m : ℤ))) j * qPoch q x j / (qPoch q q j * qPoch q c j)) *
            (((-1 : K) ^ j * (-x⁻¹) ^ j * (q⁻¹) ^ j) / ((-q⁻¹) ^ j * (-c⁻¹) ^ j)) *
            (q ^ (j * (m : ℤ) - ((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
              q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) /
              (q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)) *
                q ^ (-((∑ i ∈ Finset.range j, i : ℕ) : ℤ)))) := by
            field_simp [hq, hx, hc0, hqj0, hcj0]
      _ = (qPoch q (q ^ (-(m : ℤ))) j * qPoch q x j / (qPoch q q j * qPoch q c j)) *
            ((c / x) ^ j * (q ^ m) ^ j) := by
            rw [h_scalar, h_tri]; ring
      _ = qPoch q (q ^ (-(m : ℤ))) j * qPoch q x j * (c * q ^ m / x) ^ j /
            (qPoch q q j * qPoch q c j) := by
            rw [← mul_pow, div_mul_eq_mul_div]; ring
  have hrhs : qPoch q⁻¹ (c⁻¹ / x⁻¹) m * (x⁻¹) ^ m / qPoch q⁻¹ c⁻¹ m =
      qPoch q (c / x) m / qPoch q c m := by
    have hcx_eq : c⁻¹ / x⁻¹ = (c / x)⁻¹ := by field_simp [hx, hc0]
    rw [hcx_eq, qPoch_inv q (c / x) hq (div_ne_zero hc0 hx) m, qPoch_inv q c hq hc0 m]
    have h_cx_neg : (-(c / x)⁻¹) ^ m = (-1 : K) ^ m * (x / c) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_div]
    have h_c_neg : (-c⁻¹) ^ m = (-1 : K) ^ m * (c⁻¹) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hneg_ne : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rw [h_cx_neg, h_c_neg]
    have hcm0 : qPoch q c m ≠ 0 := hc m le_rfl
    field_simp [hx, hc0, hq, hcm0, hneg_ne, zpow_ne_zero (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) hq]
    rw [div_pow]
    simp only [one_div, inv_pow]
    field_simp [hx, hc0]
  rw [← hlhs, hmain, hrhs]

private theorem two_mul_sum_range (n : ℕ) :
    2 * ((∑ i ∈ Finset.range n, i : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih]
    push_cast
    ring

private theorem sum_range_one_sub_add (m k : ℕ) :
    (∑ i ∈ Finset.range k, ((1 : ℤ) - (m : ℤ) + (i : ℤ))) =
      (k : ℤ) * (1 - (m : ℤ)) + ((∑ i ∈ Finset.range k, i : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_add]
    push_cast
    ring

private theorem qPfaffSaalschutz_step1 {K : Type*} [Field K] (q a b c d : K) (m : ℕ)
    (hq : q ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0)
    (hqq : ∀ j ≤ m, qPoch q q j ≠ 0) (hc : ∀ j ≤ m, qPoch q c j ≠ 0)
    (hd0 : ∀ j ≤ m, qPoch q d j ≠ 0) :
    ∑ j ∈ Finset.range (m + 1),
        qPoch q a j * qPoch q b j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q j * qPoch q c j * qPoch q d j) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
        (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) *
          qPoch q (c / b) k * qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q (j - k) * qPoch q q k * qPoch q c k * qPoch q d j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hqqj : ∀ k ≤ j, qPoch q q k ≠ 0 := fun k hk => hqq k (Nat.le_trans hk hjle)
  have hcj : ∀ k ≤ j, qPoch q c k ≠ 0 := fun k hk => hc k (Nat.le_trans hk hjle)
  have hrev := qChuVandermonde_rev q (c / b) c j hq (div_ne_zero hc0 hb) hc0 hqqj hcj
  have hcb_eq : c / (c / b) = b := by field_simp [hb, hc0]
  have hcq_eq : c * q ^ j / (c / b) = b * q ^ j := by field_simp [hb, hc0]
  rw [hcb_eq, hcq_eq] at hrev
  have hfac :
      ∑ k ∈ Finset.range (j + 1),
          qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j / (qPoch q q j * qPoch q d j) *
            (qPoch q (q ^ (-(j : ℤ))) k * qPoch q (c / b) k * (b * q ^ j) ^ k /
              (qPoch q q k * qPoch q c k)) =
        qPoch q a j * qPoch q b j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q j * qPoch q c j * qPoch q d j) := by
    rw [← Finset.mul_sum, hrev]
    field_simp [hqq j hjle, hc j hjle, hd0 j hjle]
  rw [← hfac]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrevq := qPoch_rev q q⁻¹ hq (inv_ne_zero hq) hkle
  have hqi : (q⁻¹)⁻¹ = q := inv_inv q
  have hqmj : q⁻¹ * q ^ ((1 : ℤ) - j) = q ^ (-(j : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; omega
  rw [hqi, hqmj] at hrevq
  have hqj0 : qPoch q q j ≠ 0 := hqq j hjle
  have hqk0 : qPoch q q k ≠ 0 := hqq k (Nat.le_trans hkle hjle)
  have hqjk0 : qPoch q q (j - k) ≠ 0 := hqq (j - k) (Nat.le_trans (Nat.sub_le j k) hjle)
  have hck0 : qPoch q c k ≠ 0 := hc k (Nat.le_trans hkle hjle)
  have hdj0 : qPoch q d j ≠ 0 := hd0 j hjle
  have hdiv : qPoch q (q ^ (-(j : ℤ))) k / qPoch q q j =
      (-q⁻¹) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - j + i)) / qPoch q q (j - k) := by
    rw [div_eq_div_iff hqj0 hqjk0]
    exact hrevq
  have hpow : (-q⁻¹) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - j + i)) * (b * q ^ j) ^ k =
      (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) := by
    rw [sum_range_one_sub_add]
    have hneg1 : (-q⁻¹) ^ k = (-1 : K) ^ k * (q⁻¹) ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
    have hnegb : (-b) ^ k = (-1 : K) ^ k * b ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg1, hnegb, mul_pow, inv_pow_eq_zpow, ← zpow_natCast q j,
      ← zpow_natCast (q ^ (j : ℤ)) k, ← zpow_mul]
    have hsum : q ^ (-(k : ℤ)) * q ^ ((k : ℤ) * (1 - (j : ℤ)) +
        ((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ ((j : ℤ) * k) =
        q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1
      ring
    calc (-1 : K) ^ k * q ^ (-(k : ℤ)) *
            q ^ ((k : ℤ) * (1 - (j : ℤ)) + ((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) *
            (b ^ k * q ^ ((j : ℤ) * k))
        = (-1 : K) ^ k * b ^ k *
            (q ^ (-(k : ℤ)) * q ^ ((k : ℤ) * (1 - (j : ℤ)) +
              ((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ ((j : ℤ) * k)) := by ring
      _ = (-1 : K) ^ k * b ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) := by rw [hsum]
  have hsplit_term :
      qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j / (qPoch q q j * qPoch q d j) *
        (qPoch q (q ^ (-(j : ℤ))) k * qPoch q (c / b) k * (b * q ^ j) ^ k /
          (qPoch q q k * qPoch q c k)) =
      (qPoch q (q ^ (-(j : ℤ))) k / qPoch q q j) * (b * q ^ j) ^ k *
        (qPoch q (c / b) k * qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q k * qPoch q c k * qPoch q d j)) := by
    field_simp [hqj0, hqk0, hck0, hdj0]
  have hcomb_term :
      ((-q⁻¹) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - j + i)) / qPoch q q (j - k)) *
        (b * q ^ j) ^ k *
        (qPoch q (c / b) k * qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q k * qPoch q c k * qPoch q d j)) =
      ((-q⁻¹) ^ k * q ^ (∑ i ∈ Finset.range k, ((1 : ℤ) - j + i)) * (b * q ^ j) ^ k) *
        (qPoch q (c / b) k * qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q (j - k) * qPoch q q k * qPoch q c k * qPoch q d j)) := by
    field_simp [hqjk0, hqk0, hck0, hdj0]
  rw [hsplit_term, hdiv, hcomb_term, hpow]
  ring

private theorem qPfaffSaalschutz_swap {K : Type*} [Field K] (term : ℕ → ℕ → K) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), term j k =
      ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1), term (k + r) k := by
  have hleft :
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1), term j k =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          if k ≤ j then term j k else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hleft, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun j => k ≤ j) = Finset.Ico k (m + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range]
  have hmk : m + 1 - k = m - k + 1 := by omega
  rw [hmk]

private theorem qPfaffSaalschutz_inner {K : Type*} [Field K] (q a b c : K) (m k : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (hc0 : c ≠ 0) (hkle : k ≤ m)
    (hqq : ∀ j ≤ m, qPoch q q j ≠ 0) (hc : ∀ j ≤ m, qPoch q c j ≠ 0)
    (hd0 : ∀ j ≤ m, qPoch q (a * b * q ^ ((1 : ℤ) - m) / c) j ≠ 0) :
    let d : K := a * b * q ^ ((1 : ℤ) - m) / c
    ∑ r ∈ Finset.range (m - k + 1),
        (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) *
          qPoch q (c / b) k * qPoch q a (k + r) * qPoch q (q ^ (-(m : ℤ))) (k + r) *
          q ^ (k + r) /
          (qPoch q q (k + r - k) * qPoch q q k * qPoch q c k * qPoch q d (k + r)) =
      ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
        qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
        (qPoch q q k * qPoch q c k * qPoch q d m)) *
        (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k)) := by
  intro d
  have hinner_fact :
      ∑ r ∈ Finset.range (m - k + 1),
          (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) *
            qPoch q (c / b) k * qPoch q a (k + r) * qPoch q (q ^ (-(m : ℤ))) (k + r) *
            q ^ (k + r) /
            (qPoch q q (k + r - k) * qPoch q q k * qPoch q c k * qPoch q d (k + r)) =
        ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
          (qPoch q q k * qPoch q c k * qPoch q d k)) *
          ∑ r ∈ Finset.range (m - k + 1),
            qPoch q (q ^ (-((m - k : ℕ) : ℤ))) r * qPoch q (a * q ^ k) r * q ^ r /
              (qPoch q q r * qPoch q (d * q ^ k) r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hkr_le : k + r ≤ m := by omega
    have hqk0 : qPoch q q k ≠ 0 := hqq k hkle
    have hqr0 : qPoch q q r ≠ 0 := hqq r (Nat.le_trans hrle (Nat.sub_le m k))
    have hck0 : qPoch q c k ≠ 0 := hc k hkle
    have hdk0 : qPoch q d k ≠ 0 := hd0 k hkle
    have hdkr0 : qPoch q (d * q ^ k) r ≠ 0 :=
      (qPoch_ne_zero_of_add q d k r (hd0 (k + r) hkr_le)).2
    have hqm_kr : q ^ (-(m : ℤ)) * q ^ k = q ^ (-((m - k : ℕ) : ℤ)) := by
      rw [← zpow_natCast q k, ← zpow_add₀ hq]
      congr 1
      omega
    have ha_add := qPoch_add q a k r
    have hd_add := qPoch_add q d k r
    have hqm_add := qPoch_add q (q ^ (-(m : ℤ))) k r
    rw [hqm_kr] at hqm_add
    rw [ha_add, hd_add, hqm_add, pow_add q k r, Nat.add_sub_cancel_left]
    field_simp [hqk0, hqr0, hck0, hdk0, hdkr0]
  rw [hinner_fact]
  have hqq_r : ∀ r ≤ m - k, qPoch q q r ≠ 0 := fun r hr =>
    hqq r (Nat.le_trans hr (Nat.sub_le m k))
  have hd_r : ∀ r ≤ m - k, qPoch q (d * q ^ k) r ≠ 0 := fun r hr =>
    (qPoch_ne_zero_of_add q d k r (hd0 (k + r) (by omega))).2
  have hcv := qChuVandermonde q (a * q ^ k) (d * q ^ k) (m - k) hq
    (mul_ne_zero ha (pow_ne_zero k hq)) hqq_r hd_r
  have hd_ratio : (d * q ^ k) / (a * q ^ k) = (b / c) * q ^ ((1 : ℤ) - m) := by
    simp only [d]
    field_simp [ha, hc0, hq]
  have hd_comb : qPoch q d k * qPoch q (d * q ^ k) (m - k) = qPoch q d m := by
    rw [← qPoch_add, Nat.add_sub_of_le hkle]
  have hdk0 : qPoch q d k ≠ 0 := hd0 k hkle
  have hdkmk0 : qPoch q (d * q ^ k) (m - k) ≠ 0 := hd_r (m - k) le_rfl
  have hdm0 : qPoch q d m ≠ 0 := hd0 m le_rfl
  have hqk0 : qPoch q q k ≠ 0 := hqq k hkle
  have hck0 : qPoch q c k ≠ 0 := hc k hkle
  rw [hcv, hd_ratio]
  calc (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
          (qPoch q q k * qPoch q c k * qPoch q d k) *
        (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k) /
          qPoch q (d * q ^ k) (m - k))
      = (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k *
          (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k)) /
          (qPoch q q k * qPoch q c k * (qPoch q d k * qPoch q (d * q ^ k) (m - k))) := by
          field_simp [hqk0, hck0, hdk0, hdkmk0]
    _ = ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
          (qPoch q q k * qPoch q c k * qPoch q d m)) *
          (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k)) := by
          rw [hd_comb]
          field_simp [hqk0, hck0, hdm0]

private theorem qPfaffSaalschutz {K : Type*} [Field K] (q a b c : K) (m : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0)
    (hqq : ∀ j ≤ m, qPoch q q j ≠ 0)
    (hc : ∀ j ≤ m, qPoch q c j ≠ 0)
    (hd : ∀ j ≤ m, qPoch q (a * b * q ^ ((1 : ℤ) - m) / c) j ≠ 0)
    (_hcb : ∀ j ≤ m, qPoch q (c / b) j ≠ 0)
    (hc_ab : qPoch q (c / (a * b)) m ≠ 0) :
    ∑ j ∈ Finset.range (m + 1),
        qPoch q a j * qPoch q b j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
          (qPoch q q j * qPoch q c j * qPoch q (a * b * q ^ ((1 : ℤ) - m) / c) j) =
      qPoch q (c / a) m * qPoch q (c / b) m / (qPoch q c m * qPoch q (c / (a * b)) m) := by
  let d : K := a * b * q ^ ((1 : ℤ) - m) / c
  have hd0 : ∀ j ≤ m, qPoch q d j ≠ 0 := hd
  let term : ℕ → ℕ → K := fun j k =>
    (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) *
      qPoch q (c / b) k * qPoch q a j * qPoch q (q ^ (-(m : ℤ))) j * q ^ j /
      (qPoch q q (j - k) * qPoch q q k * qPoch q c k * qPoch q d j)
  have hstep1 := qPfaffSaalschutz_step1 q a b c d m hq hb hc0 hqq hc hd0
  have hswap := qPfaffSaalschutz_swap term m
  have hinner : ∀ k ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (m - k + 1), term (k + r) k =
        ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
          (qPoch q q k * qPoch q c k * qPoch q d m)) *
          (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k)) := fun k hk =>
    qPfaffSaalschutz_inner q a b c m k hq ha hc0
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hqq hc hd0
  have houter :
      ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1), term (k + r) k =
        ((-1 : K) ^ m * (a * b / c) ^ m * q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) *
          qPoch q (c / b) m / qPoch q d m) *
          ∑ k ∈ Finset.range (m + 1),
            qPoch q (q ^ (-(m : ℤ))) k * qPoch q a k * (c * q ^ m / a) ^ k /
              (qPoch q q k * qPoch q c k) := by
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrev_bc := qPoch_rev q (b / c) hq (div_ne_zero hb hc0) (Nat.sub_le m k)
    have hbc_inv : (b / c)⁻¹ = c / b := inv_div b c
    have hmk_sub : m - (m - k) = k := Nat.sub_sub_self hkle
    rw [hbc_inv, hmk_sub] at hrev_bc
    have hq_exp : ((∑ i ∈ Finset.range k, i : ℕ) : ℤ) + (k : ℤ) +
        (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i)) + (k : ℤ) * ((m - k : ℕ) : ℤ) =
        -(((∑ i ∈ Finset.range m, i : ℕ) : ℤ)) + (m : ℤ) * k := by
      rw [sum_range_one_sub_add]
      have ht1 := two_mul_sum_range k
      have ht2 := two_mul_sum_range (m - k)
      have ht3 := two_mul_sum_range m
      have hmk_cast : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
      rw [hmk_cast] at ht2 ⊢
      linarith
    have h_scalar : (-b) ^ k * (-(b / c)) ^ (m - k) * (a * q ^ k) ^ (m - k) *
        q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
        q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i)) =
        (-1 : K) ^ m * (a * b / c) ^ m * q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) *
          (c * q ^ m / a) ^ k := by
      have hm_eq : k + (m - k) = m := Nat.add_sub_of_le hkle
      have hneg_b : (-b) ^ k = (-1 : K) ^ k * b ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
      have hneg_bc : (-(b / c)) ^ (m - k) = (-1 : K) ^ (m - k) * b ^ (m - k) / c ^ (m - k) := by
        rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_div_assoc']
      have haq_pow : (a * q ^ k) ^ (m - k) = a ^ (m - k) * q ^ ((k : ℤ) * ((m - k : ℕ) : ℤ)) := by
        rw [mul_pow, ← pow_mul, ← zpow_natCast q (k * (m - k))]
        congr 2
      have hq_all :
          q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
            q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i)) *
            q ^ ((k : ℤ) * ((m - k : ℕ) : ℤ)) =
          q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) * (q ^ m) ^ k := by
        rw [← zpow_natCast q k, ← zpow_natCast q m, ← zpow_natCast (q ^ (m : ℤ)) k, ← zpow_mul,
          ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, hq_exp]
      have hneg1 : (-1 : K) ^ k * (-1 : K) ^ (m - k) = (-1 : K) ^ m := by
        rw [← pow_add, hm_eq]
      have hb_pow : b ^ k * b ^ (m - k) = b ^ m := by rw [← pow_add, hm_eq]
      have hc_pow : c ^ k * c ^ (m - k) = c ^ m := by rw [← pow_add, hm_eq]
      have ha_pow : a ^ k * a ^ (m - k) = a ^ m := by rw [← pow_add, hm_eq]
      rw [hneg_b, hneg_bc, haq_pow]
      calc (-1 : K) ^ k * b ^ k * ((-1 : K) ^ (m - k) * b ^ (m - k) / c ^ (m - k)) *
            (a ^ (m - k) * q ^ ((k : ℤ) * ((m - k : ℕ) : ℤ))) *
            q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
            q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i))
          = ((-1 : K) ^ k * (-1 : K) ^ (m - k)) * (b ^ k * b ^ (m - k)) * a ^ (m - k) /
              c ^ (m - k) *
              (q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
                q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i)) *
                q ^ ((k : ℤ) * ((m - k : ℕ) : ℤ))) := by
              field_simp [hc0]
        _ = (-1 : K) ^ m * b ^ m * a ^ (m - k) / c ^ (m - k) *
              (q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) * (q ^ m) ^ k) := by
              rw [hneg1, hb_pow, hq_all]
        _ = (-1 : K) ^ m * (a * b / c) ^ m * q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) *
              (c * q ^ m / a) ^ k := by
              rw [div_pow, mul_pow, div_pow, mul_pow]
              field_simp [ha, hc0]
              rw [← hc_pow, ← ha_pow]
              ring
    have hqk0 : qPoch q q k ≠ 0 := hqq k hkle
    have hck0 : qPoch q c k ≠ 0 := hc k hkle
    have hdm0 : qPoch q d m ≠ 0 := hd0 m le_rfl
    calc (-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
          qPoch q (c / b) k * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
          (qPoch q q k * qPoch q c k * qPoch q d m) *
          (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * (a * q ^ k) ^ (m - k))
        = ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
            (a * q ^ k) ^ (m - k) *
            (qPoch q ((b / c) * q ^ ((1 : ℤ) - m)) (m - k) * qPoch q (c / b) k)) *
            qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
            (qPoch q q k * qPoch q c k * qPoch q d m) := by
            field_simp [hqk0, hck0, hdm0]
      _ = ((-b) ^ k * q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
            (a * q ^ k) ^ (m - k) *
            ((-(b / c)) ^ (m - k) *
              q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i)) * qPoch q (c / b) m)) *
            qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
            (qPoch q q k * qPoch q c k * qPoch q d m) := by
            rw [hrev_bc]
      _ = ((-b) ^ k * (-(b / c)) ^ (m - k) * (a * q ^ k) ^ (m - k) *
            q ^ (((∑ i ∈ Finset.range k, i : ℕ) : ℤ)) * q ^ k *
            q ^ (∑ i ∈ Finset.range (m - k), ((1 : ℤ) - m + i))) *
            qPoch q (c / b) m * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
            (qPoch q q k * qPoch q c k * qPoch q d m) := by ring
      _ = ((-1 : K) ^ m * (a * b / c) ^ m * q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) *
            (c * q ^ m / a) ^ k) *
            qPoch q (c / b) m * qPoch q a k * qPoch q (q ^ (-(m : ℤ))) k /
            (qPoch q q k * qPoch q c k * qPoch q d m) := by rw [h_scalar]
      _ = (-1 : K) ^ m * (a * b / c) ^ m * q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) *
            qPoch q (c / b) m / qPoch q d m *
            (qPoch q (q ^ (-(m : ℤ))) k * qPoch q a k * (c * q ^ m / a) ^ k /
              (qPoch q q k * qPoch q c k)) := by
            field_simp [hqk0, hck0, hdm0]
  have hcv_outer := qChuVandermonde_rev q a c m hq ha hc0 hqq hc
  have hrev_d := qPoch_rev q (a * b / c) hq (div_ne_zero (mul_ne_zero ha hb) hc0) (le_refl m)
  have hdm_eq : a * b / c * q ^ ((1 : ℤ) - m) = d := by
    simp only [d]; ring
  have hd_inv : (a * b / c)⁻¹ = c / (a * b) := inv_div _ _
  have hq0_diff : m - m = 0 := Nat.sub_self m
  rw [hdm_eq, hd_inv, hq0_diff, qPoch_zero, mul_one] at hrev_d
  have h_qsum : (∑ i ∈ Finset.range m, ((1 : ℤ) - m + i)) =
      -(((∑ i ∈ Finset.range m, i : ℕ) : ℤ)) := by
    rw [sum_range_one_sub_add]
    have ht := two_mul_sum_range m
    linarith
  rw [h_qsum] at hrev_d
  have hneg_abc : (-(a * b / c)) ^ m = (-1 : K) ^ m * (a * b / c) ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg_abc] at hrev_d
  have hcm0 : qPoch q c m ≠ 0 := hc m le_rfl
  have hdm0 : qPoch q d m ≠ 0 := hd0 m le_rfl
  have hneg1_ne : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hqsum_ne : q ^ (-(((∑ i ∈ Finset.range m, i : ℕ) : ℤ))) ≠ 0 := zpow_ne_zero _ hq
  rw [hstep1, hswap, houter, hcv_outer, hrev_d]
  field_simp [hcm0, hdm0, hc_ab, hq, ha, hb, hc0, hneg1_ne, hqsum_ne]

private theorem baileyMatrix_eq_generic {K : Type*} [Field K] (q a ρ₁ ρ₂ : K)
    (hq : q ≠ 0) (ha : a ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ j, qPoch q q j ≠ 0)
    (haq : ∀ j, qPoch q (a * q) j ≠ 0)
    (hd₁ : ∀ j, qPoch q (a * q / ρ₁) j ≠ 0)
    (hd₂ : ∀ j, qPoch q (a * q / ρ₂) j ≠ 0)
    (hres : ∀ j, qPoch q (a * q / (ρ₁ * ρ₂)) j ≠ 0)
    (hres' : ∀ m j, qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc k n,
        (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
          (a * q / (ρ₁ * ρ₂)) ^ r) /
          (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (1 / (qPoch q q (r - k) * qPoch q (a * q) (r + k))) =
      1 / (qPoch q q (n - k) * qPoch q (a * q) (n + k)) *
        ((qPoch q ρ₁ k * qPoch q ρ₂ k * (a * q / (ρ₁ * ρ₂)) ^ k) /
          (qPoch q (a * q / ρ₁) k * qPoch q (a * q / ρ₂) k)) := by
  let m : ℕ := n - k
  have hreidx :
      ∑ r ∈ Finset.Icc k n,
          (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
            (a * q / (ρ₁ * ρ₂)) ^ r) /
            (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
            (1 / (qPoch q q (r - k) * qPoch q (a * q) (r + k))) =
        ∑ j ∈ Finset.range (m + 1),
          (qPoch q ρ₁ (k + j) * qPoch q ρ₂ (k + j) *
            qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) * (a * q / (ρ₁ * ρ₂)) ^ (k + j)) /
            (qPoch q q (m - j) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
            (1 / (qPoch q q j * qPoch q (a * q) (2 * k + j))) := by
    have hIcc : Finset.Icc k n = Finset.Ico k (n + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hmn : n + 1 - k = m + 1 := by omega
    rw [hmn]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub1 : n - (k + j) = m - j := by omega
    have hsub2 : k + j - k = j := Nat.add_sub_cancel_left k j
    have hadd : k + j + k = 2 * k + j := by omega
    rw [hsub1, hsub2, hadd]
  have hx_ne : ρ₁ * ρ₂ / (a * q) ≠ 0 :=
    div_ne_zero (mul_ne_zero hρ₁ hρ₂) (mul_ne_zero ha hq)
  have hfront :
      ∑ j ∈ Finset.range (m + 1),
          (qPoch q ρ₁ (k + j) * qPoch q ρ₂ (k + j) *
            qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) * (a * q / (ρ₁ * ρ₂)) ^ (k + j)) /
            (qPoch q q (m - j) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
            (1 / (qPoch q q j * qPoch q (a * q) (2 * k + j))) =
        (qPoch q ρ₁ k * qPoch q ρ₂ k * qPoch q (a * q / (ρ₁ * ρ₂)) m *
          (a * q / (ρ₁ * ρ₂)) ^ k /
          (qPoch q q m * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n *
            qPoch q (a * q) (2 * k))) *
          ∑ j ∈ Finset.range (m + 1),
            qPoch q (ρ₁ * q ^ k) j * qPoch q (ρ₂ * q ^ k) j * qPoch q (q ^ (-(m : ℤ))) j *
              q ^ j /
              (qPoch q q j * qPoch q (a * q ^ (2 * k + 1)) j *
                qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrev1 := qPoch_rev q (ρ₁ * ρ₂ / (a * q)) hq hx_ne hjle
    have hinv1 : (ρ₁ * ρ₂ / (a * q))⁻¹ = a * q / (ρ₁ * ρ₂) := inv_div _ _
    have hbase1 : (ρ₁ * ρ₂ / (a * q)) * q ^ ((1 : ℤ) - m) = ρ₁ * ρ₂ / (a * q ^ m) := by
      have hqpow : q ^ (-(m : ℤ)) * q = q ^ ((1 : ℤ) - m) := by
        calc q ^ (-(m : ℤ)) * q = q ^ (-(m : ℤ)) * q ^ (1 : ℤ) := by rw [zpow_one]
          _ = q ^ ((1 : ℤ) - m) := by rw [← zpow_add₀ hq]; congr 1; omega
      rw [← hqpow, zpow_neg, zpow_natCast]
      field_simp [hq, ha]
    rw [hinv1, hbase1] at hrev1
    have hrev2 := qPoch_rev q q⁻¹ hq (inv_ne_zero hq) hjle
    have hinv2 : (q⁻¹)⁻¹ = q := inv_inv q
    have hbase2 : q⁻¹ * q ^ ((1 : ℤ) - m) = q ^ (-(m : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; omega
    rw [hinv2, hbase2] at hrev2
    have hm_j : qPoch q q (m - j) ≠ 0 := hqq (m - j)
    have hm0 : qPoch q q m ≠ 0 := hqq m
    have hd_j : qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j ≠ 0 := hres' m j
    have hratio_eq :
        qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) * qPoch q q m *
          qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * a ^ j =
        qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q (q ^ (-(m : ℤ))) j *
          qPoch q q (m - j) * (ρ₁ * ρ₂) ^ j := by
      have hsc : (-(ρ₁ * ρ₂ / (a * q))) ^ j * a ^ j = (-q⁻¹) ^ j * (ρ₁ * ρ₂) ^ j := by
        have h1 : (-(ρ₁ * ρ₂ / (a * q))) ^ j = (-1 : K) ^ j * (ρ₁ * ρ₂ / (a * q)) ^ j := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have h2 : (-q⁻¹) ^ j = (-1 : K) ^ j * (q⁻¹) ^ j := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hneg1_ne : (-1 : K) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        rw [h1, h2, div_pow, inv_pow, mul_pow]
        field_simp [ha, hq, hneg1_ne]
        ring
      calc qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) * qPoch q q m *
              qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * a ^ j
          = (qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * qPoch q (a * q / (ρ₁ * ρ₂)) (m - j)) *
              qPoch q q m * a ^ j := by ring
        _ = ((-(ρ₁ * ρ₂ / (a * q))) ^ j * q ^ (∑ i ∈ Finset.range j, ((1 : ℤ) - m + i)) *
              qPoch q (a * q / (ρ₁ * ρ₂)) m) * qPoch q q m * a ^ j := by rw [hrev1]
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q q m *
              q ^ (∑ i ∈ Finset.range j, ((1 : ℤ) - m + i)) *
              ((-(ρ₁ * ρ₂ / (a * q))) ^ j * a ^ j) := by ring
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q q m *
              q ^ (∑ i ∈ Finset.range j, ((1 : ℤ) - m + i)) *
              ((-q⁻¹) ^ j * (ρ₁ * ρ₂) ^ j) := by rw [hsc]
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m *
              ((-q⁻¹) ^ j * q ^ (∑ i ∈ Finset.range j, ((1 : ℤ) - m + i)) * qPoch q q m) *
              (ρ₁ * ρ₂) ^ j := by ring
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m *
              (qPoch q (q ^ (-(m : ℤ))) j * qPoch q q (m - j)) * (ρ₁ * ρ₂) ^ j := by
              rw [hrev2]
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q (q ^ (-(m : ℤ))) j *
              qPoch q q (m - j) * (ρ₁ * ρ₂) ^ j := by ring
    have hratio : qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) / qPoch q q (m - j) =
        qPoch q (a * q / (ρ₁ * ρ₂)) m / qPoch q q m *
          (qPoch q (q ^ (-(m : ℤ))) j / qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j) *
          (ρ₁ * ρ₂ / a) ^ j := by
      have hrhs_re :
          qPoch q (a * q / (ρ₁ * ρ₂)) m / qPoch q q m *
            (qPoch q (q ^ (-(m : ℤ))) j / qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j) *
            (ρ₁ * ρ₂ / a) ^ j =
          (qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q (q ^ (-(m : ℤ))) j * (ρ₁ * ρ₂) ^ j) /
            (qPoch q q m * qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * a ^ j) := by
        rw [div_pow]; ring
      rw [hrhs_re, div_eq_div_iff hm_j (mul_ne_zero (mul_ne_zero hm0 hd_j) (pow_ne_zero j ha))]
      calc (qPoch q (a * q / (ρ₁ * ρ₂)) (m - j)) *
              (qPoch q q m * qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * a ^ j)
          = qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) * qPoch q q m *
              qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j * a ^ j := by ring
        _ = qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q (q ^ (-(m : ℤ))) j *
              qPoch q q (m - j) * (ρ₁ * ρ₂) ^ j := hratio_eq
        _ = (qPoch q (a * q / (ρ₁ * ρ₂)) m * qPoch q (q ^ (-(m : ℤ))) j * (ρ₁ * ρ₂) ^ j) *
              qPoch q q (m - j) := by ring
    have haq_2k : qPoch q (a * q) (2 * k + j) =
        qPoch q (a * q) (2 * k) * qPoch q (a * q ^ (2 * k + 1)) j := by
      rw [qPoch_add]
      congr 2
      rw [mul_assoc, ← pow_succ']
    rw [qPoch_add q ρ₁ k j, qPoch_add q ρ₂ k j, haq_2k, pow_add _ k j]
    have hpow_q : (a * q / (ρ₁ * ρ₂)) ^ j * (ρ₁ * ρ₂ / a) ^ j = q ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp [ha, hρ₁, hρ₂]
    have hqj0 : qPoch q q j ≠ 0 := hqq j
    have haq2k0 : qPoch q (a * q) (2 * k) ≠ 0 := haq (2 * k)
    have haq2kj0 : qPoch q (a * q ^ (2 * k + 1)) j ≠ 0 := by
      have h := haq (2 * k + j)
      rw [haq_2k] at h
      exact right_ne_zero_of_mul h
    have hd1n0 : qPoch q (a * q / ρ₁) n ≠ 0 := hd₁ n
    have hd2n0 : qPoch q (a * q / ρ₂) n ≠ 0 := hd₂ n
    calc (qPoch q ρ₁ k * qPoch q (ρ₁ * q ^ k) j * (qPoch q ρ₂ k * qPoch q (ρ₂ * q ^ k) j) *
            qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) *
            ((a * q / (ρ₁ * ρ₂)) ^ k * (a * q / (ρ₁ * ρ₂)) ^ j)) /
            (qPoch q q (m - j) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
            (1 / (qPoch q q j * (qPoch q (a * q) (2 * k) * qPoch q (a * q ^ (2 * k + 1)) j)))
        = (qPoch q ρ₁ k * qPoch q ρ₂ k * (a * q / (ρ₁ * ρ₂)) ^ k /
            (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n * qPoch q (a * q) (2 * k))) *
            (qPoch q (a * q / (ρ₁ * ρ₂)) (m - j) / qPoch q q (m - j)) *
            ((a * q / (ρ₁ * ρ₂)) ^ j *
              (qPoch q (ρ₁ * q ^ k) j * qPoch q (ρ₂ * q ^ k) j /
                (qPoch q q j * qPoch q (a * q ^ (2 * k + 1)) j))) := by
            field_simp [hm_j, hd1n0, hd2n0, hqj0, haq2k0, haq2kj0]
      _ = (qPoch q ρ₁ k * qPoch q ρ₂ k * (a * q / (ρ₁ * ρ₂)) ^ k /
            (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n * qPoch q (a * q) (2 * k))) *
            (qPoch q (a * q / (ρ₁ * ρ₂)) m / qPoch q q m *
              (qPoch q (q ^ (-(m : ℤ))) j / qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j) *
              (ρ₁ * ρ₂ / a) ^ j) *
            ((a * q / (ρ₁ * ρ₂)) ^ j *
              (qPoch q (ρ₁ * q ^ k) j * qPoch q (ρ₂ * q ^ k) j /
                (qPoch q q j * qPoch q (a * q ^ (2 * k + 1)) j))) := by rw [hratio]
      _ = (qPoch q ρ₁ k * qPoch q ρ₂ k * qPoch q (a * q / (ρ₁ * ρ₂)) m *
            (a * q / (ρ₁ * ρ₂)) ^ k /
            (qPoch q q m * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n *
              qPoch q (a * q) (2 * k))) *
            (qPoch q (ρ₁ * q ^ k) j * qPoch q (ρ₂ * q ^ k) j * qPoch q (q ^ (-(m : ℤ))) j *
              ((a * q / (ρ₁ * ρ₂)) ^ j * (ρ₁ * ρ₂ / a) ^ j) /
              (qPoch q q j * qPoch q (a * q ^ (2 * k + 1)) j *
                qPoch q (ρ₁ * ρ₂ / (a * q ^ m)) j)) := by
            field_simp [hm0, hd_j, hqj0, haq2kj0, hd1n0, hd2n0, haq2k0]
      _ = _ := by rw [hpow_q]
  have hq2k1 : q ^ (2 * k + 1) = q * q ^ k * q ^ k := by
    rw [mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_succ']
  have hd_ps_eq : (ρ₁ * q ^ k) * (ρ₂ * q ^ k) * q ^ ((1 : ℤ) - m) / (a * q ^ (2 * k + 1)) =
      ρ₁ * ρ₂ / (a * q ^ m) := by
    have hpow : q ^ k * q ^ k * q ^ ((1 : ℤ) - m) / q ^ (2 * k + 1) = q ^ (-(m : ℤ)) := by
      rw [← zpow_natCast q k, ← zpow_natCast q (2 * k + 1), ← zpow_add₀ hq, ← zpow_add₀ hq,
        ← zpow_sub₀ hq]
      congr 1; push_cast; ring
    calc (ρ₁ * q ^ k) * (ρ₂ * q ^ k) * q ^ ((1 : ℤ) - m) / (a * q ^ (2 * k + 1))
        = (ρ₁ * ρ₂ / a) * (q ^ k * q ^ k * q ^ ((1 : ℤ) - m) / q ^ (2 * k + 1)) := by
            field_simp [hq, ha]
      _ = (ρ₁ * ρ₂ / a) * q ^ (-(m : ℤ)) := by rw [hpow]
      _ = ρ₁ * ρ₂ / (a * q ^ m) := by rw [zpow_neg, zpow_natCast]; ring
  have hc1_eq : (a * q ^ (2 * k + 1)) / (ρ₁ * q ^ k) = (a * q / ρ₁) * q ^ k := by
    rw [hq2k1]; field_simp [hq, hρ₁]
  have hc2_eq : (a * q ^ (2 * k + 1)) / (ρ₂ * q ^ k) = (a * q / ρ₂) * q ^ k := by
    rw [hq2k1]; field_simp [hq, hρ₂]
  have hcab_eq : (a * q ^ (2 * k + 1)) / ((ρ₁ * q ^ k) * (ρ₂ * q ^ k)) =
      a * q / (ρ₁ * ρ₂) := by
    rw [hq2k1]; field_simp [hq, hρ₁, hρ₂]
  have hps := qPfaffSaalschutz q (ρ₁ * q ^ k) (ρ₂ * q ^ k) (a * q ^ (2 * k + 1)) m
    hq (mul_ne_zero hρ₁ (pow_ne_zero k hq)) (mul_ne_zero hρ₂ (pow_ne_zero k hq))
    (mul_ne_zero ha (pow_ne_zero (2 * k + 1) hq))
    (fun j _ => hqq j)
    (fun j _ => by
      have h := haq (2 * k + j)
      have haq_eq : a * q * q ^ (2 * k) = a * q ^ (2 * k + 1) := by rw [mul_assoc, ← pow_succ']
      rw [qPoch_add, haq_eq] at h
      exact right_ne_zero_of_mul h)
    (fun j _ => by
      rw [hd_ps_eq]
      exact hres' m j)
    (fun j _ => by
      rw [hc2_eq]
      have h := hd₂ (k + j)
      rw [qPoch_add] at h
      exact right_ne_zero_of_mul h)
    (by
      rw [hcab_eq]
      exact hres m)
  rw [hd_ps_eq, hc1_eq, hc2_eq, hcab_eq] at hps
  rw [hreidx, hfront, hps]
  have hd1_add : qPoch q (a * q / ρ₁) n =
      qPoch q (a * q / ρ₁) k * qPoch q ((a * q / ρ₁) * q ^ k) m := by
    rw [← qPoch_add]; congr 1; omega
  have hd2_add : qPoch q (a * q / ρ₂) n =
      qPoch q (a * q / ρ₂) k * qPoch q ((a * q / ρ₂) * q ^ k) m := by
    rw [← qPoch_add]; congr 1; omega
  have haq_add : qPoch q (a * q) (n + k) =
      qPoch q (a * q) (2 * k) * qPoch q (a * q ^ (2 * k + 1)) m := by
    have h2k : 2 * k + m = n + k := by omega
    rw [← h2k, qPoch_add]
    congr 2
    rw [mul_assoc, ← pow_succ']
  have hm0 : qPoch q q m ≠ 0 := hqq m
  have hd1k : qPoch q (a * q / ρ₁) k ≠ 0 := hd₁ k
  have hd2k : qPoch q (a * q / ρ₂) k ≠ 0 := hd₂ k
  have hresm : qPoch q (a * q / (ρ₁ * ρ₂)) m ≠ 0 := hres m
  have hd1m : qPoch q ((a * q / ρ₁) * q ^ k) m ≠ 0 := by
    have h := hd₁ n; rw [hd1_add] at h; exact right_ne_zero_of_mul h
  have hd2m : qPoch q ((a * q / ρ₂) * q ^ k) m ≠ 0 := by
    have h := hd₂ n; rw [hd2_add] at h; exact right_ne_zero_of_mul h
  have haqm : qPoch q (a * q ^ (2 * k + 1)) m ≠ 0 := by
    have h := haq (n + k); rw [haq_add] at h; exact right_ne_zero_of_mul h
  have haq2k : qPoch q (a * q) (2 * k) ≠ 0 := haq (2 * k)
  have hm0' : qPoch q q (n - k) ≠ 0 := hqq (n - k)
  have hd1m' : qPoch q (a * q * q ^ k / ρ₁) m ≠ 0 := by
    simpa only [div_mul_eq_mul_div] using hd1m
  have hd2m' : qPoch q (a * q * q ^ k / ρ₂) m ≠ 0 := by
    simpa only [div_mul_eq_mul_div] using hd2m
  rw [hd1_add, hd2_add, haq_add]
  have hm_eq : qPoch q q m = qPoch q q (n - k) := rfl
  simp only [div_mul_eq_mul_div]
  rw [hm_eq]
  field_simp [hm0', hd1k, hd2k, hd1m', hd2m', haq2k, haqm, hresm]

private theorem frac_inj_zero {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (h : algebraMap R (FractionRing R) p = 0) : p = 0 :=
  (IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm)

private theorem frac_inj_C_zero {K : Type*} [Field K] {c : K}
    (h : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) = 0) :
    c = 0 :=
  Polynomial.C_eq_zero.mp (frac_inj_zero h)

private theorem poly_qPoch_X_mul_ne_zero {K : Type*} [Field K] (q u : K) (n : ℕ) :
    qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C u) n ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  have h1 : Polynomial.eval 0 (qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C u) n) = 1 := by
    simp [qPoch, Polynomial.eval_prod]
  rw [h1, Polynomial.eval_zero] at hev
  exact one_ne_zero hev

private theorem poly_qPoch_X_div_ne_zero {K : Type*} [Field K] (q u : K) (hq : q ≠ 0)
    (_hu : u ≠ 0) (m j : ℕ) :
    qPoch (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C q))
      (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C u) /
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X *
          (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C q)) ^ m)) j ≠ 0 := by
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  let Xf : FractionRing (Polynomial K) := ι Polynomial.X
  have hXf : Xf ≠ 0 := fun h => Polynomial.X_ne_zero (frac_inj_zero h)
  have hprod :
      qPoch (ι (Polynomial.C q)) (ι (Polynomial.C u) / (Xf * (ι (Polynomial.C q)) ^ m)) j *
        Xf ^ j =
      ι (∏ i ∈ Finset.range j,
        (Polynomial.X - Polynomial.C (u * q ^ ((i : ℤ) - m)))) := by
    have hXfj : Xf ^ j = ∏ _ ∈ Finset.range j, Xf := by simp
    rw [qPoch, hXfj, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : ι (Polynomial.C u) * ι (Polynomial.C q) ^ i / (Xf * ι (Polynomial.C q) ^ m) =
        ι (Polynomial.C (u * q ^ ((i : ℤ) - m))) / Xf := by
      let φ : K →+* FractionRing (Polynomial K) := ι.comp Polynomial.C
      have hqm_z : q ^ ((i : ℤ) - m) = q ^ i / q ^ m := by
        rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]
      change φ u * φ q ^ i / (Xf * φ q ^ m) = φ (u * q ^ ((i : ℤ) - m)) / Xf
      rw [hqm_z, map_mul, map_div₀, map_pow, map_pow]
      ring
    calc (1 - ι (Polynomial.C u) / (Xf * ι (Polynomial.C q) ^ m) * ι (Polynomial.C q) ^ i) * Xf
        = Xf - (ι (Polynomial.C u) * ι (Polynomial.C q) ^ i / (Xf * ι (Polynomial.C q) ^ m)) *
            Xf := by ring
      _ = Xf - (ι (Polynomial.C (u * q ^ ((i : ℤ) - m))) / Xf) * Xf := by rw [hz]
      _ = Xf - ι (Polynomial.C (u * q ^ ((i : ℤ) - m))) := by
            rw [div_mul_cancel₀ _ hXf]
      _ = ι (Polynomial.X - Polynomial.C (u * q ^ ((i : ℤ) - m))) := by rw [map_sub]
  have hpoly_ne : (∏ i ∈ Finset.range j,
      (Polynomial.X - Polynomial.C (u * q ^ ((i : ℤ) - m)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have himg_ne : ι (∏ i ∈ Finset.range j,
      (Polynomial.X - Polynomial.C (u * q ^ ((i : ℤ) - m)))) ≠ 0 :=
    fun h => hpoly_ne (frac_inj_zero h)
  rw [← hprod] at himg_ne
  exact left_ne_zero_of_mul himg_ne

private theorem eval_qPoch_C {K : Type*} [Field K] (q : K) (p : Polynomial K) (a : K) (n : ℕ) :
    Polynomial.eval a (qPoch (Polynomial.C q) p n) = qPoch q (Polynomial.eval a p) n := by
  simp [qPoch, Polynomial.eval_prod]

private theorem map_qPoch_F {K : Type*} [Field K] (q : K) (p : Polynomial K) (n : ℕ) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (qPoch (Polynomial.C q) p n) =
      qPoch (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C q))
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) p) n := by
  simp [qPoch, map_prod, map_sub, map_mul, map_pow]

private theorem map_C_qPoch {K : Type*} [Field K] (q u : K) (n : ℕ) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (qPoch q u n)) =
      qPoch (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C q))
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C u)) n := by
  simp [qPoch, map_prod, map_sub, map_mul, map_pow]

private theorem baileyMatrix_eq {K : Type*} [Field K] (q a ρ₁ ρ₂ : K)
    (hq : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ j, qPoch q q j ≠ 0)
    (haq : ∀ j, qPoch q (a * q) j ≠ 0)
    (hd₁ : ∀ j, qPoch q (a * q / ρ₁) j ≠ 0)
    (hd₂ : ∀ j, qPoch q (a * q / ρ₂) j ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc k n,
        (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
          (a * q / (ρ₁ * ρ₂)) ^ r) /
          (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (1 / (qPoch q q (r - k) * qPoch q (a * q) (r + k))) =
      1 / (qPoch q q (n - k) * qPoch q (a * q) (n + k)) *
        ((qPoch q ρ₁ k * qPoch q ρ₂ k * (a * q / (ρ₁ * ρ₂)) ^ k) /
          (qPoch q (a * q / ρ₁) k * qPoch q (a * q / ρ₂) k)) := by
  let F := FractionRing (Polynomial K)
  let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
  let φ : K →+* F := ι.comp Polynomial.C
  have hmap_qPoch (p : Polynomial K) (j : ℕ) :
      ι (qPoch (Polynomial.C q) p j) = qPoch (ι (Polynomial.C q)) (ι p) j :=
    map_qPoch_F q p j
  have hmap_C_qPoch (u : K) (j : ℕ) :
      ι (Polynomial.C (qPoch q u j)) = qPoch (ι (Polynomial.C q)) (ι (Polynomial.C u)) j :=
    map_C_qPoch q u j
  let lhsPoly : Polynomial K :=
    ∑ r ∈ Finset.Icc k n,
      (Polynomial.C (qPoch q ρ₁ r * qPoch q ρ₂ r * (qPoch q q (n - r) * qPoch q q (r - k))⁻¹) *
        qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / (ρ₁ * ρ₂))) (n - r) *
        (Polynomial.X * Polynomial.C (q / (ρ₁ * ρ₂))) ^ r *
        qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (r + k + 1))) (n - r))
  let rhsPoly : Polynomial K :=
    Polynomial.C ((qPoch q q (n - k))⁻¹ * qPoch q ρ₁ k * qPoch q ρ₂ k) *
      (Polynomial.X * Polynomial.C (q / (ρ₁ * ρ₂))) ^ k *
      qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₁)) (n - k) *
      qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₂)) (n - k)
  let denPoly : Polynomial K :=
    qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C q) (n + k) *
      qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₁)) n *
      qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₂)) n
  have hι_q : ι (Polynomial.C q) ≠ 0 := fun h => hq (frac_inj_C_zero h)
  have hι_X : ι Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (frac_inj_zero h)
  have hι_ρ₁ : ι (Polynomial.C ρ₁) ≠ 0 := fun h => hρ₁ (frac_inj_C_zero h)
  have hι_ρ₂ : ι (Polynomial.C ρ₂) ≠ 0 := fun h => hρ₂ (frac_inj_C_zero h)
  have hι_qq : ∀ j, qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) j ≠ 0 := fun j => by
    rw [← hmap_C_qPoch]
    exact fun h => hqq j (frac_inj_C_zero h)
  have hι_aq : ∀ j, qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) j ≠ 0 := fun j => by
    rw [← map_mul, ← hmap_qPoch]
    exact fun h => poly_qPoch_X_mul_ne_zero q q j (frac_inj_zero h)
  have hd1_mul : ι (Polynomial.X * Polynomial.C (q / ρ₁)) =
      ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁) := by
    rw [map_mul]
    change ι Polynomial.X * φ (q / ρ₁) = ι Polynomial.X * φ q / φ ρ₁
    rw [map_div₀]; ring
  have hd2_mul : ι (Polynomial.X * Polynomial.C (q / ρ₂)) =
      ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂) := by
    rw [map_mul]
    change ι Polynomial.X * φ (q / ρ₂) = ι Polynomial.X * φ q / φ ρ₂
    rw [map_div₀]; ring
  have hres_mul : ι (Polynomial.X * Polynomial.C (q / (ρ₁ * ρ₂))) =
      ι Polynomial.X * ι (Polynomial.C q) / (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂)) := by
    rw [map_mul]
    change ι Polynomial.X * φ (q / (ρ₁ * ρ₂)) = ι Polynomial.X * φ q / (φ ρ₁ * φ ρ₂)
    rw [map_div₀, map_mul]; ring
  have hι_d1 : ∀ j,
      qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) j ≠ 0 :=
    fun j => by
      rw [← hd1_mul, ← hmap_qPoch]
      exact fun h => poly_qPoch_X_mul_ne_zero q (q / ρ₁) j (frac_inj_zero h)
  have hι_d2 : ∀ j,
      qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) j ≠ 0 :=
    fun j => by
      rw [← hd2_mul, ← hmap_qPoch]
      exact fun h => poly_qPoch_X_mul_ne_zero q (q / ρ₂) j (frac_inj_zero h)
  have hι_res : ∀ j,
      qPoch (ι (Polynomial.C q))
        (ι Polynomial.X * ι (Polynomial.C q) / (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂))) j ≠ 0 :=
    fun j => by
      rw [← hres_mul, ← hmap_qPoch]
      exact fun h => poly_qPoch_X_mul_ne_zero q (q / (ρ₁ * ρ₂)) j (frac_inj_zero h)
  have hι_res' : ∀ m j,
      qPoch (ι (Polynomial.C q))
        (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂) / (ι Polynomial.X * ι (Polynomial.C q) ^ m)) j ≠ 0 :=
    fun m j => by
      have hx : ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂) / (ι Polynomial.X * ι (Polynomial.C q) ^ m) =
          ι (Polynomial.C (ρ₁ * ρ₂)) / (ι Polynomial.X * ι (Polynomial.C q) ^ m) := by
        change φ ρ₁ * φ ρ₂ / (ι Polynomial.X * (ι (Polynomial.C q)) ^ m) =
          φ (ρ₁ * ρ₂) / (ι Polynomial.X * (ι (Polynomial.C q)) ^ m)
        rw [map_mul]
      rw [hx]
      exact poly_qPoch_X_div_ne_zero q (ρ₁ * ρ₂) hq (mul_ne_zero hρ₁ hρ₂) m j
  have hgen := baileyMatrix_eq_generic (ι (Polynomial.C q)) (ι Polynomial.X)
    (ι (Polynomial.C ρ₁)) (ι (Polynomial.C ρ₂))
    hι_q hι_X hι_ρ₁ hι_ρ₂ hι_qq hι_aq hι_d1 hι_d2 hι_res hι_res' hkn
  have h_poly_eq : lhsPoly = rhsPoly := by
    apply IsFractionRing.injective (Polynomial K) F
    have hden_eq : ι denPoly =
        qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C q)) (n + k) *
          qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q / ρ₁))) n *
          qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q / ρ₂))) n := by
      simp only [denPoly, map_mul, hmap_qPoch]
    have hmx : ι (Polynomial.X * Polynomial.C q) = ι Polynomial.X * ι (Polynomial.C q) :=
      map_mul _ _ _
    have hres_pow : ι Polynomial.X * ι (Polynomial.C (q / (ρ₁ * ρ₂))) =
        ι Polynomial.X * ι (Polynomial.C q) / (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂)) := by
      rw [← map_mul]; exact hres_mul
    have hlhs_ι : ι lhsPoly =
        (∑ r ∈ Finset.Icc k n,
          (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C ρ₁)) r *
            qPoch (ι (Polynomial.C q)) (ι (Polynomial.C ρ₂)) r *
            qPoch (ι (Polynomial.C q))
              (ι Polynomial.X * ι (Polynomial.C q) / (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂)))
              (n - r) *
            (ι Polynomial.X * ι (Polynomial.C q) /
              (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂))) ^ r) /
            (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - r) *
              qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) n *
              qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) n) *
            (1 / (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (r - k) *
              qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (r + k)))) *
          ι denPoly := by
      rw [Finset.sum_mul]
      simp only [lhsPoly, map_sum, map_mul, map_pow, hmap_qPoch]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : k ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
      have hden_aq : qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C q)) (n + k) =
          qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (r + k) *
            qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q ^ (r + k + 1)))) (n - r) := by
        have hadd : qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C q) (n + k) =
            qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C q) (r + k) *
              qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (r + k + 1))) (n - r) := by
          have hrk_add : r + k + (n - r) = n + k := by omega
          nth_rw 1 [← hrk_add]
          rw [qPoch_add]
          congr 2
          rw [← Polynomial.C_pow, mul_assoc, ← Polynomial.C_mul, pow_succ']
        rw [← hmap_qPoch, hadd, map_mul, hmap_qPoch, hmap_qPoch, map_mul]
      have hpow_den :
          qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) ^ (r + k + 1)) (n - r) =
            qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q ^ (r + k + 1)))) (n - r) := by
        rw [map_mul, Polynomial.C_pow, map_pow]
      have hinv_c :
          ι (Polynomial.C (qPoch q q (n - r) * qPoch q q (r - k))⁻¹) =
            (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - r) *
              qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (r - k))⁻¹ := by
        change φ (qPoch q q (n - r) * qPoch q q (r - k))⁻¹ = _
        rw [map_inv₀, map_mul]
        change (ι (Polynomial.C (qPoch q q (n - r))) * ι (Polynomial.C (qPoch q q (r - k))))⁻¹ = _
        rw [hmap_C_qPoch, hmap_C_qPoch]
      have h1 : qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - r) ≠ 0 := hι_qq _
      have h2 : qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (r - k) ≠ 0 := hι_qq _
      have h3 : qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (r + k) ≠ 0 := hι_aq _
      have h4 : qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) n ≠ 0 := hι_d1 _
      have h5 : qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) n ≠ 0 := hι_d2 _
      have hpow_inner : ι Polynomial.X * ι (Polynomial.C (q / (ρ₁ * ρ₂))) =
          ι (Polynomial.X * Polynomial.C (q / (ρ₁ * ρ₂))) := (map_mul _ _ _).symm
      rw [hden_eq, hden_aq, hpow_den, hd1_mul, hd2_mul, hpow_inner, hres_mul, hinv_c,
        hmap_C_qPoch, hmap_C_qPoch]
      let B₁ := qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - r)
      let B₂ := qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (r - k)
      let B₃ := qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (r + k)
      let B₄ := qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) n
      let B₅ := qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) n
      have h12 : (B₁ * B₂)⁻¹ = B₁⁻¹ * B₂⁻¹ := by rw [mul_inv]
      have hrhs_rew (X Y : F) :
          (X / (B₁ * B₄ * B₅)) * (1 / (B₂ * B₃)) * (B₃ * Y * B₄ * B₅) =
            X * Y * (B₁ * B₂)⁻¹ := by
        calc (X / (B₁ * B₄ * B₅)) * (1 / (B₂ * B₃)) * (B₃ * Y * B₄ * B₅)
            = X * Y * (B₁⁻¹ * B₂⁻¹) * (B₃ * B₃⁻¹) * (B₄ * B₄⁻¹) * (B₅ * B₅⁻¹) := by
                rw [div_eq_mul_inv, one_div, mul_inv, mul_inv, mul_inv]; ring
          _ = X * Y * (B₁ * B₂)⁻¹ := by
                rw [mul_inv_cancel₀ h3, mul_inv_cancel₀ h4, mul_inv_cancel₀ h5,
                  mul_one, mul_one, mul_one, ← h12]
      rw [hrhs_rew]
      ring
    have hrhs_ι : ι rhsPoly =
        (1 / (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - k) *
            qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (n + k)) *
          ((qPoch (ι (Polynomial.C q)) (ι (Polynomial.C ρ₁)) k *
              qPoch (ι (Polynomial.C q)) (ι (Polynomial.C ρ₂)) k *
              (ι Polynomial.X * ι (Polynomial.C q) /
                (ι (Polynomial.C ρ₁) * ι (Polynomial.C ρ₂))) ^ k) /
            (qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) k *
              qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) k))) *
          ι denPoly := by
      simp only [rhsPoly, map_mul, map_pow, hmap_qPoch]
      have hd1_split : qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q / ρ₁))) n =
          qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) k *
            qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₁))) (n - k) := by
        have hadd : qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₁)) n =
            qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₁)) k *
              qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₁)) (n - k) := by
          have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn
          nth_rw 1 [← hk_add]
          rw [qPoch_add]
          congr 2
          rw [← Polynomial.C_pow, mul_assoc, ← Polynomial.C_mul, div_mul_eq_mul_div, ← pow_succ']
        rw [← hmap_qPoch, hadd, map_mul, hmap_qPoch, hmap_qPoch, hd1_mul]
      have hd2_split : qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q / ρ₂))) n =
          qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) k *
            qPoch (ι (Polynomial.C q)) (ι (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₂))) (n - k) := by
        have hadd : qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₂)) n =
            qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q / ρ₂)) k *
              qPoch (Polynomial.C q) (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₂)) (n - k) := by
          have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn
          nth_rw 1 [← hk_add]
          rw [qPoch_add]
          congr 2
          rw [← Polynomial.C_pow, mul_assoc, ← Polynomial.C_mul, div_mul_eq_mul_div, ← pow_succ']
        rw [← hmap_qPoch, hadd, map_mul, hmap_qPoch, hmap_qPoch, hd2_mul]
      have hinv_c :
          ι (Polynomial.C (qPoch q q (n - k))⁻¹) =
            (qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - k))⁻¹ := by
        change φ (qPoch q q (n - k))⁻¹ = _
        rw [map_inv₀]
        change (ι (Polynomial.C (qPoch q q (n - k))))⁻¹ = _
        rw [hmap_C_qPoch]
      have hmx1 : ι Polynomial.X * ι (Polynomial.C (q ^ (k + 1) / ρ₁)) =
          ι (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₁)) := (map_mul _ _ _).symm
      have hmx2 : ι Polynomial.X * ι (Polynomial.C (q ^ (k + 1) / ρ₂)) =
          ι (Polynomial.X * Polynomial.C (q ^ (k + 1) / ρ₂)) := (map_mul _ _ _).symm
      have h1 : qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - k) ≠ 0 := hι_qq _
      have h2 : qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (n + k) ≠ 0 := hι_aq _
      have h3 : qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) k ≠ 0 := hι_d1 _
      have h4 : qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) k ≠ 0 := hι_d2 _
      rw [hden_eq, hmx1, hmx2, hd1_split, hd2_split, hres_pow, hinv_c,
        hmap_C_qPoch, hmap_C_qPoch, hmx]
      let P₁ := qPoch (ι (Polynomial.C q)) (ι (Polynomial.C q)) (n - k)
      let P₂ := qPoch (ι (Polynomial.C q)) (ι Polynomial.X * ι (Polynomial.C q)) (n + k)
      let D₁ := qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₁)) k
      let D₂ := qPoch (ι (Polynomial.C q))
          (ι Polynomial.X * ι (Polynomial.C q) / ι (Polynomial.C ρ₂)) k
      have hrhs_rew (A Q₁ Q₂ : F) :
          (1 / (P₁ * P₂)) * (A / (D₁ * D₂)) * (P₂ * (D₁ * Q₁) * (D₂ * Q₂)) =
            P₁⁻¹ * A * Q₁ * Q₂ := by
        calc (1 / (P₁ * P₂)) * (A / (D₁ * D₂)) * (P₂ * (D₁ * Q₁) * (D₂ * Q₂))
            = P₁⁻¹ * A * Q₁ * Q₂ * (P₂ * P₂⁻¹) * (D₁ * D₁⁻¹) * (D₂ * D₂⁻¹) := by
                rw [one_div, div_eq_mul_inv, mul_inv, mul_inv]; ring
          _ = P₁⁻¹ * A * Q₁ * Q₂ := by
                rw [mul_inv_cancel₀ h2, mul_inv_cancel₀ h3, mul_inv_cancel₀ h4,
                  mul_one, mul_one, mul_one]
      rw [hrhs_rew]
      ring
    rw [hlhs_ι, hrhs_ι, hgen]
  have hev := congrArg (Polynomial.eval a) h_poly_eq
  have hden_ev : Polynomial.eval a denPoly =
      qPoch q (a * q) (n + k) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n := by
    simp only [denPoly, Polynomial.eval_mul, eval_qPoch_C, Polynomial.eval_X, Polynomial.eval_C,
      mul_div_assoc']
  have hden_ne : Polynomial.eval a denPoly ≠ 0 := by
    rw [hden_ev]
    exact mul_ne_zero (mul_ne_zero (haq (n + k)) (hd₁ n)) (hd₂ n)
  have hlhs_ev : Polynomial.eval a lhsPoly =
      (∑ r ∈ Finset.Icc k n,
        (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
          (a * q / (ρ₁ * ρ₂)) ^ r) /
          (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (1 / (qPoch q q (r - k) * qPoch q (a * q) (r + k)))) *
        Polynomial.eval a denPoly := by
    rw [Finset.sum_mul]
    simp only [lhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, eval_qPoch_C, hden_ev]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
    have haq_split : qPoch q (a * q) (n + k) =
        qPoch q (a * q) (r + k) * qPoch q (a * q ^ (r + k + 1)) (n - r) := by
      have hrk_add : r + k + (n - r) = n + k := by omega
      nth_rw 1 [← hrk_add]
      rw [qPoch_add]
      congr 2
      rw [pow_succ', mul_assoc]
    have h1 : qPoch q q (n - r) ≠ 0 := hqq _
    have h2 : qPoch q q (r - k) ≠ 0 := hqq _
    have h3 : qPoch q (a * q) (r + k) ≠ 0 := haq _
    have h4 : qPoch q (a * q / ρ₁) n ≠ 0 := hd₁ _
    have h5 : qPoch q (a * q / ρ₂) n ≠ 0 := hd₂ _
    rw [haq_split]
    have hpow_eq : a * (q / (ρ₁ * ρ₂)) = a * q / (ρ₁ * ρ₂) := by ring
    rw [hpow_eq]
    field_simp [h1, h2, h3, h4, h5]
  have hrhs_ev : Polynomial.eval a rhsPoly =
      (1 / (qPoch q q (n - k) * qPoch q (a * q) (n + k)) *
        ((qPoch q ρ₁ k * qPoch q ρ₂ k * (a * q / (ρ₁ * ρ₂)) ^ k) /
          (qPoch q (a * q / ρ₁) k * qPoch q (a * q / ρ₂) k))) *
        Polynomial.eval a denPoly := by
    simp only [rhsPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, eval_qPoch_C, hden_ev]
    have hd1_split : qPoch q (a * q / ρ₁) n =
        qPoch q (a * q / ρ₁) k * qPoch q (a * q ^ (k + 1) / ρ₁) (n - k) := by
      have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn
      nth_rw 1 [← hk_add]
      rw [qPoch_add]
      congr 2
      rw [pow_succ', div_mul_eq_mul_div, mul_assoc]
    have hd2_split : qPoch q (a * q / ρ₂) n =
        qPoch q (a * q / ρ₂) k * qPoch q (a * q ^ (k + 1) / ρ₂) (n - k) := by
      have hk_add : k + (n - k) = n := Nat.add_sub_of_le hkn
      nth_rw 1 [← hk_add]
      rw [qPoch_add]
      congr 2
      rw [pow_succ', div_mul_eq_mul_div, mul_assoc]
    have h1 : qPoch q q (n - k) ≠ 0 := hqq _
    have h2 : qPoch q (a * q) (n + k) ≠ 0 := haq _
    have h3 : qPoch q (a * q / ρ₁) k ≠ 0 := hd₁ _
    have h4 : qPoch q (a * q / ρ₂) k ≠ 0 := hd₂ _
    rw [hd1_split, hd2_split]
    have hpow_eq : a * (q / (ρ₁ * ρ₂)) = a * q / (ρ₁ * ρ₂) := by ring
    rw [hpow_eq]
    field_simp [h1, h2, h3, h4]
  rw [hlhs_ev, hrhs_ev] at hev
  exact mul_right_cancel₀ hden_ne hev

private theorem bounded_conjugate_bailey {K : Type*} [Field K] (q a ρ₁ ρ₂ : K)
    (hq : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ j, qPoch q q j ≠ 0) (haq : ∀ j, qPoch q (a * q) j ≠ 0)
    (hd₁ : ∀ j, qPoch q (a * q / ρ₁) j ≠ 0) (hd₂ : ∀ j, qPoch q (a * q / ρ₂) j ≠ 0)
    (N : ℕ) (γ δ : ℕ → K) (hcb : IsBoundedConjugateBaileyPair q a N γ δ) :
    IsBoundedConjugateBaileyPair q a N
      (conjBaileyGammaBounded q a ρ₁ ρ₂ N γ) (conjBaileyDelta q a ρ₁ ρ₂ δ) := by
  refine ⟨fun r hr => ?_, fun n => ?_⟩
  · simp [conjBaileyGammaBounded, Finset.Ico_eq_empty_of_le hr]
  · simp only [conjBaileyGammaBounded, conjBaileyDelta, hcb.2 n]
    let M : ℕ → ℕ → K := fun k r =>
      (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (k - r) *
        (a * q / (ρ₁ * ρ₂)) ^ r) /
        (qPoch q q (k - r) * qPoch q (a * q / ρ₁) k * qPoch q (a * q / ρ₂) k)
    let B : ℕ → ℕ → K := fun r n => 1 / (qPoch q q (r - n) * qPoch q (a * q) (r + n))
    have hL :
        ∑ r ∈ Finset.Ico n N, (∑ k ∈ Finset.Ico r N, M k r * γ k) /
            (qPoch q q (r - n) * qPoch q (a * q) (r + n)) =
          ∑ r ∈ Finset.Ico n N, ∑ k ∈ Finset.Ico n N,
            if r ≤ k then M k r * B r n * γ k else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r < N := (Finset.mem_Ico.mp hr).2
      have hnr : n ≤ r := (Finset.mem_Ico.mp hr).1
      calc (∑ k ∈ Finset.Ico r N, M k r * γ k) /
              (qPoch q q (r - n) * qPoch q (a * q) (r + n))
          = ∑ k ∈ Finset.Ico r N, M k r * B r n * γ k := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [B]; ring
        _ = ∑ k ∈ Finset.Ico n N, if r ≤ k then M k r * B r n * γ k else 0 := by
              rw [← Finset.sum_filter]
              congr 1
              ext k
              simp only [Finset.mem_filter, Finset.mem_Ico]
              omega
    rw [hL, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    have h_filt :
        ∑ r ∈ Finset.Ico n N, (if r ≤ k then M k r * B r n * γ k else 0) =
          (∑ r ∈ Finset.Icc n k, M k r * B r n) * γ k := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      have hkN : k < N := (Finset.mem_Ico.mp hk).2
      omega
    rw [h_filt, baileyMatrix_eq q a ρ₁ ρ₂ hq hρ₁ hρ₂ hqq haq hd₁ hd₂ hnk]
    ring

private theorem ordinary_bailey_lemma {K : Type*} [Field K] (q a ρ₁ ρ₂ : K)
    (hq : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ j, qPoch q q j ≠ 0) (haq : ∀ j, qPoch q (a * q) j ≠ 0)
    (hd₁ : ∀ j, qPoch q (a * q / ρ₁) j ≠ 0) (hd₂ : ∀ j, qPoch q (a * q / ρ₂) j ≠ 0)
    (α β : ℕ → K) (hb : IsBaileyPair q a α β) :
    IsBaileyPair q a (baileyAlpha q a ρ₁ ρ₂ α) (baileyBeta q a ρ₁ ρ₂ β) := by
  intro n
  simp only [baileyBeta, baileyAlpha]
  let M : ℕ → ℕ → K := fun n r =>
    (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
      (a * q / (ρ₁ * ρ₂)) ^ r) /
      (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n)
  let B : ℕ → ℕ → K := fun r k => 1 / (qPoch q q (r - k) * qPoch q (a * q) (r + k))
  have h1 :
      ∑ r ∈ Finset.range (n + 1),
          (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
            (a * q / (ρ₁ * ρ₂)) ^ r) /
            (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
            β r =
        ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          if k ≤ r then M n r * B r k * α k else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hb r, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun k => k ≤ r) = Finset.range (r + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M, B]; ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilt :
      ∑ r ∈ Finset.range (n + 1), (if k ≤ r then M n r * B r k * α k else 0) =
        (∑ r ∈ Finset.Icc k n, M n r * B r k) * α k := by
    rw [← Finset.sum_filter, Finset.sum_mul]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilt, baileyMatrix_eq q a ρ₁ ρ₂ hq hρ₁ hρ₂ hqq haq hd₁ hd₂ hkn]
  ring

private theorem bailey_transform_duality {K : Type*} [Field K] (q a ρ₁ ρ₂ : K)
    (N : ℕ) (α β γ δ : ℕ → K)
    (hb' : IsBaileyPair q a (baileyAlpha q a ρ₁ ρ₂ α) (baileyBeta q a ρ₁ ρ₂ β))
    (hcb : IsBoundedConjugateBaileyPair q a N γ δ) :
    (∑ n ∈ Finset.range N, α n * conjBaileyDelta q a ρ₁ ρ₂ δ n =
        ∑ n ∈ Finset.range N, baileyAlpha q a ρ₁ ρ₂ α n * δ n) ∧
    (∑ n ∈ Finset.range N, baileyAlpha q a ρ₁ ρ₂ α n * δ n =
        ∑ n ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β n * γ n) ∧
    (∑ n ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β n * γ n =
        ∑ n ∈ Finset.range N, β n * conjBaileyGammaBounded q a ρ₁ ρ₂ N γ n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp only [conjBaileyDelta, baileyAlpha]
    ring
  · have h1 :
        ∑ n ∈ Finset.range N, baileyAlpha q a ρ₁ ρ₂ α n * δ n =
          ∑ n ∈ Finset.range N, ∑ r ∈ Finset.range N,
            if n ≤ r then
              baileyAlpha q a ρ₁ ρ₂ α n / (qPoch q q (r - n) * qPoch q (a * q) (r + n)) * γ r
            else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hcb.2 n, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun r => n ≤ r) = Finset.Ico n N := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r < N := Finset.mem_range.mp hr
    rw [← Finset.sum_filter, hb' r, Finset.sum_mul]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · let M : ℕ → ℕ → K := fun r k =>
      (qPoch q ρ₁ k * qPoch q ρ₂ k * qPoch q (a * q / (ρ₁ * ρ₂)) (r - k) *
        (a * q / (ρ₁ * ρ₂)) ^ k) /
        (qPoch q q (r - k) * qPoch q (a * q / ρ₁) r * qPoch q (a * q / ρ₂) r)
    have h1 :
        ∑ r ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β r * γ r =
          ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range N,
            if k ≤ r then M r k * β k * γ r else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r < N := Finset.mem_range.mp hr
      simp only [baileyBeta, Finset.sum_mul]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun k => k ≤ r) = Finset.range (r + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun r => k ≤ r) = Finset.Ico k N := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, conjBaileyGammaBounded, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [M]
    ring

end Algebraic

section Analytic

private theorem qPoch_q_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (k : ℕ) : qPoch q q k ≠ 0 := by
  rw [qPoch]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  apply sub_ne_zero.mpr
  intro h
  have hn : ‖(1 : ℂ)‖ = ‖q * q ^ i‖ := congrArg norm h
  have hlt : ‖q * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hpow : ‖q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
    calc ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg q)
      _ = ‖q‖ := mul_one _
      _ < 1 := hq1
  rw [norm_one] at hn
  linarith

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ i ∈ Finset.range k, r ^ i) * (1 - r) = 1 - r ^ k := by
    linarith [geom_sum_mul r k]
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [inv_eq_one_div, le_div_iff₀ h1r, hmul]
  linarith

private theorem qPoch_norm_le {q : ℂ} (hq1 : ‖q‖ < 1) (x : ℂ) (k : ℕ) :
    ‖qPoch q x k‖ ≤ Real.exp (‖x‖ / (1 - ‖q‖)) := by
  rw [qPoch, norm_prod]
  have hstep : ∀ i ∈ Finset.range k, ‖1 - x * q ^ i‖ ≤ Real.exp (‖x‖ * ‖q‖ ^ i) := by
    intro i _
    calc ‖1 - x * q ^ i‖
        ≤ ‖(1 : ℂ)‖ + ‖x * q ^ i‖ := norm_sub_le 1 (x * q ^ i)
      _ = ‖x‖ * ‖q‖ ^ i + 1 := by rw [norm_one, norm_mul, norm_pow]; ring
      _ ≤ Real.exp (‖x‖ * ‖q‖ ^ i) := Real.add_one_le_exp _
  calc ∏ i ∈ Finset.range k, ‖1 - x * q ^ i‖
      ≤ ∏ i ∈ Finset.range k, Real.exp (‖x‖ * ‖q‖ ^ i) :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) hstep
    _ = Real.exp (∑ i ∈ Finset.range k, ‖x‖ * ‖q‖ ^ i) := by
          rw [← Real.exp_sum]
    _ ≤ Real.exp (‖x‖ / (1 - ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (geom_sum_le_inv_one_sub (norm_nonneg q) hq1 k) (norm_nonneg x)

private theorem qPoch_norm_ge {q : ℂ} (hq1 : ‖q‖ < 1) (x : ℂ) (hx : ∀ k, qPoch q x k ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ ‖qPoch q x k‖ := by
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖x‖ + 1))) hq1
  have hsmall : ∀ i ≥ K₀, ‖x‖ * ‖q‖ ^ i ≤ 1 / 2 := fun i hi => by
    have hqi : ‖q‖ ^ i ≤ ‖q‖ ^ K₀ := pow_le_pow_of_le_one (norm_nonneg q) hq1.le hi
    have hlt : ‖q‖ ^ i < 1 / (2 * (‖x‖ + 1)) := lt_of_le_of_lt hqi hK₀
    have hpos : 0 < 2 * (‖x‖ + 1) := by positivity
    have h2 : (2 * (‖x‖ + 1)) * ‖q‖ ^ i < 1 := (lt_div_iff₀' hpos).mp hlt
    nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg q) i]
  have htail_lb : ∀ k ≥ K₀,
      Real.exp (-(2 * ‖x‖ / (1 - ‖q‖))) ≤ ‖∏ i ∈ Finset.Ico K₀ k, (1 - x * q ^ i)‖ := by
    intro k hk
    have hinv_ub : ∀ i ∈ Finset.Ico K₀ k,
        (‖1 - x * q ^ i‖)⁻¹ ≤ Real.exp (2 * ‖x‖ * ‖q‖ ^ i) := by
      intro i hi
      have hiK : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
      set t := ‖x‖ * ‖q‖ ^ i
      have ht0 : 0 ≤ t := mul_nonneg (norm_nonneg x) (pow_nonneg (norm_nonneg q) i)
      have ht2 : t ≤ 1 / 2 := hsmall i hiK
      have h1mt : 1 - t ≤ ‖1 - x * q ^ i‖ := by
        have htr := norm_sub_norm_le (1 : ℂ) (x * q ^ i)
        rw [norm_one, norm_mul, norm_pow] at htr
        linarith
      have h1mt_pos : 0 < 1 - t := by linarith
      have hinv1 : (‖1 - x * q ^ i‖)⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ h1mt_pos h1mt
      have hinv2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        rw [inv_eq_one_div, div_le_iff₀ h1mt_pos]
        nlinarith
      have hinv3 : 1 + 2 * t ≤ Real.exp (2 * t) := by
        have he := Real.add_one_le_exp (2 * t)
        linarith
      calc (‖1 - x * q ^ i‖)⁻¹ ≤ (1 - t)⁻¹ := hinv1
        _ ≤ 1 + 2 * t := hinv2
        _ ≤ Real.exp (2 * t) := hinv3
        _ = Real.exp (2 * ‖x‖ * ‖q‖ ^ i) := by simp only [t]; ring_nf
    have hprod_inv_ub :
        (‖∏ i ∈ Finset.Ico K₀ k, (1 - x * q ^ i)‖)⁻¹ ≤ Real.exp (2 * ‖x‖ / (1 - ‖q‖)) := by
      rw [norm_prod, ← Finset.prod_inv_distrib]
      have hpos : ∀ i ∈ Finset.Ico K₀ k, 0 ≤ (‖1 - x * q ^ i‖)⁻¹ := fun _ _ =>
        inv_nonneg.mpr (norm_nonneg _)
      calc ∏ i ∈ Finset.Ico K₀ k, (‖1 - x * q ^ i‖)⁻¹
          ≤ ∏ i ∈ Finset.Ico K₀ k, Real.exp (2 * ‖x‖ * ‖q‖ ^ i) :=
              Finset.prod_le_prod hpos hinv_ub
        _ = Real.exp (∑ i ∈ Finset.Ico K₀ k, 2 * ‖x‖ * ‖q‖ ^ i) := by rw [← Real.exp_sum]
        _ ≤ Real.exp (2 * ‖x‖ / (1 - ‖q‖)) := by
              apply Real.exp_le_exp.mpr
              have hle_range : ∑ i ∈ Finset.Ico K₀ k, 2 * ‖x‖ * ‖q‖ ^ i ≤
                  ∑ i ∈ Finset.range k, 2 * ‖x‖ * ‖q‖ ^ i := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
                · intro i _ _; positivity
              calc ∑ i ∈ Finset.Ico K₀ k, 2 * ‖x‖ * ‖q‖ ^ i
                  ≤ ∑ i ∈ Finset.range k, 2 * ‖x‖ * ‖q‖ ^ i := hle_range
                _ = (2 * ‖x‖) * ∑ i ∈ Finset.range k, ‖q‖ ^ i := by
                      rw [← Finset.mul_sum]
                _ ≤ (2 * ‖x‖) * (1 - ‖q‖)⁻¹ :=
                      mul_le_mul_of_nonneg_left
                        (geom_sum_le_inv_one_sub (norm_nonneg q) hq1 k) (by positivity)
                _ = 2 * ‖x‖ / (1 - ‖q‖) := (div_eq_mul_inv _ _).symm
    have hprod_pos : 0 < ‖∏ i ∈ Finset.Ico K₀ k, (1 - x * q ^ i)‖ := by
      rw [norm_pos_iff]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hiK : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
      intro hz
      have hnt := hsmall i hiK
      have htr := norm_sub_norm_le (1 : ℂ) (x * q ^ i)
      rw [hz, norm_zero, norm_one, norm_mul, norm_pow] at htr
      linarith
    rw [Real.exp_neg]
    exact (inv_anti₀ (inv_pos.mpr hprod_pos) hprod_inv_ub).trans_eq (inv_inv _)
  let S := (Finset.range (K₀ + 1)).image (fun j => ‖qPoch q x j‖)
  have hS_ne : S.Nonempty := ⟨‖qPoch q x 0‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let m₀ := S.min' hS_ne
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact norm_pos_iff.mpr (hx j)
  refine ⟨m₀ * Real.exp (-(2 * ‖x‖ / (1 - ‖q‖))), mul_pos hm₀_pos (Real.exp_pos _), fun k => ?_⟩
  by_cases hk : k ≤ K₀
  · have hm_le : m₀ ≤ ‖qPoch q x k‖ :=
      Finset.min'_le S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hexp_le : Real.exp (-(2 * ‖x‖ / (1 - ‖q‖))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1q : 0 ≤ 1 - ‖q‖ := by linarith
      exact neg_nonpos.mpr (div_nonneg (by positivity) h1q)
    calc m₀ * Real.exp (-(2 * ‖x‖ / (1 - ‖q‖)))
        ≤ m₀ * 1 := mul_le_mul_of_nonneg_left hexp_le hm₀_pos.le
      _ = m₀ := mul_one _
      _ ≤ ‖qPoch q x k‖ := hm_le
  · have hK_le : K₀ ≤ k := by omega
    have hm_le : m₀ ≤ ‖qPoch q x K₀‖ :=
      Finset.min'_le S _ (Finset.mem_image.mpr ⟨K₀, Finset.mem_range.mpr (by omega), rfl⟩)
    have hsplit : qPoch q x k = qPoch q x K₀ * ∏ i ∈ Finset.Ico K₀ k, (1 - x * q ^ i) := by
      simp only [qPoch]
      rw [← Finset.prod_range_mul_prod_Ico _ hK_le]
    rw [hsplit, norm_mul]
    exact mul_le_mul hm_le (htail_lb k hK_le) (Real.exp_pos _).le (norm_nonneg _)

private theorem summable_gamma_of_conjugate_bailey {q a : ℂ} (hq1 : ‖q‖ < 1)
    (haq : ∀ k, qPoch q (a * q) k ≠ 0) (γ δ : ℕ → ℂ) (hcb : IsConjugateBaileyPair q a γ δ) :
    Summable (fun k => ‖γ k‖) := by
  have h0 := (hcb 0).summable
  simp only [Nat.zero_add, Nat.mul_zero] at h0
  let M : ℝ := Real.exp (‖q‖ / (1 - ‖q‖)) * Real.exp (‖a * q‖ / (1 - ‖q‖))
  have hbound : ∀ k : ℕ, ‖γ k‖ ≤ M * ‖γ k / (qPoch q q k * qPoch q (a * q) k)‖ := by
    intro k
    have hqqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq1 k
    have haqk : qPoch q (a * q) k ≠ 0 := haq k
    have hmul : γ k = (qPoch q q k * qPoch q (a * q) k) *
        (γ k / (qPoch q q k * qPoch q (a * q) k)) := by
      field_simp [hqqk, haqk]
    have hle : ‖qPoch q q k * qPoch q (a * q) k‖ ≤ M := by
      rw [norm_mul]
      exact mul_le_mul (qPoch_norm_le hq1 q k) (qPoch_norm_le hq1 (a * q) k)
        (norm_nonneg _) (Real.exp_pos _).le
    calc ‖γ k‖
        = ‖(qPoch q q k * qPoch q (a * q) k) * (γ k / (qPoch q q k * qPoch q (a * q) k))‖ := by
            rw [← hmul]
      _ = ‖qPoch q q k * qPoch q (a * q) k‖ * ‖γ k / (qPoch q q k * qPoch q (a * q) k)‖ :=
            norm_mul _ _
      _ ≤ M * ‖γ k / (qPoch q q k * qPoch q (a * q) k)‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (h0.norm.mul_left M)

private theorem analytic_conjugate_bailey (q a ρ₁ ρ₂ : ℂ) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (habs : ‖a * q / (ρ₁ * ρ₂)‖ < 1)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    (hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
    (hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
    (γ δ : ℕ → ℂ) (hcb : IsConjugateBaileyPair q a γ δ) :
    (∀ n : ℕ, Summable (fun k : ℕ =>
      (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) k *
        (a * q / (ρ₁ * ρ₂)) ^ n) /
        (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) *
        γ (n + k))) ∧
    IsConjugateBaileyPair q a
      (conjBaileyGamma q a ρ₁ ρ₂ γ) (conjBaileyDelta q a ρ₁ ρ₂ δ) := by
  have hqq : ∀ k, qPoch q q k ≠ 0 := qPoch_q_ne_zero hq1
  have hγ_norm : Summable (fun k => ‖γ k‖) :=
    summable_gamma_of_conjugate_bailey hq1 haq γ δ hcb
  obtain ⟨c_q, hc_q_pos, hc_q⟩ := qPoch_norm_ge hq1 q hqq
  obtain ⟨c_aq, hc_aq_pos, hc_aq⟩ := qPoch_norm_ge hq1 (a * q) haq
  obtain ⟨c_d1, hc_d1_pos, hc_d1⟩ := qPoch_norm_ge hq1 (a * q / ρ₁) hd₁
  obtain ⟨c_d2, hc_d2_pos, hc_d2⟩ := qPoch_norm_ge hq1 (a * q / ρ₂) hd₂
  let M₁ := Real.exp (‖ρ₁‖ / (1 - ‖q‖))
  let M₂ := Real.exp (‖ρ₂‖ / (1 - ‖q‖))
  let M_res := Real.exp (‖a * q / (ρ₁ * ρ₂)‖ / (1 - ‖q‖))
  have hG_sum : ∀ n : ℕ, Summable (fun k : ℕ =>
      (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) k *
        (a * q / (ρ₁ * ρ₂)) ^ n) /
        (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) *
        γ (n + k)) := by
    intro n
    let Cn : ℝ := (M₁ * M₂ * M_res * ‖a * q / (ρ₁ * ρ₂)‖ ^ n) / (c_q * c_d1 * c_d2)
    have hγn : Summable (fun k => Cn * ‖γ (n + k)‖) := by
      simpa only [Nat.add_comm n] using ((summable_nat_add_iff n).mpr hγ_norm).mul_left Cn
    refine hγn.of_norm_bounded fun k => ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    have hnum : ‖qPoch q ρ₁ n‖ * ‖qPoch q ρ₂ n‖ * ‖qPoch q (a * q / (ρ₁ * ρ₂)) k‖ *
        ‖a * q / (ρ₁ * ρ₂)‖ ^ n ≤ M₁ * M₂ * M_res * ‖a * q / (ρ₁ * ρ₂)‖ ^ n := by
      gcongr
      · exact qPoch_norm_le hq1 ρ₁ n
      · exact qPoch_norm_le hq1 ρ₂ n
      · exact qPoch_norm_le hq1 (a * q / (ρ₁ * ρ₂)) k
    have hden_pos : 0 < c_q * c_d1 * c_d2 := by positivity
    have hden : c_q * c_d1 * c_d2 ≤
        ‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + k)‖ * ‖qPoch q (a * q / ρ₂) (n + k)‖ := by
      gcongr
      · exact hc_q k
      · exact hc_d1 (n + k)
      · exact hc_d2 (n + k)
    have hdiv : ‖qPoch q ρ₁ n‖ * ‖qPoch q ρ₂ n‖ * ‖qPoch q (a * q / (ρ₁ * ρ₂)) k‖ *
        ‖a * q / (ρ₁ * ρ₂)‖ ^ n /
        (‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + k)‖ * ‖qPoch q (a * q / ρ₂) (n + k)‖) ≤ Cn :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  refine ⟨hG_sum, fun n => ?_⟩
  let r : ℝ := ‖a * q / (ρ₁ * ρ₂)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  let CG : ℝ := (M₁ * M₂ * M_res * r ^ n) / (c_q * c_d1 * c_d2 * c_q * c_aq)
  have hCG0 : 0 ≤ CG := by positivity
  let G : ℕ → ℕ → ℂ := fun j t =>
    ((qPoch q ρ₁ (n + j) * qPoch q ρ₂ (n + j) * qPoch q (a * q / (ρ₁ * ρ₂)) t *
        (a * q / (ρ₁ * ρ₂)) ^ (n + j)) /
        (qPoch q q t * qPoch q (a * q / ρ₁) (n + j + t) * qPoch q (a * q / ρ₂) (n + j + t)) *
      γ (n + j + t)) /
      (qPoch q q j * qPoch q (a * q) (2 * n + j))
  have hG_bound : ∀ j t : ℕ, ‖G j t‖ ≤ CG * r ^ j * ‖γ (n + (j + t))‖ := by
    intro j t
    have hr_eq : ‖a‖ * ‖q‖ / (‖ρ₁‖ * ‖ρ₂‖) = r := by simp only [r, norm_div, norm_mul]
    simp only [G, norm_div, norm_mul, norm_pow, hr_eq]
    have hnum : ‖qPoch q ρ₁ (n + j)‖ * ‖qPoch q ρ₂ (n + j)‖ *
        ‖qPoch q (a * q / (ρ₁ * ρ₂)) t‖ * r ^ (n + j) ≤ M₁ * M₂ * M_res * r ^ n * r ^ j := by
      rw [pow_add]
      calc ‖qPoch q ρ₁ (n + j)‖ * ‖qPoch q ρ₂ (n + j)‖ *
              ‖qPoch q (a * q / (ρ₁ * ρ₂)) t‖ * (r ^ n * r ^ j)
          ≤ (M₁ * M₂ * M_res) * (r ^ n * r ^ j) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              gcongr
              · exact qPoch_norm_le hq1 ρ₁ (n + j)
              · exact qPoch_norm_le hq1 ρ₂ (n + j)
              · exact qPoch_norm_le hq1 (a * q / (ρ₁ * ρ₂)) t
        _ = M₁ * M₂ * M_res * r ^ n * r ^ j := by ring
    have hden_pos : 0 < c_q * c_d1 * c_d2 * c_q * c_aq := by positivity
    have hden : c_q * c_d1 * c_d2 * c_q * c_aq ≤
        ‖qPoch q q t‖ * ‖qPoch q (a * q / ρ₁) (n + j + t)‖ *
          ‖qPoch q (a * q / ρ₂) (n + j + t)‖ * (‖qPoch q q j‖ * ‖qPoch q (a * q) (2 * n + j)‖) := by
      have h1 : c_q * c_d1 * c_d2 ≤
          ‖qPoch q q t‖ * ‖qPoch q (a * q / ρ₁) (n + j + t)‖ *
            ‖qPoch q (a * q / ρ₂) (n + j + t)‖ := by
        gcongr
        · exact hc_q t
        · exact hc_d1 (n + j + t)
        · exact hc_d2 (n + j + t)
      have h2 : c_q * c_aq ≤ ‖qPoch q q j‖ * ‖qPoch q (a * q) (2 * n + j)‖ := by
        gcongr
        · exact hc_q j
        · exact hc_aq (2 * n + j)
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    rw [div_mul_eq_mul_div, div_div]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hnum (norm_nonneg _)) hden_pos hden).trans_eq
      (by simp only [CG, show n + j + t = n + (j + t) by omega]; ring)
  have hγn_sum : Summable (fun m => ‖γ (n + m)‖) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hγ_norm
  let Sγ := ∑' m : ℕ, ‖γ (n + m)‖
  have hG_prod_norm : Summable (fun p : ℕ × ℕ => ‖G p.1 p.2‖) := by
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := CG * (1 - r)⁻¹ * Sγ) fun s => ?_
    let M : ℕ := s.sup (fun p => p.1 + p.2) + 1
    have hs_sub : s ⊆ Finset.range M ×ˢ Finset.range M := fun p hp => by
      have hle : p.1 + p.2 < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    calc ∑ p ∈ s, ‖G p.1 p.2‖
        ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, ‖G p.1 p.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => norm_nonneg _
      _ = ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M, ‖G j t‖ :=
            Finset.sum_product (Finset.range M) (Finset.range M) (fun p : ℕ × ℕ => ‖G p.1 p.2‖)
      _ ≤ ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M, CG * r ^ j * ‖γ (n + (j + t))‖ :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => hG_bound j t
      _ = ∑ j ∈ Finset.range M, CG * r ^ j * ∑ t ∈ Finset.range M, ‖γ (n + (j + t))‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range M, CG * r ^ j * Sγ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub_t : ∑ t ∈ Finset.range M, ‖γ (n + (j + t))‖ =
                ∑ m ∈ Finset.Ico j (j + M), ‖γ (n + m)‖ := by
              rw [Finset.sum_Ico_eq_sum_range]
              have hm : j + M - j = M := by omega
              rw [hm]
            rw [hsub_t]
            exact hγn_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      _ = CG * (∑ j ∈ Finset.range M, r ^ j) * Sγ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ CG * (1 - r)⁻¹ * Sγ := by
            have hSγ0 : 0 ≤ Sγ := tsum_nonneg fun _ => norm_nonneg _
            gcongr
            exact geom_sum_le_inv_one_sub hr0 habs M
  have hG_prod : Summable (fun p : ℕ × ℕ => G p.1 p.2) := hG_prod_norm.of_norm
  have hrow_sum : ∀ j : ℕ,
      ∑' t : ℕ, G j t =
        conjBaileyGamma q a ρ₁ ρ₂ γ (n + j) / (qPoch q q j * qPoch q (a * q) (2 * n + j)) := by
    intro j
    simp only [G, conjBaileyGamma, ← tsum_div_const, Nat.add_assoc]
  have houter_sum : Summable (fun j : ℕ => ∑' t : ℕ, G j t) := by
    refine ((summable_geometric_of_lt_one hr0 habs).mul_left (CG * Sγ)).of_norm_bounded fun j => ?_
    have hγ_tail : Summable (fun t => CG * r ^ j * ‖γ (n + (j + t))‖) :=
      (hγn_sum.comp_injective (add_right_injective j)).mul_left (CG * r ^ j)
    have hGjt_norm : Summable (fun t => ‖G j t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hG_bound j) hγ_tail
    have hnorm_t : ‖∑' t : ℕ, G j t‖ ≤ ∑' t : ℕ, ‖G j t‖ := norm_tsum_le_tsum_norm hGjt_norm
    have htsum_bound : ∑' t : ℕ, ‖G j t‖ ≤ CG * r ^ j * Sγ := by
      calc ∑' t : ℕ, ‖G j t‖
          ≤ ∑' t : ℕ, CG * r ^ j * ‖γ (n + (j + t))‖ :=
              hGjt_norm.tsum_le_tsum (hG_bound j) hγ_tail
        _ = CG * r ^ j * ∑' t : ℕ, ‖γ (n + (j + t))‖ := tsum_mul_left
        _ ≤ CG * r ^ j * Sγ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun M => ?_
              have hsub_t : ∑ t ∈ Finset.range M, ‖γ (n + (j + t))‖ =
                  ∑ m ∈ Finset.Ico j (j + M), ‖γ (n + m)‖ := by
                rw [Finset.sum_Ico_eq_sum_range]
                have hm : j + M - j = M := by omega
                rw [hm]
              rw [hsub_t]
              exact hγn_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    calc ‖∑' t : ℕ, G j t‖ ≤ ∑' t : ℕ, ‖G j t‖ := hnorm_t
      _ ≤ CG * r ^ j * Sγ := htsum_bound
      _ = CG * Sγ * r ^ j := by ring
  let e : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨m, j⟩ => (j.1, m - j.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨m, ⟨j, hj⟩⟩ => by
        have h1 : j + (m - j) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)
        have hfin : ∀ {a b : ℕ} (hab : a = b) (x : Fin (a + 1)) (y : Fin (b + 1)),
            x.1 = y.1 → HEq x y := fun hab => by subst hab; intro x y h; exact heq_of_eq (Fin.ext h)
        exact Sigma.ext h1 (hfin h1 _ _ rfl)
      right_inv := fun ⟨j, t⟩ => by simp }
  have hGe_sum : Summable (fun s : Σ m : ℕ, Fin (m + 1) => G (e s).1 (e s).2) :=
    (e.summable_iff).mpr hG_prod
  have hsigma :
      ∑' p : ℕ × ℕ, G p.1 p.2 =
        ∑' m : ℕ, ∑ j : Fin (m + 1), G j.1 (m - j.1) := by
    rw [← e.tsum_eq (fun p => G p.1 p.2), hGe_sum.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    refine tsum_congr fun m => ?_
    exact tsum_fintype _
  have hdiag : ∀ m : ℕ,
      ∑ j : Fin (m + 1), G j.1 (m - j.1) =
        ((qPoch q ρ₁ n * qPoch q ρ₂ n * (a * q / (ρ₁ * ρ₂)) ^ n) /
          (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n)) *
          (γ (n + m) / (qPoch q q m * qPoch q (a * q) (2 * n + m))) := by
    intro m
    rw [Fin.sum_univ_eq_sum_range (fun j => G j (m - j))]
    have hre :
        ∑ j ∈ Finset.range (m + 1), G j (m - j) =
          (∑ r ∈ Finset.Icc n (n + m),
            (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n + m - r) *
              (a * q / (ρ₁ * ρ₂)) ^ r) /
              (qPoch q q (n + m - r) * qPoch q (a * q / ρ₁) (n + m) *
                qPoch q (a * q / ρ₂) (n + m)) *
              (1 / (qPoch q q (r - n) * qPoch q (a * q) (r + n)))) * γ (n + m) := by
      have hIcc : Finset.Icc n (n + m) = Finset.Ico n (n + m + 1) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      have hm1 : n + m + 1 - n = m + 1 := by omega
      rw [hm1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : n + m - (n + j) = m - j := by omega
      have hsub2 : n + j - n = j := Nat.add_sub_cancel_left n j
      have hadd1 : n + j + n = 2 * n + j := by omega
      have hadd2 : n + j + (m - j) = n + m := by omega
      simp only [G]
      rw [hsub1, hsub2, hadd1, hadd2]
      ring
    rw [hre, baileyMatrix_eq q a ρ₁ ρ₂ hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ (Nat.le_add_right n m)]
    have h1 : n + m - n = m := Nat.add_sub_cancel_left n m
    have h2 : n + m + n = 2 * n + m := by omega
    rw [h1, h2]
    ring
  have htsum_eq : ∑' j : ℕ, ∑' t : ℕ, G j t = conjBaileyDelta q a ρ₁ ρ₂ δ n := by
    rw [← Summable.tsum_prod hG_prod, hsigma]
    simp_rw [hdiag]
    rw [tsum_mul_left, (hcb n).tsum_eq]
    rfl
  simp only [← hrow_sum]
  rw [← htsum_eq]
  exact houter_sum.hasSum

end Analytic

end OMA.S_mo_226216

open OMA.S_mo_226216 in
/-- Complete formal proof of the Conjugate Bailey Lemma (MO 226216). -/
theorem OMA.solution : type_of% @OMA.S_mo_226216.main := by
  refine ⟨fun q a ρ₁ ρ₂ hq0 hq1 hρ₁ hρ₂ habs haq hd₁ hd₂ γ δ hcb => ?_,
    fun {K} _ q a ρ₁ ρ₂ hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ N α β γ δ hb hcb => ?_⟩
  · exact analytic_conjugate_bailey q a ρ₁ ρ₂ hq0 hq1 hρ₁ hρ₂ habs haq hd₁ hd₂ γ δ hcb
  · have hcb' := bounded_conjugate_bailey q a ρ₁ ρ₂ hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ N γ δ hcb
    have hb' := ordinary_bailey_lemma q a ρ₁ ρ₂ hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ α β hb
    obtain ⟨h1, h2, h3⟩ := bailey_transform_duality q a ρ₁ ρ₂ N α β γ δ hb' hcb
    exact ⟨hcb', hb', h1, h2, h3⟩
