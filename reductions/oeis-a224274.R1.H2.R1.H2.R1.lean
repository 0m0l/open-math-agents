import OMAReductions.R_oeis_a224274_R1_H2_R1
import Mathlib.Data.ZMod.Basic

/-! Eliminates powers of 3 (`n = 3^e`, `e ≥ 2`) from the odd composite carry-free branch
via the 3-adic factorial ratio modulo 81, splitting the remaining cases into odd prime
powers `p^e` (`p ≥ 5`, `e ≥ 2`) and odd composite carry-free indices with at least two
distinct prime factors. -/

namespace OMA.R_oeis_a224274_R1_H2_R1_H2_R1

open OMA.S_oeis_a224274

private theorem a_mul_four {n : ℕ} (hn : 0 < n) :
    4 * a n = (4 * n).choose n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  rw [a, ← hchoose]
  omega

private theorem prod_three_free_split (m : ℕ) :
    Nat.factorial (3 * m) = 3 ^ m * Nat.factorial m *
      ∏ x ∈ Finset.range (3 * m), (if 3 ∣ (x + 1) then 1 else x + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [hsplit, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ih]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    have h0 : ¬ 3 ∣ (3 * m + 1) := by omega
    have h1 : ¬ 3 ∣ (3 * m + 1 + 1) := by omega
    have h2 : 3 ∣ (3 * m + 2 + 1) := ⟨m + 1, by omega⟩
    simp only [h0, h1, h2, ↓reduceIte]
    rw [pow_succ, Nat.factorial_succ]
    ring

private theorem three_free_factorial_ratio (k : ℕ) :
    (4 * (3 * k)).choose (3 * k) *
        (∏ x ∈ Finset.range (3 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) *
        (∏ x ∈ Finset.range (9 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) =
      (4 * k).choose k *
        (∏ x ∈ Finset.range (12 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) := by
  have h12 : 4 * (3 * k) = 3 * (4 * k) := by ring
  have h9 : 9 * k = 3 * (3 * k) := by ring
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show 3 * k ≤ 4 * (3 * k) by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 4 * k by omega)
  have hsub1 : 4 * (3 * k) - 3 * k = 9 * k := by omega
  have hsub2 : 4 * k - k = 3 * k := by omega
  rw [hsub1] at hc1
  rw [hsub2] at hc2
  have hs12 := prod_three_free_split (4 * k)
  have hs3 := prod_three_free_split k
  have hs9 := prod_three_free_split (3 * k)
  rw [← h9] at hs9
  have hpos : 0 < 3 ^ (4 * k) * Nat.factorial k * Nat.factorial (3 * k) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    3 ^ (4 * k) * Nat.factorial k * Nat.factorial (3 * k) *
        ((4 * (3 * k)).choose (3 * k) *
          (∏ x ∈ Finset.range (3 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) *
          (∏ x ∈ Finset.range (9 * k), (if 3 ∣ (x + 1) then 1 else x + 1)))
      = (4 * (3 * k)).choose (3 * k) *
          (3 ^ k * Nat.factorial k * ∏ x ∈ Finset.range (3 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) *
          (3 ^ (3 * k) * Nat.factorial (3 * k) * ∏ x ∈ Finset.range (9 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) := by
            rw [show 4 * k = k + 3 * k by omega, pow_add]; ring
    _ = (4 * (3 * k)).choose (3 * k) * Nat.factorial (3 * k) * Nat.factorial (9 * k) := by rw [← hs3, ← hs9]
    _ = Nat.factorial (4 * (3 * k)) := hc1
    _ = Nat.factorial (3 * (4 * k)) := by rw [h12]
    _ = 3 ^ (4 * k) * Nat.factorial (4 * k) * ∏ x ∈ Finset.range (12 * k), (if 3 ∣ (x + 1) then 1 else x + 1) := by
          rw [show 12 * k = 3 * (4 * k) by ring]; exact hs12
    _ = 3 ^ (4 * k) * ((4 * k).choose k * Nat.factorial k * Nat.factorial (3 * k)) *
          ∏ x ∈ Finset.range (12 * k), (if 3 ∣ (x + 1) then 1 else x + 1) := by rw [hc2]
    _ = 3 ^ (4 * k) * Nat.factorial k * Nat.factorial (3 * k) *
          ((4 * k).choose k * ∏ x ∈ Finset.range (12 * k), (if 3 ∣ (x + 1) then 1 else x + 1)) := by ring

private theorem prod_range_mul_nine (t : ℕ) :
    (∏ x ∈ Finset.range (9 * t), (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) =
      ∏ i ∈ Finset.range t, ∏ j ∈ Finset.range 9,
        (if 3 ∣ (j + 1) then (1 : ZMod 81) else ((9 * i + j : ℕ) : ZMod 81) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htail :
        (∏ j ∈ Finset.range 9,
            (if 3 ∣ (9 * t + j + 1) then (1 : ZMod 81) else ((9 * t + j : ℕ) : ZMod 81) + 1)) =
          ∏ j ∈ Finset.range 9,
            (if 3 ∣ (j + 1) then (1 : ZMod 81) else ((9 * t + j : ℕ) : ZMod 81) + 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hdvd : 3 ∣ (9 * t + j + 1) ↔ 3 ∣ (j + 1) := by omega
      simp only [hdvd]
    rw [show 9 * (t + 1) = 9 * t + 9 by omega, Finset.prod_range_add, ih, htail]
    symm
    exact Finset.prod_range_succ _ t

private theorem prod_three_free_81 :
    (∏ x ∈ Finset.range 81, (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) = -1 := by
  rw [show (81 : ℕ) = 9 * 9 by norm_num, prod_range_mul_nine 9]
  decide

private theorem prod_three_free_mul_81 (q : ℕ) :
    (∏ x ∈ Finset.range (81 * q), (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) =
      (-1 : ZMod 81) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hcongr :
        (∏ x ∈ Finset.range 81,
            (if 3 ∣ (81 * q + x + 1) then (1 : ZMod 81) else ((81 * q + x : ℕ) : ZMod 81) + 1)) =
          (∏ x ∈ Finset.range 81, (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      have hdvd : 3 ∣ (81 * q + x + 1) ↔ 3 ∣ (x + 1) := by omega
      simp only [hdvd]
      split_ifs
      · rfl
      · push_cast
        have hz : (81 : ZMod 81) = 0 := by decide
        rw [hz, zero_mul, zero_add]
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ, hcongr, prod_three_free_81]

private theorem a_three_mul_mod_81 {k : ℕ} (hk : 0 < k)
    (hprod :
      (∏ x ∈ Finset.range (3 * k), (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) *
        (∏ x ∈ Finset.range (9 * k), (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)) =
      (∏ x ∈ Finset.range (12 * k), (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1)))
    (hunit : IsUnit (∏ x ∈ Finset.range (12 * k),
      (if 3 ∣ (x + 1) then (1 : ZMod 81) else (x : ZMod 81) + 1))) :
    (a (3 * k) : ZMod 81) = (a k : ZMod 81) := by
  have hratio := congrArg (Nat.cast (R := ZMod 81)) (three_free_factorial_ratio k)
  push_cast at hratio
  rw [mul_assoc, hprod] at hratio
  have hcancel := hunit.mul_right_cancel hratio
  have h4a3 : ((4 * (3 * k)).choose (3 * k) : ZMod 81) = 4 * (a (3 * k) : ZMod 81) := by
    have := congrArg (Nat.cast (R := ZMod 81)) (a_mul_four (by omega : 0 < 3 * k))
    push_cast at this
    exact this.symm
  have h4a : ((4 * k).choose k : ZMod 81) = 4 * (a k : ZMod 81) := by
    have := congrArg (Nat.cast (R := ZMod 81)) (a_mul_four hk)
    push_cast at this
    exact this.symm
  rw [h4a3, h4a] at hcancel
  have h4unit : IsUnit (4 : ZMod 81) := by
    rw [isUnit_iff_exists_inv]
    exact ⟨61, by decide⟩
  exact h4unit.mul_left_cancel hcancel

private theorem a_three_pow_mod_81 (e : ℕ) (he : 1 ≤ e) :
    (a (3 ^ e) : ZMod 81) = 55 := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one]
    decide
  | succ e he ih =>
    rw [pow_succ']
    rw [← ih]
    rcases (show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with rfl | rfl | he3
    · apply a_three_mul_mod_81 (by decide)
      · rw [show 3 * 3 ^ 1 = 9 * 1 by norm_num,
            show 9 * 3 ^ 1 = 9 * 3 by norm_num,
            show 12 * 3 ^ 1 = 9 * 4 by norm_num,
            prod_range_mul_nine 1, prod_range_mul_nine 3, prod_range_mul_nine 4]
        decide
      · rw [isUnit_iff_exists_inv]
        refine ⟨55, ?_⟩
        rw [show 12 * 3 ^ 1 = 9 * 4 by norm_num, prod_range_mul_nine 4]
        decide
    · apply a_three_mul_mod_81 (by decide)
      · rw [show 3 * 3 ^ 2 = 9 * 3 by norm_num,
            show 9 * 3 ^ 2 = 9 * 9 by norm_num,
            show 12 * 3 ^ 2 = 9 * 12 by norm_num,
            prod_range_mul_nine 3, prod_range_mul_nine 9, prod_range_mul_nine 12]
        decide
      · rw [isUnit_iff_exists_inv]
        refine ⟨1, ?_⟩
        rw [show 12 * 3 ^ 2 = 9 * 12 by norm_num, prod_range_mul_nine 12]
        decide
    · apply a_three_mul_mod_81 (pow_pos (by decide) e)
      · have h3 : 3 * 3 ^ e = 81 * 3 ^ (e - 3) := by
          have : 3 ^ e = 27 * 3 ^ (e - 3) := by
            rw [show e = 3 + (e - 3) by omega, pow_add]
            norm_num
          omega
        have h9 : 9 * 3 ^ e = 81 * 3 ^ (e - 2) := by
          have : 3 ^ e = 9 * 3 ^ (e - 2) := by
            rw [show e = 2 + (e - 2) by omega, pow_add]
            norm_num
          omega
        have h12 : 12 * 3 ^ e = 81 * (4 * 3 ^ (e - 3)) := by
          have : 3 ^ e = 27 * 3 ^ (e - 3) := by
            rw [show e = 3 + (e - 3) by omega, pow_add]
            norm_num
          omega
        rw [h3, h9, h12, prod_three_free_mul_81, prod_three_free_mul_81, prod_three_free_mul_81]
        have hodd1 : Odd (3 ^ (e - 3)) := Odd.pow (by decide)
        have hodd2 : Odd (3 ^ (e - 2)) := Odd.pow (by decide)
        have heven : Even (4 * 3 ^ (e - 3)) := ⟨2 * 3 ^ (e - 3), by ring⟩
        rw [hodd1.neg_one_pow, hodd2.neg_one_pow, heven.neg_one_pow]
        ring
      · have h12 : 12 * 3 ^ e = 81 * (4 * 3 ^ (e - 3)) := by
          have : 3 ^ e = 27 * 3 ^ (e - 3) := by
            rw [show e = 3 + (e - 3) by omega, pow_add]
            norm_num
          omega
        rw [h12, prod_three_free_mul_81]
        have heven : Even (4 * 3 ^ (e - 3)) := ⟨2 * 3 ^ (e - 3), by ring⟩
        rw [heven.neg_one_pow]
        exact isUnit_one

private theorem not_pow_three {e : ℕ} (he : 2 ≤ e) :
    ¬ (a (3 ^ e) ≡ 1 [MOD (3 ^ e) ^ 3]) := by
  intro h
  have hdvd : 81 ∣ (3 ^ e) ^ 3 := by
    rw [← pow_mul, show 81 = 3 ^ 4 by norm_num]
    exact Nat.pow_dvd_pow 3 (by omega)
  have hmod : a (3 ^ e) ≡ 1 [MOD 81] := h.of_dvd hdvd
  have hz : (a (3 ^ e) : ZMod 81) = 1 := by
    rw [← Nat.cast_one (R := ZMod 81), ZMod.natCast_eq_natCast_iff]
    exact hmod
  rw [a_three_pow_mod_81 e (by omega)] at hz
  exact (by decide : (55 : ZMod 81) ≠ 1) hz

/-- Odd prime powers p^e with p ≥ 5 and e ≥ 2 cannot satisfy a(p^e) ≡ 1 (mod (p^e)^3). -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 5 ≤ p → 2 ≤ e →
    ¬ (OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD (p ^ e) ^ 3])

/-- Odd composite carry-free indices with at least two distinct prime factors cannot satisfy a(n) ≡ 1 (mod n^3). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1.H2 := by
  intro h1 h2 n hn hodd hnotprime hcarry hcong
  have hn0 : n ≠ 0 := by omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  let e := n.factorization p
  have he_pos : 0 < e := hp.factorization_pos_of_dvd hn0 hp_dvd
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  let m := n / p ^ e
  have hm_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
  have hm_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  by_cases hm1 : m = 1
  · have hn_eq : n = p ^ e := by rw [← hm_eq, hm1, mul_one]
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at hn_eq
      exact hnotprime (hn_eq ▸ hp)
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have hp2 : p ≠ 2 := by
      intro h2eq
      rw [h2eq] at hp_odd
      exact (by decide : ¬ Odd 2) hp_odd
    by_cases hp3 : p = 3
    · rw [hp3] at hn_eq
      rw [hn_eq] at hcong
      exact not_pow_three he2 hcong
    · have hp5 : 5 ≤ p := by
        have htwo_le : 2 ≤ p := hp.two_le
        have hp4 : p ≠ 4 := by
          intro h4
          rw [h4] at hp
          exact (by decide : ¬ Nat.Prime 4) hp
        omega
      rw [hn_eq] at hcong
      exact h1 p e hp hp5 he2 hcong
  · have hm_gt : 1 < m := by
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      omega
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_dvd : q ∣ n := hq_dvd_m.trans (Nat.div_dvd_of_dvd hpe_dvd)
    have hpq : p ≠ q := by
      intro heq
      rw [← heq] at hq_dvd_m
      exact hm_not_dvd hq_dvd_m
    exact h2 n hn hodd hnotprime ⟨p, q, hp, hq, hpq, hp_dvd, hq_dvd⟩ hcarry hcong

end OMA.R_oeis_a224274_R1_H2_R1_H2_R1
