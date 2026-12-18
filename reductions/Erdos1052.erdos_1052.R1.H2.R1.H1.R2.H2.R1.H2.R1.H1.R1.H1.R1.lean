import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
# Chain-order, Artin-prime forcing, and donor-parity reduction for Erdos1052...R1.H1

Unconditionally from the shared-donor chain hypotheses, we derive:
1. `k + 1 < orderOf (2 : ZMod p)` and `k + 2 < p` (since `p ∣ q j` forces `p = q j ≥ 2p - 1`,
   impossible for `31 ≤ p`).
2. General Artin-2 and orbit forcing without small-prime exceptions: because `k + 2 < p < 2p - 1`,
   any odd prime `ℓ` with `orderOf (2 : ZMod ℓ) ≤ k + 1`, `ℓ < 2p - 1`, and `¬ ℓ ∣ p - 1`
   satisfies `((1 : ZMod ℓ) - p) ^ (orderOf (2 : ZMod ℓ)) ≠ 1`; in particular, every prime
   `ℓ ≤ k + 2` having `2` as a primitive root divides `p - 1`.
3. Shared-donor order and 2-adic valuation descent: from `C ∣ 1 + a ^ (e a)` and
   `a ^ (p - 1) ≡ 1 [MOD C]`, `orderOf (a : ZMod C) ∣ Nat.gcd (p - 1) (2 * e a)`,
   `¬ orderOf (a : ZMod C) ∣ e a`, and `(e a).factorization 2 + 1 ≤ (p - 1).factorization 2`.

We split on whether the shared donor is `a = 2` (`H1`, giving `C ∣ 2 ^ (p - 1) - 1` and
`C < 2 ^ (p - 1)`) or an odd prime `a ≠ 2` (`H2`, giving `2 * (p * C) ∣ w a`,
`2 * p * C ≤ w a`, `e a = 1 → 2 * p * C ∣ a + 1 ∧ 62 * C ≤ a + 1`, and `2 ≤ e a → a ∈ T`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
  (chain_larger chain_fixed_orbit chain_shared_even)

private lemma chain_order_two_gt {p k : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hchain : ∀ j ≤ k, (2 ^ (j + 1) * (p - 1) + 1).Prime) :
    k + 1 < orderOf (2 : ZMod p) ∧ k + 2 < p := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  have hdvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hp2
  have hpos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle_p : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hgt : k + 1 < orderOf (2 : ZMod p) := by
    by_contra! hle
    let j := orderOf (2 : ZMod p) - 1
    have hj : j ≤ k := by omega
    have hj1 : j + 1 = orderOf (2 : ZMod p) := by omega
    have hq_prime := hchain j hj
    have hz : ((2 ^ (j + 1) * (p - 1) + 1 : ℕ) : ZMod p) = 0 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      rw [hj1, pow_orderOf_eq_one]
      simp
    have hpd : p ∣ 2 ^ (j + 1) * (p - 1) + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz
    have hpeq : p = 2 ^ (j + 1) * (p - 1) + 1 :=
      ((Nat.dvd_prime hq_prime).mp hpd).resolve_left hp.ne_one
    have hlt := chain_larger (by omega : 2 ≤ p) j
    omega
  exact ⟨hgt, by omega⟩

private lemma chain_orbit_or_dvd {p k ℓ : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hchain : ∀ j ≤ k, (2 ^ (j + 1) * (p - 1) + 1).Prime)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hord : orderOf (2 : ZMod ℓ) ≤ k + 1)
    (hℓp : ℓ < 2 * p - 1) (_hnd : ¬ ℓ ∣ p - 1) :
    ((1 : ZMod ℓ) - (p : ZMod ℓ)) ^ (orderOf (2 : ZMod ℓ)) ≠ 1 := by
  intro hit
  have _ := hp
  have hseg : ∀ j ≤ k, (2 ^ (j + 1) * (p - 1) + 1).Prime ∧ 2 ^ (j + 1) * (p - 1) + 1 ≠ ℓ := by
    intro j hj
    refine ⟨hchain j hj, ?_⟩
    have hpow : 2 ≤ 2 ^ (j + 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 2 * p - 1 ≤ 2 ^ (j + 1) * (p - 1) + 1 := by
      have hmul : 2 * (p - 1) ≤ 2 ^ (j + 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) hpow
      omega
    omega
  have hlt := (chain_fixed_orbit hℓ hℓ2 (by omega : 1 ≤ p) hseg hit).1
  omega

private lemma chain_artin_dvd {p k ℓ : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hchain : ∀ j ≤ k, (2 ^ (j + 1) * (p - 1) + 1).Prime)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hprim : orderOf (2 : ZMod ℓ) = ℓ - 1)
    (hℓk : ℓ ≤ k + 2) : ℓ ∣ p - 1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hkp : k + 2 < p := (chain_order_two_gt hp hp31 hchain).2
  by_contra hnd
  have hne : (1 : ZMod ℓ) - (p : ZMod ℓ) ≠ 0 := by
    intro h0
    have heq : ((p - 1 : ℕ) : ZMod ℓ) = 0 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      linear_combination -h0
    exact hnd ((ZMod.natCast_eq_zero_iff (p - 1) ℓ).mp heq)
  have hfermat : ((1 : ZMod ℓ) - (p : ZMod ℓ)) ^ (ℓ - 1) = 1 := by
    simpa [Nat.card_zmod] using ZMod.pow_card_sub_one_eq_one hne
  have hnot := chain_orbit_or_dvd hp hp31 hchain hℓ hℓ2 (by omega) (by omega) hnd
  rw [hprim] at hnot
  exact hnot hfermat

private lemma donor_order_and_val {a p C e : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hC : C.Prime) (hpC : p < C) (hC_dvd : C ∣ 1 + a ^ e)
    (hcong : a ^ (p - 1) ≡ 1 [MOD C]) :
    orderOf (a : ZMod C) ∣ Nat.gcd (p - 1) (2 * e) ∧
      ¬ orderOf (a : ZMod C) ∣ e ∧ e.factorization 2 + 1 ≤ (p - 1).factorization 2 := by
  have _ := hp
  let : Fact C.Prime := ⟨hC⟩
  have hC31 : 31 < C := lt_of_le_of_lt hp31 hpC
  have he0 : e ≠ 0 := by
    intro h0
    have hd2 : C ∣ 2 := by simpa [h0] using hC_dvd
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hcast : 1 + (a : ZMod C) ^ e = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (1 + a ^ e) C).mpr hC_dvd
  have hneg : (a : ZMod C) ^ e = -1 := by linear_combination hcast
  have hmiss : ¬ orderOf (a : ZMod C) ∣ e := by
    intro hd
    have hone : (a : ZMod C) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have h2z : (2 : ZMod C) = 0 := by linear_combination hneg - hone
    have hd2 : C ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C).mp h2z
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hdiv2e : orderOf (a : ZMod C) ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hpowp : (a : ZMod C) ^ (p - 1) = 1 := by
    have hz := (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 C).mpr hcong
    simpa only [Nat.cast_pow, Nat.cast_one] using hz
  have hdivp : orderOf (a : ZMod C) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpowp
  have hgcd : orderOf (a : ZMod C) ∣ Nat.gcd (p - 1) (2 * e) :=
    Nat.dvd_gcd hdivp hdiv2e
  have hd_ne : orderOf (a : ZMod C) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdivp
    omega
  have hval_eq : (orderOf (a : ZMod C)).factorization 2 = e.factorization 2 + 1 := by
    obtain ⟨v, hv⟩ := hdiv2e
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hv
      omega
    have hvn2 : ¬ 2 ∣ v := by
      rintro ⟨k, hk⟩
      apply hmiss
      refine ⟨k, ?_⟩
      rw [hk] at hv
      nlinarith only [hv]
    have hfeq := congrArg (fun x : ℕ => x.factorization 2) hv
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) he0,
      Nat.factorization_mul hd_ne hv0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hvn2,
      Nat.prime_two.factorization_self, add_zero] at hfeq
    omega
  have hval_le : (orderOf (a : ZMod C)).factorization 2 ≤ (p - 1).factorization 2 :=
    (Nat.factorization_le_iff_dvd hd_ne (by omega : p - 1 ≠ 0)).mpr hdivp 2
  exact ⟨hgcd, hmiss, by omega⟩

private lemma donor_two_case {p C : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p)
    (hC : C.Prime) (hpC : p < C) (hcong : 2 ^ (p - 1) ≡ 1 [MOD C]) :
    C ∣ 2 ^ (p - 1) - 1 ∧ C < 2 ^ (p - 1) := by
  have _ := hp
  have _ := hC
  have _ := hpC
  have hdvd : C ∣ 2 ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hcong.symm
  have h2ge : 2 ≤ 2 ^ (p - 1) := by
    have h1 : 1 ≤ p - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) h1
  have hle : C ≤ 2 ^ (p - 1) - 1 := Nat.le_of_dvd (by omega) hdvd
  exact ⟨hdvd, by omega⟩

private lemma donor_odd_case {a p C e : ℕ} (ha_prime : a.Prime) (ha2 : a ≠ 2)
    (hp : p.Prime) (hp31 : 31 ≤ p) (hC : C.Prime) (hpC : p < C)
    (hshared : p * C ∣ 1 + a ^ e) :
    2 * (p * C) ∣ 1 + a ^ e ∧ 2 * p * C ≤ 1 + a ^ e ∧
      (e = 1 → 2 * p * C ∣ a + 1 ∧ 62 * C ≤ a + 1) := by
  have hp2 : p ≠ 2 := by omega
  have hC2 : C ≠ 2 := by omega
  have h2dvd : 2 * (p * C) ∣ 1 + a ^ e :=
    chain_shared_even ha_prime ha2 hp hp2 hC hC2 hshared
  have hle : 2 * p * C ≤ 1 + a ^ e := by
    have h := Nat.le_of_dvd (Nat.add_pos_left (by decide) _) h2dvd
    simpa [mul_assoc] using h
  refine ⟨h2dvd, hle, ?_⟩
  intro he1
  subst he1
  have hdvd1 : 2 * p * C ∣ a + 1 := by
    simpa [pow_one, add_comm, mul_assoc] using h2dvd
  have hle1 : 2 * p * C ≤ a + 1 := by
    simpa [pow_one, add_comm] using hle
  have h62 : 62 * C ≤ 2 * p * C := by nlinarith
  exact ⟨hdvd1, h62.trans hle1⟩

/-- Dyadic-donor case (`a = 2`): retains all original chain/donor hypotheses plus
`k + 1 < orderOf (2 : ZMod p)`, `k + 2 < p`, Artin-2 and orbit forcing on `p - 1`,
`orderOf (2 : ZMod C) ∣ gcd (p - 1) (2 * e 2)`, `(e 2).factorization 2 + 1 ≤ (p - 1).factorization 2`,
`C ∣ 2 ^ (p - 1) - 1`, and `C < 2 ^ (p - 1)`. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    let M := ∏ r ∈ F, r ^ (e r)
    let w := fun r : ℕ => 1 + r ^ (e r)
    let U := ∏ r ∈ F, w r
    let g := M.gcd U
    let d := M / g
    let u := U / g
    let p := u.minFac
    let C := u / p
    let k := d.factorization 2 - 1
    let q := fun j : ℕ => 2 ^ (j + 1) * (p - 1) + 1
    let T := F.filter (fun r => r ≠ 2 ∧ 2 ≤ e r)
    let S := insert p T
    (∀ r ∈ F, r.Prime ∧ 0 < e r) → p.Prime → 31 ≤ p → p % 15 = 1 → p ∉ F →
    z ∈ T → T.card < K →
    ¬ ((∀ r ∈ S, 128 ≤ r ∧ S.card + 3 ≤ r) ∧
      ∏ r ∈ S, (((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    d = 2 ^ k * (p ^ 2 + 1) → u = p * C → C = q k →
    (∀ j ≤ k, (q j).Prime ∧ q j ∉ F ∧ ¬ q j ∣ p ^ 2 + 1) →
    ((1 : ZMod z) - (p : ZMod z)) ^ (orderOf (2 : ZMod z)) ≠ 1 →
    (∀ r : ℕ, r.Prime → 2 < r → r ∣ p ^ 2 + 1 → orderOf (2 : ZMod r) % 8 = 4 →
      k + 2 < orderOf (2 : ZMod r)) →
    (p % 8 = 3 ∨ p % 8 = 5 → ∃ r ∈ F, r % 8 = 5 ∧ Odd (((p ^ 2 + 1) / 2).factorization r) ∧
      k + 2 < orderOf (2 : ZMod r)) →
    (∀ r ∈ F, r ≠ 2 → e r = 1 → C ∣ w r → 4 * C ≤ w r) →
    ∀ a ∈ F, p * C ∣ w a → ¬ p ^ 2 ∣ w a → ¬ C ^ 2 ∣ w a →
      (∀ r ∈ F, p ∣ w r ∨ C ∣ w r → r = a) →
      (a ≠ 2 → 2 * (p * C) ∣ w a) → a ^ (p - 1) ≡ 1 [MOD C] →
      a = 2 →
      k + 1 < orderOf (2 : ZMod p) → k + 2 < p →
      (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) ≤ k + 1 → ℓ < 2 * p - 1 →
        ¬ ℓ ∣ p - 1 → ((1 : ZMod ℓ) - (p : ZMod ℓ)) ^ (orderOf (2 : ZMod ℓ)) ≠ 1) →
      (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) = ℓ - 1 → ℓ ≤ k + 2 → ℓ ∣ p - 1) →
      orderOf (2 : ZMod C) ∣ Nat.gcd (p - 1) (2 * e 2) →
      ¬ orderOf (2 : ZMod C) ∣ e 2 →
      (e 2).factorization 2 + 1 ≤ (p - 1).factorization 2 →
      C ∣ 2 ^ (p - 1) - 1 → C < 2 ^ (p - 1) →
      k ≤ B

/-- Odd-donor case (`a ≠ 2`): retains all original chain/donor hypotheses plus
`k + 1 < orderOf (2 : ZMod p)`, `k + 2 < p`, Artin-2 and orbit forcing on `p - 1`,
the donor order and 2-adic valuation bounds, `2 * (p * C) ∣ w a`, `2 * p * C ≤ w a`,
`e a = 1 → 2 * p * C ∣ a + 1 ∧ 62 * C ≤ a + 1`, and `2 ≤ e a → a ∈ T`. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    let M := ∏ r ∈ F, r ^ (e r)
    let w := fun r : ℕ => 1 + r ^ (e r)
    let U := ∏ r ∈ F, w r
    let g := M.gcd U
    let d := M / g
    let u := U / g
    let p := u.minFac
    let C := u / p
    let k := d.factorization 2 - 1
    let q := fun j : ℕ => 2 ^ (j + 1) * (p - 1) + 1
    let T := F.filter (fun r => r ≠ 2 ∧ 2 ≤ e r)
    let S := insert p T
    (∀ r ∈ F, r.Prime ∧ 0 < e r) → p.Prime → 31 ≤ p → p % 15 = 1 → p ∉ F →
    z ∈ T → T.card < K →
    ¬ ((∀ r ∈ S, 128 ≤ r ∧ S.card + 3 ≤ r) ∧
      ∏ r ∈ S, (((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    d = 2 ^ k * (p ^ 2 + 1) → u = p * C → C = q k →
    (∀ j ≤ k, (q j).Prime ∧ q j ∉ F ∧ ¬ q j ∣ p ^ 2 + 1) →
    ((1 : ZMod z) - (p : ZMod z)) ^ (orderOf (2 : ZMod z)) ≠ 1 →
    (∀ r : ℕ, r.Prime → 2 < r → r ∣ p ^ 2 + 1 → orderOf (2 : ZMod r) % 8 = 4 →
      k + 2 < orderOf (2 : ZMod r)) →
    (p % 8 = 3 ∨ p % 8 = 5 → ∃ r ∈ F, r % 8 = 5 ∧ Odd (((p ^ 2 + 1) / 2).factorization r) ∧
      k + 2 < orderOf (2 : ZMod r)) →
    (∀ r ∈ F, r ≠ 2 → e r = 1 → C ∣ w r → 4 * C ≤ w r) →
    ∀ a ∈ F, p * C ∣ w a → ¬ p ^ 2 ∣ w a → ¬ C ^ 2 ∣ w a →
      (∀ r ∈ F, p ∣ w r ∨ C ∣ w r → r = a) →
      (a ≠ 2 → 2 * (p * C) ∣ w a) → a ^ (p - 1) ≡ 1 [MOD C] →
      a ≠ 2 →
      k + 1 < orderOf (2 : ZMod p) → k + 2 < p →
      (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) ≤ k + 1 → ℓ < 2 * p - 1 →
        ¬ ℓ ∣ p - 1 → ((1 : ZMod ℓ) - (p : ZMod ℓ)) ^ (orderOf (2 : ZMod ℓ)) ≠ 1) →
      (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) = ℓ - 1 → ℓ ≤ k + 2 → ℓ ∣ p - 1) →
      orderOf (a : ZMod C) ∣ Nat.gcd (p - 1) (2 * e a) →
      ¬ orderOf (a : ZMod C) ∣ e a →
      (e a).factorization 2 + 1 ≤ (p - 1).factorization 2 →
      2 * (p * C) ∣ w a → 2 * p * C ≤ w a →
      (e a = 1 → 2 * p * C ∣ a + 1 ∧ 62 * C ≤ a + 1) →
      (2 ≤ e a → a ∈ T) →
      k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K z
  obtain ⟨B₁, hB₁⟩ := h1 K z
  obtain ⟨B₂, hB₂⟩ := h2 K z
  refine ⟨max B₁ B₂, ?_⟩
  intro F e M w U g d u p C k q T S
    hF hp hp31 hp15 hpF hzT hTK hnotAdm hdeq hueq hCq hchain hnz hallsq hwit hendgap
    a haF hshared hnp2 hnC2 huniq hne2 hcong
  have hqprime : ∀ j ≤ k, (2 ^ (j + 1) * (p - 1) + 1).Prime := fun j hj => (hchain j hj).1
  obtain ⟨hord2, hkp⟩ := chain_order_two_gt hp hp31 hqprime
  have horbit : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) ≤ k + 1 → ℓ < 2 * p - 1 →
      ¬ ℓ ∣ p - 1 → ((1 : ZMod ℓ) - (p : ZMod ℓ)) ^ (orderOf (2 : ZMod ℓ)) ≠ 1 :=
    fun ℓ hℓ hℓ2 hord hℓp hnd => chain_orbit_or_dvd hp hp31 hqprime hℓ hℓ2 hord hℓp hnd
  have hartin : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → orderOf (2 : ZMod ℓ) = ℓ - 1 → ℓ ≤ k + 2 →
      ℓ ∣ p - 1 :=
    fun ℓ hℓ hℓ2 hprim hℓk => chain_artin_dvd hp hp31 hqprime hℓ hℓ2 hprim hℓk
  have hCp : C.Prime := by
    rw [hCq]
    exact (hchain k le_rfl).1
  have hpC : p < C := by
    rw [hCq]
    exact chain_larger (by omega : 2 ≤ p) k
  have hC_dvd : C ∣ 1 + a ^ (e a) := by
    have hd : C ∣ w a := (dvd_mul_left C p).trans hshared
    exact hd
  obtain ⟨hgcd, hmiss, hval2⟩ := donor_order_and_val hp hp31 hCp hpC hC_dvd hcong
  by_cases ha2 : a = 2
  · have hcong2 : 2 ^ (p - 1) ≡ 1 [MOD C] := by simpa [ha2] using hcong
    obtain ⟨hCdvd2, hClt2⟩ := donor_two_case hp hp31 hCp hpC hcong2
    have hgcd2 : orderOf (2 : ZMod C) ∣ Nat.gcd (p - 1) (2 * e 2) := by
      simpa [ha2] using hgcd
    have hmiss2 : ¬ orderOf (2 : ZMod C) ∣ e 2 := by
      simpa [ha2] using hmiss
    have hval2_2 : (e 2).factorization 2 + 1 ≤ (p - 1).factorization 2 := by
      simpa [ha2] using hval2
    have hle := hB₁ F e hF hp hp31 hp15 hpF hzT hTK hnotAdm hdeq hueq hCq hchain hnz hallsq hwit
      hendgap a haF hshared hnp2 hnC2 huniq hne2 hcong ha2 hord2 hkp horbit hartin hgcd2 hmiss2
      hval2_2 hCdvd2 hClt2
    exact hle.trans (le_max_left B₁ B₂)
  · have hap : a.Prime := (hF a haF).1
    obtain ⟨h2dvd, h2le, hsimple⟩ := donor_odd_case hap ha2 hp hp31 hCp hpC hshared
    have hmemT : 2 ≤ e a → a ∈ T := fun he2 => Finset.mem_filter.mpr ⟨haF, ha2, he2⟩
    have hle := hB₂ F e hF hp hp31 hp15 hpF hzT hTK hnotAdm hdeq hueq hCq hchain hnz hallsq hwit
      hendgap a haF hshared hnp2 hnC2 huniq hne2 hcong ha2 hord2 hkp horbit hartin hgcd hmiss
      hval2 h2dvd h2le hsimple hmemT
    exact hle.trans (le_max_right B₁ B₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
