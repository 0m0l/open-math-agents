import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Bernoulli

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246133.R1.H1.R1.H2.R1.H1.lean

/-!
# Proof of oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1 (Z.-W. Sun 2000, Thm. 5.2(c))

For every prime `p ≥ 7`, `∑_{k=1}^{p-1} (k : ZMod (p ^ 4))⁻¹ = 0` implies
  `(p : ℤ) ^ 2 ∣ 4 * (p - 2) * B_{p-3}.num * B_{2p-4}.den - (p - 3) * B_{2p-4}.num * B_{p-3}.den`.

Proof outline:
1. Pairing `k` with `p - k` in `ZMod (p ^ 4)` gives `2 * ∑ k⁻¹ = -p * ∑ k⁻²` in `ZMod (p ^ 4)`
   (since `∑ k⁻⁴ ≡ 0 [MOD p]` and `∑ k⁻³ ≡ 0 [MOD p ^ 2]`).
2. Since `(k ^ (p - 1) - 1) ^ 3 = 0` in `ZMod (p ^ 3)`,
   `k⁻² = 3 * k ^ (p - 3) - 3 * k ^ (2 * p - 4) + k ^ (3 * p - 5)` in `ZMod (p ^ 3)`.
3. By von Staudt-Clausen (`Bernoulli.vonStaudt_clausen`) and Faulhaber (`sum_range_pow`),
   for `d ∈ {p - 3, 2 * p - 4, 3 * p - 5}`:
   - at `n = p` modulo `p ^ 3`: `B_d.den * ∑_{k=1}^{p-1} k ^ d = p * B_d.num` in `ZMod (p ^ 3)`,
   - at `n = p ^ 2` modulo `p ^ 4`: `B_d.den * ∑_{k=1}^{p^2-1} k ^ d = p ^ 2 * B_d.num` in `ZMod (p ^ 4)`.
4. Voronoi's `a = 2` bijection at `N = p ^ 2` modulo `p ^ 4` yields
   `(2 ^ d - 1) * B_d / d = ∑_{1 ≤ r < p^2, Odd r} r ^ (d - 1)` in `ZMod (p ^ 2)`.
   Taking the 1st difference mod `p` and 2nd difference mod `p ^ 2` (using `(r ^ (p - 1) - 1) ^ 2 = 0`
   in `ZMod (p ^ 2)` and `2 ^ (p - 3) - 1` being a unit in `ZMod (p ^ 2)`) proves Kummer's
   order-2 congruence `B_{3p-5}/(3p-5) - 2 * B_{2p-4}/(2p-4) + B_{p-3}/(p-3) = 0` in `ZMod (p ^ 2)`.
5. Eliminating `B_{3p-5}` from `3 * B_{p-3} - 3 * B_{2p-4} + B_{3p-5} = 0` in `ZMod (p ^ 2)` yields
   `4 * (p - 2) * B_{p-3}.num * B_{2p-4}.den - (p - 3) * B_{2p-4}.num * B_{p-3}.den ≡ 0 [MOD p ^ 2]`.
-/

open Finset

private lemma dvd_sum_pow (p : ℕ) (hp : p.Prime) (i : ℕ) (hi0 : 0 < i) (hi : i < p - 1) :
    p ∣ ∑ k ∈ Ico 1 p, k ^ i := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have h := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) i (by rwa [ZMod.card])
  have h2 : ∑ k ∈ range p, ((k : ℕ) : ZMod p) ^ i = ∑ x : ZMod p, x ^ i := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro k _; rfl
  rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos] at h2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simpa [hi0.ne'] using h2

private lemma bernoulli_den_dvd_prod_primes (m : ℕ) :
    (bernoulli (2 * m)).den ∣
      ∏ q ∈ (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m), q := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [bernoulli_zero]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hb : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
  have hdvd1 : (bernoulli (2 * m)).den ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
    rw [hb]
    have h := Rat.sub_den_dvd (z : ℚ) (∑ q ∈ s, (1 : ℚ) / q)
    have hzden : ((z : ℚ)).den = 1 := by simp
    rwa [hzden, one_mul] at h
  have hdvd2 : (∑ q ∈ s, (1 : ℚ) / q).den ∣ ∏ q ∈ s, ((1 : ℚ) / q).den :=
    Rat.den_sum_dvd_prod_den s (fun q => (1 : ℚ) / q)
  have hprod : (∏ q ∈ s, ((1 : ℚ) / q).den) = ∏ q ∈ s, q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q.Prime := (mem_filter.mp hq).2.1
    rw [one_div]
    simp [hqp.ne_zero]
  rw [hprod] at hdvd2
  exact hdvd1.trans hdvd2

private lemma coprime_bernoulli_den_of_not_dvd (p : ℕ) (hp : p.Prime)
    (d : ℕ) (hd_even : Even d) (hnd : ¬ (p - 1) ∣ d) :
    Nat.Coprime (bernoulli d).den p := by
  obtain ⟨m, rfl⟩ := hd_even
  rw [← two_mul] at hnd ⊢
  have hdvd := bernoulli_den_dvd_prod_primes m
  set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hcop : (∏ q ∈ s, q).Coprime p := by
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨_, hqp, hqdvd⟩ := mem_filter.mp hq
    have hne : q ≠ p := by
      rintro rfl
      exact hnd hqdvd
    exact (Nat.coprime_primes hqp hp).mpr hne
  exact hcop.coprime_dvd_left hdvd

private lemma not_sq_dvd_bernoulli_den (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (i : ℕ) :
    ¬ p ^ 2 ∣ (bernoulli i).den := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bernoulli_zero]; omega
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    have hden : ((-1 : ℚ) / 2).den = 2 := by norm_num
    rw [hden]
    intro h
    have := Nat.le_of_dvd (by decide) h
    nlinarith
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm2 : i = 2 * m := by omega
    subst hm2
    have hdvd := bernoulli_den_dvd_prod_primes m
    set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
    intro hsq
    have hsq_prod : p ^ 2 ∣ ∏ q ∈ s, q := hsq.trans hdvd
    by_cases hmem : p ∈ s
    · rw [← Finset.mul_prod_erase s (fun q => q) hmem, sq] at hsq_prod
      have hp_rest : p ∣ ∏ q ∈ s.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hsq_prod
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hp_rest
      have hne : q ≠ p := (mem_erase.mp hq).1
      have hqp : q.Prime := (mem_filter.mp (mem_erase.mp hq).2).2.1
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
    · have hp_prod : p ∣ ∏ q ∈ s, q := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq_prod
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hp_prod
      have hqp : q.Prime := (mem_filter.mp hq).2.1
      have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      exact hmem (hEq ▸ hq)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp
    omega

private lemma faulhaber_even_mod_cube (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p)
    (hcop_d2 : Nat.Coprime (bernoulli (d - 2)).den p) :
    ((bernoulli d).den : ZMod (p ^ 3)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 3)) ^ d =
      (p : ZMod (p ^ 3)) * ((bernoulli d).num : ZMod (p ^ 3)) := by
  let C : ℕ → ℕ := fun i => if p ∣ (bernoulli i).den then (bernoulli i).den / p else (bernoulli i).den
  have hC_cop : ∀ i, Nat.Coprime (C i) p := by
    intro i
    dsimp only [C]
    split_ifs with h
    · refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have hsq : p ^ 2 ∣ (bernoulli i).den := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left p h2
      exact not_sq_dvd_bernoulli_den p hp hp5 i hsq
    · exact (hp.coprime_iff_not_dvd.mpr h).symm
  have hC_dvd : ∀ i, (bernoulli i).den ∣ p * C i := by
    intro i
    dsimp only [C]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact dvd_mul_left _ p
  have hC_d2 : C (d - 2) = (bernoulli (d - 2)).den := by
    dsimp only [C]
    rw [if_neg (hp.coprime_iff_not_dvd.mp hcop_d2.symm)]
  let R : ℕ → ℕ := fun i => (p * C i) / (bernoulli i).den
  have hR_eq : ∀ i, (bernoulli i).den * R i = p * C i := fun i => Nat.mul_div_cancel' (hC_dvd i)
  set B := (bernoulli d).den
  set D := (d + 1) * ∏ j ∈ range d, C j
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, C j
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.mul_left hcop_d1 (Nat.Coprime.prod_left fun j _ => hC_cop j)
  have hf := sum_range_pow p d
  have hsum_ico : (∑ k ∈ range p, (k : ℚ) ^ d) = ∑ k ∈ Ico 1 p, (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * (p : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * (p : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 p, (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast; ring
  let termZ : ℕ → ℤ := fun i =>
    if i = d - 1 then 0
    else if i = d - 2 then
      (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (M i : ℤ)
    else (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (p : ℤ) ^ (d - 3 - i) *
      (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 3 * ∑ i ∈ range d, termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ]
    have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
      have h1 : ∏ j ∈ range d, C j = C i * M i :=
        (Finset.mul_prod_erase (range d) C (mem_range.2 hi)).symm
      rw [show D = (d + 1) * ∏ j ∈ range d, C j from rfl, h1]
      push_cast; ring
    have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
    have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
      ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
    split_ifs with h1 h2
    · subst h1
      have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
    · subst h2
      have hpow : d + 1 - (d - 2) = 3 := by omega
      rw [hpow, hD_eq, hC_d2]
      calc
        bernoulli (d - 2) * ((d + 1).choose (d - 2) : ℚ) * (p : ℚ) ^ 3 / (d + 1) *
            ((B : ℚ) * (((d + 1 : ℕ) : ℚ) * ((bernoulli (d - 2)).den : ℚ) * (M (d - 2) : ℚ)))
          = (p : ℚ) ^ 3 * ((B : ℚ) * (bernoulli (d - 2) * ((bernoulli (d - 2)).den : ℚ)) *
              ((d + 1).choose (d - 2) : ℚ) * (M (d - 2) : ℚ)) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by push_cast; ring
        _ = (p : ℚ) ^ 3 * ((B : ℚ) * ((bernoulli (d - 2)).num : ℚ) *
              ((d + 1).choose (d - 2) : ℚ) * (M (d - 2) : ℚ)) := by
            rw [hnum_den, div_self hd1_ne, mul_one]
        _ = (p : ℚ) ^ 3 * (((B : ℤ) * (bernoulli (d - 2)).num *
              ((d + 1).choose (d - 2) : ℤ) * (M (d - 2) : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
    · have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 3 * (p : ℚ) ^ (d - 3 - i) * (p : ℚ) := by
        rw [← pow_add, ← pow_succ, show 3 + (d - 3 - i) + 1 = d + 1 - i by omega]
      have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
        exact_mod_cast (hR_eq i).symm
      calc
        bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) * ((B : ℚ) * (D : ℚ))
          = (p : ℚ) ^ 3 * (B : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 3 - i) * (M i : ℚ) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
            rw [hD_eq, hpow]; push_cast; ring
        _ = (p : ℚ) ^ 3 * (B : ℚ) * ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 3 - i) * (M i : ℚ) := by
            rw [hC_eq, div_self hd1_ne, mul_one]; ring
        _ = (p : ℚ) ^ 3 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
              (p : ℚ) ^ (d - 3 - i) * (R i : ℚ) * (M i : ℚ)) := by
            rw [hnum_den]; ring
        _ = (p : ℚ) ^ 3 * (((B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
              (p : ℤ) ^ (d - 3 - i) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
  have hlast_mul : bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1 (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 3 * ∑ i ∈ range d, termZ i + (p : ℤ) * (bernoulli d).num * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) hint
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp3, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 3)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 3)).2 (hD_cop.pow_right 3)
  have hcancel : (D : ZMod (p ^ 3)) *
      ((B : ZMod (p ^ 3)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 3)) ^ d) =
      (D : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ((bernoulli d).num : ZMod (p ^ 3))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

private lemma faulhaber_even_sq_mod_p4 (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    ((bernoulli d).den : ZMod (p ^ 4)) *
        ∑ k ∈ Ico 1 (p ^ 2), ((k : ℕ) : ZMod (p ^ 4)) ^ d =
      ((p ^ 2 : ℕ) : ZMod (p ^ 4)) * ((bernoulli d).num : ZMod (p ^ 4)) := by
  let C : ℕ → ℕ := fun i => if p ∣ (bernoulli i).den then (bernoulli i).den / p else (bernoulli i).den
  have hC_cop : ∀ i, Nat.Coprime (C i) p := by
    intro i
    dsimp only [C]
    split_ifs with h
    · refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have hsq : p ^ 2 ∣ (bernoulli i).den := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left p h2
      exact not_sq_dvd_bernoulli_den p hp hp5 i hsq
    · exact (hp.coprime_iff_not_dvd.mpr h).symm
  have hC_dvd : ∀ i, (bernoulli i).den ∣ p * C i := by
    intro i
    dsimp only [C]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact dvd_mul_left _ p
  let R : ℕ → ℕ := fun i => (p * C i) / (bernoulli i).den
  have hR_eq : ∀ i, (bernoulli i).den * R i = p * C i := fun i => Nat.mul_div_cancel' (hC_dvd i)
  set B := (bernoulli d).den
  set D := (d + 1) * ∏ j ∈ range d, C j
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, C j
  have hD_cop : Nat.Coprime D p :=
    Nat.Coprime.mul_left hcop_d1 (Nat.Coprime.prod_left fun j _ => hC_cop j)
  have hf := sum_range_pow (p ^ 2) d
  have hsum_ico : (∑ k ∈ range (p ^ 2), (k : ℚ) ^ d) = ∑ k ∈ Ico 1 (p ^ 2), (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (pow_pos hp.pos 2)]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * ((p ^ 2 : ℕ) : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * ((p ^ 2 : ℕ) : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 (p ^ 2), (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 (p ^ 2), (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast; ring
  let termZ : ℕ → ℤ := fun i =>
    if i = d - 1 then 0
    else (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (p : ℤ) ^ (2 * (d + 1 - i) - 5) *
      (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        ((p ^ 2 : ℕ) : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 4 * ∑ i ∈ range d, termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ]
    split_ifs with h1
    · subst h1
      have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
    · have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
        have h1' : ∏ j ∈ range d, C j = C i * M i :=
          (Finset.mul_prod_erase (range d) C (mem_range.2 hi)).symm
        rw [show D = (d + 1) * ∏ j ∈ range d, C j from rfl, h1']
        push_cast; ring
      have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
      have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
        ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
      have hpow : ((p : ℚ) ^ 2) ^ (d + 1 - i) =
          (p : ℚ) ^ 4 * (p : ℚ) ^ (2 * (d + 1 - i) - 5) * (p : ℚ) := by
        rw [← pow_mul, ← pow_add, ← pow_succ, show 4 + (2 * (d + 1 - i) - 5) + 1 = 2 * (d + 1 - i) by omega]
      have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
        exact_mod_cast (hR_eq i).symm
      calc
        bernoulli i * ((d + 1).choose i : ℚ) * ((p : ℚ) ^ 2) ^ (d + 1 - i) / (d + 1) * ((B : ℚ) * (D : ℚ))
          = (p : ℚ) ^ 4 * (B : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (2 * (d + 1 - i) - 5) * (M i : ℚ) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
            rw [hD_eq, hpow]; push_cast; ring
        _ = (p : ℚ) ^ 4 * (B : ℚ) * ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (2 * (d + 1 - i) - 5) * (M i : ℚ) := by
            rw [hC_eq, div_self hd1_ne, mul_one]; ring
        _ = (p : ℚ) ^ 4 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
              (p : ℚ) ^ (2 * (d + 1 - i) - 5) * (R i : ℚ) * (M i : ℚ)) := by
            rw [hnum_den]; ring
        _ = (p : ℚ) ^ 4 * (((B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
              (p : ℤ) ^ (2 * (d + 1 - i) - 5) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
            push_cast; ring
  have hlast_mul : bernoulli d * ((p ^ 2 : ℕ) : ℚ) * ((B : ℚ) * (D : ℚ)) =
      ((((p ^ 2 : ℕ) : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) :=
      ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1 (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) ^ 2 * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 2 * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) ^ 2 * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 (p ^ 2), (k : ℤ) ^ d =
      (p : ℤ) ^ 4 * ∑ i ∈ range d, termZ i + ((p ^ 2 : ℕ) : ℤ) * (bernoulli d).num * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hint
  have hp4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp4, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 4)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 4)).2 (hD_cop.pow_right 4)
  have hcancel : (D : ZMod (p ^ 4)) *
      ((B : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 (p ^ 2), ((k : ℕ) : ZMod (p ^ 4)) ^ d) =
      (D : ZMod (p ^ 4)) * (((p ^ 2 : ℕ) : ZMod (p ^ 4)) * ((bernoulli d).num : ZMod (p ^ 4))) := by
    push_cast
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] (r ε : R) (hε : ε ^ 2 = 0) :
    ∀ d : ℕ, 1 ≤ d → (r + ε) ^ d = r ^ d + (d : R) * ε * r ^ (d - 1) := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [pow_succ, ih (by omega), Nat.add_sub_cancel]
      have hpow : r ^ (d - 1) * r = r ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      push_cast
      linear_combination (d : R) * r ^ (d - 1) * hε + (d : R) * ε * hpow

private lemma voronoi_two_sum (N M d : ℕ) (hM : M = N ^ 2) (hN_odd : Odd N) (hN3 : 3 ≤ N) (hd : 2 ≤ d) :
    (((2 : ZMod M) ^ d) - 1) * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) =
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
  set h := N / 2
  have hN_eq : N = 2 * h + 1 := by obtain ⟨k, hk⟩ := hN_odd; omega
  have hN2 : (N : ZMod M) ^ 2 = 0 := by rw [← Nat.cast_pow, ← hM, ZMod.natCast_self]
  have hmul2 : (2 : ZMod M) ^ d * ∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d =
      ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod M) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hsplit : ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod M) ^ d =
      (∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod M) ^ d) +
      (∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d) :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have heven : ∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod M) ^ d =
      ∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod M) ^ d := by
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro _ _ _ _ heq; omega
    · intro r hr
      obtain ⟨hr_ico, ⟨k, hk⟩⟩ := mem_filter.mp hr
      obtain ⟨h1, h2⟩ := mem_Ico.mp hr_ico
      exact ⟨k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hodd : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d =
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ d) +
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
    have hbij : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod M) ^ d =
        ∑ r ∈ (Ico 1 N).filter Odd, (((r + N : ℕ) : ZMod M) ^ d) := by
      refine Finset.sum_bij (fun k _ => 2 * k - N) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨k - h - 1, by omega⟩⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨_, _⟩ := mem_Ico.mp hk₁
        obtain ⟨_, _⟩ := mem_Ico.mp hk₂
        omega
      · intro r hr
        obtain ⟨hr_ico, ⟨m, hm⟩⟩ := mem_filter.mp hr
        obtain ⟨h1, h2⟩ := mem_Ico.mp hr_ico
        exact ⟨m + h + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        rw [Nat.sub_add_cancel (by omega)]
    rw [hbij]
    have hexp : ∀ r ∈ (Ico 1 N).filter Odd,
        ((r + N : ℕ) : ZMod M) ^ d =
          ((r : ℕ) : ZMod M) ^ d +
            (d : ZMod M) * (N : ZMod M) * ((r : ℕ) : ZMod M) ^ (d - 1) := fun r _ => by
      rw [Nat.cast_add]
      exact add_pow_of_sq_zero _ _ hN2 d (by omega)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpart : (∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod M) ^ d) +
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ d) =
      ∑ r ∈ Ico 1 N, ((r : ℕ) : ZMod M) ^ d := by
    have hnot : (Ico 1 N).filter Odd = (Ico 1 N).filter (fun r => ¬ Even r) := by
      ext r; simp [Nat.not_even_iff_odd]
    rw [hnot]
    exact Finset.sum_filter_add_sum_filter_not (Ico 1 N) Even _
  have htot : (2 : ZMod M) ^ d * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) =
      (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod M) ^ d) +
      (d : ZMod M) * (N : ZMod M) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod M) ^ (d - 1) := by
    rw [hmul2, hsplit, heven, hodd, ← add_assoc, hpart]
  linear_combination htot

private lemma mul_pow_eq_zero_iff (p a b c : ℕ) (hp : p.Prime) (hc : a + b = c) (x : ZMod (p ^ c)) :
    (p : ZMod (p ^ c)) ^ a * x = 0 ↔
      ZMod.castHom (pow_dvd_pow p (by omega : b ≤ c)) (ZMod (p ^ b)) x = 0 := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hpow : p ^ c = p ^ a * p ^ b := by rw [← hc, pow_add]
  constructor
  · intro h
    have h' : p ^ a * p ^ b ∣ p ^ a * x.val := hpow ▸ h
    exact (mul_dvd_mul_iff_left (pow_ne_zero a hp.ne_zero)).mp h'
  · intro h
    have h' : p ^ a * p ^ b ∣ p ^ a * x.val := mul_dvd_mul_left (p ^ a) h
    exact (dvd_of_eq hpow).trans h'

private lemma inv_sum_pow2_zero (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hh4 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnil4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hpair : ∀ k ∈ Ico 1 p,
      ((k : ZMod (p ^ 4)))⁻¹ + (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹ =
        -(p : ZMod (p ^ 4)) * ((k : ZMod (p ^ 4)))⁻¹ ^ 2 -
          (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)))⁻¹ ^ 3 -
          (p : ZMod (p ^ 4)) ^ 3 * ((k : ZMod (p ^ 4)))⁻¹ ^ 4 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hpk : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
    have hka : (k : ZMod (p ^ 4)) * ((k : ZMod (p ^ 4)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk)
    have hkb : ((p - k : ℕ) : ZMod (p ^ 4)) * (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 (p - k) hp hpk)
    have hsum : (k : ZMod (p ^ 4)) + ((p - k : ℕ) : ZMod (p ^ 4)) = (p : ZMod (p ^ 4)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    set a := ((k : ZMod (p ^ 4)))⁻¹
    set b := (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹
    set P := (p : ZMod (p ^ 4))
    have hba : ((p - k : ℕ) : ZMod (p ^ 4)) = P - (k : ZMod (p ^ 4)) := eq_sub_of_add_eq' hsum
    have hb_eq : b = -a - P * a ^ 2 - P ^ 2 * a ^ 3 - P ^ 3 * a ^ 4 := by
      have hmul : ((p - k : ℕ) : ZMod (p ^ 4)) * (-a - P * a ^ 2 - P ^ 2 * a ^ 3 - P ^ 3 * a ^ 4) = 1 := by
        rw [hba]
        linear_combination (1 + P * a + P ^ 2 * a ^ 2 + P ^ 3 * a ^ 3) * hka - a ^ 4 * hnil4
      linear_combination (-a - P * a ^ 2 - P ^ 2 * a ^ 3 - P ^ 3 * a ^ 4) * hkb - b * hmul
    rw [hb_eq]
    ring
  have h2sum : ∑ k ∈ Ico 1 p,
      (((k : ZMod (p ^ 4)))⁻¹ + (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹) = 0 := by
    rw [Finset.sum_add_distrib, hh4, zero_add]
    have href : ∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 4)))⁻¹ =
        ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq; obtain ⟨_, _⟩ := mem_Ico.mp hk₁; obtain ⟨_, _⟩ := mem_Ico.mp hk₂; omega
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact ⟨p - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [href, hh4]
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h2sum
  -- Show ∑ k⁻⁴ ≡ 0 mod p (so P^3 * ∑ k⁻⁴ = 0 in ZMod (p^4))
  have hsum4_modp : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 4)) (ZMod (p ^ 1))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4) = 0 := by
    have hsum4_p : ZMod.castHom (show p ∣ p ^ 4 from ⟨p ^ 3, by ring⟩) (ZMod p)
        (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4) = 0 := by
      rw [map_sum]
      have hpow : ∀ k ∈ Ico 1 p,
          ZMod.castHom (show p ∣ p ^ 4 from ⟨p ^ 3, by ring⟩) (ZMod p) (((k : ZMod (p ^ 4)))⁻¹ ^ 4) =
            ((k : ℕ) : ZMod p) ^ (p - 5) := by
        intro k hk
        obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
        rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
          (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk)]
        have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).mp h0)
          omega
        have h4 : ((k : ℕ) : ZMod p) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5) = 1 := by
          rw [← pow_add, show 4 + (p - 5) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hk_ne]
        calc ((k : ZMod p))⁻¹ ^ 4 = ((k : ZMod p))⁻¹ ^ 4 * (((k : ℕ) : ZMod p) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5)) := by
              rw [h4, mul_one]
          _ = (((k : ℕ) : ZMod p) * ((k : ZMod p))⁻¹) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5) := by ring
          _ = ((k : ℕ) : ZMod p) ^ (p - 5) := by rw [mul_inv_cancel₀ hk_ne, one_pow, one_mul]
      rw [Finset.sum_congr rfl hpow]
      simp_rw [← Nat.cast_pow]
      rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
      exact dvd_sum_pow p hp (p - 5) (by omega) (by omega)
    have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
    set S := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4
    rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff] at hsum4_p
    rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    exact hsum4_p
  have hp3_sum4 : (p : ZMod (p ^ 4)) ^ 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 4 = 0 :=
    OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pow_mul_eq_zero_of_castHom hp.pos (a := 1) (c := 3) (b := 4) rfl _ hsum4_modp
  -- Show ∑ k⁻³ ≡ 0 mod p^2 (so P^2 * ∑ k⁻³ = 0 in ZMod (p^4))
  have hsum3_modp2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 3) = 0 := by
    rw [map_sum]
    have hcast3 : ∑ k ∈ Ico 1 p,
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 4)) (ZMod (p ^ 2)) (((k : ZMod (p ^ 4)))⁻¹ ^ 3) =
        ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
        (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk)]
    rw [hcast3]
    have hnil2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hpair2 : ∀ k ∈ Ico 1 p,
        ((k : ZMod (p ^ 2)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 3 =
          -(3 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)))⁻¹ ^ 4) := by
      intro k hk
      obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
      have hpk : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
      have hka : (k : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 k hp hk)
      have hkb : ((p - k : ℕ) : ZMod (p ^ 2)) * (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 (p - k) hp hpk)
      have hsum : (k : ZMod (p ^ 2)) + ((p - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      set a := ((k : ZMod (p ^ 2)))⁻¹
      set b := (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹
      set P := (p : ZMod (p ^ 2))
      have hba : ((p - k : ℕ) : ZMod (p ^ 2)) = P - (k : ZMod (p ^ 2)) := eq_sub_of_add_eq' hsum
      have hb_eq : b = -a - P * a ^ 2 := by
        have hmul : ((p - k : ℕ) : ZMod (p ^ 2)) * (-a - P * a ^ 2) = 1 := by
          rw [hba]; linear_combination (1 + P * a) * hka - a ^ 2 * hnil2
        linear_combination (-a - P * a ^ 2) * hkb - b * hmul
      rw [hb_eq]
      linear_combination (-3 * a ^ 5 - P * a ^ 6) * hnil2
    have h2 : (2 : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3 =
        -(3 * ((p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4)) := by
      have href' : ∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 3 =
          ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3 := by
        refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk; exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq; obtain ⟨_, _⟩ := mem_Ico.mp hk₁; obtain ⟨_, _⟩ := mem_Ico.mp hk₂; omega
        · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact ⟨p - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      calc (2 : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3
          = (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 3) +
              (∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 3) := by rw [href', two_mul]
        _ = ∑ k ∈ Ico 1 p, (((k : ZMod (p ^ 2)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 3) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ k ∈ Ico 1 p, -(3 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)))⁻¹ ^ 4) :=
            Finset.sum_congr rfl hpair2
        _ = -(3 * ((p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4)) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
    have hsum4_p : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
        (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4) = 0 := by
      have h0 : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p)
          (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4) = 0 := by
        rw [map_sum]
        have hpow : ∀ k ∈ Ico 1 p,
            ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) (((k : ZMod (p ^ 2)))⁻¹ ^ 4) =
              ((k : ℕ) : ZMod p) ^ (p - 5) := by
          intro k hk
          obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
          rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
            (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 k hp hk)]
          have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
            intro h0; have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).mp h0); omega
          have h4 : ((k : ℕ) : ZMod p) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5) = 1 := by
            rw [← pow_add, show 4 + (p - 5) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hk_ne]
          calc ((k : ZMod p))⁻¹ ^ 4 = ((k : ZMod p))⁻¹ ^ 4 * (((k : ℕ) : ZMod p) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5)) := by
                rw [h4, mul_one]
            _ = (((k : ℕ) : ZMod p) * ((k : ZMod p))⁻¹) ^ 4 * ((k : ℕ) : ZMod p) ^ (p - 5) := by ring
            _ = ((k : ℕ) : ZMod p) ^ (p - 5) := by rw [mul_inv_cancel₀ hk_ne, one_pow, one_mul]
        rw [Finset.sum_congr rfl hpow]
        simp_rw [← Nat.cast_pow]
        rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
        exact dvd_sum_pow p hp (p - 5) (by omega) (by omega)
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      set S := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4
      rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff] at h0
      rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
      exact h0
    have hp_sum4_0 : (p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4 = 0 := by
      simpa only [pow_one] using
        OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pow_mul_eq_zero_of_castHom hp.pos (a := 1) (c := 1) (b := 2) rfl _ hsum4_p
    rw [hp_sum4_0, mul_zero, neg_zero] at h2
    have hu2 : IsUnit (2 : ZMod (p ^ 2)) := by
      change IsUnit ((2 : ℕ) : ZMod (p ^ 2))
      exact OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 2 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
    exact hu2.mul_left_cancel (h2.trans (mul_zero (2 : ZMod (p ^ 2))).symm)
  have hp2_sum3 : (p : ZMod (p ^ 4)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 3 = 0 :=
    OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pow_mul_eq_zero_of_castHom hp.pos (a := 2) (c := 2) (b := 4) rfl _ hsum3_modp2
  have hp_sum2 : (p : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 = 0 := by
    linear_combination -h2sum - hp2_sum3 - hp3_sum4
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2) = 0 := by
    have h1 : (p : ZMod (p ^ 4)) ^ 1 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 4)))⁻¹ ^ 2 = 0 := by
      simpa using hp_sum2
    exact (mul_pow_eq_zero_iff p 1 3 4 hp rfl _).mp h1
  rw [map_sum] at hcast
  rw [← hcast]
  refine (Finset.sum_congr rfl fun k hk => ?_).symm
  rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
    (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 4 k hp hk)]

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp7 hh4
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_p2 : Odd (p ^ 2) := hodd_p.pow
  have h2zero : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 2 = 0 := inv_sum_pow2_zero p hp hp7 hh4
  set d1 := p - 3
  set d2 := 2 * p - 4
  set d3 := 3 * p - 5
  have hpow2 : ∀ k ∈ Ico 1 p,
      ((k : ZMod (p ^ 3)))⁻¹ ^ 2 =
        3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d1 - 3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d2 +
          ((k : ℕ) : ZMod (p ^ 3)) ^ d3 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hka : (k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 k hp hk)
    set t : ZMod (p ^ 3) := ((k : ℕ) : ZMod (p ^ 3)) ^ (p - 1)
    have htm1 : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) (t - 1) = 0 := by
      rw [map_sub, map_one, map_pow, map_natCast]
      have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).mp h0); omega
      rw [ZMod.pow_card_sub_one_eq_one hk_ne, sub_self]
    have htcube : (t - 1) ^ 3 = 0 := by
      have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (t - 1), map_natCast, ZMod.natCast_eq_zero_iff] at htm1
      rw [← ZMod.natCast_zmod_val (t - 1), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd htm1 3
    have hmul : ((k : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d1 - 3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d2 +
          ((k : ℕ) : ZMod (p ^ 3)) ^ d3) = 1 := by
      have h1 : ((k : ℕ) : ZMod (p ^ 3)) ^ 2 * ((k : ℕ) : ZMod (p ^ 3)) ^ d1 = t := by
        rw [← pow_add, show 2 + d1 = p - 1 by omega]
      have h2 : ((k : ℕ) : ZMod (p ^ 3)) ^ 2 * ((k : ℕ) : ZMod (p ^ 3)) ^ d2 = t ^ 2 := by
        rw [← pow_add, ← pow_mul, show 2 + d2 = (p - 1) * 2 by omega]
      have h3 : ((k : ℕ) : ZMod (p ^ 3)) ^ 2 * ((k : ℕ) : ZMod (p ^ 3)) ^ d3 = t ^ 3 := by
        rw [← pow_add, ← pow_mul, show 2 + d3 = (p - 1) * 3 by omega]
      linear_combination 3 * h1 - 3 * h2 + h3 + htcube
    have hk2a : ((k : ZMod (p ^ 3)))⁻¹ ^ 2 * ((k : ℕ) : ZMod (p ^ 3)) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, hka, one_pow]
    calc ((k : ZMod (p ^ 3)))⁻¹ ^ 2
        = ((k : ZMod (p ^ 3)))⁻¹ ^ 2 * (((k : ℕ) : ZMod (p ^ 3)) ^ 2 *
            (3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d1 - 3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d2 +
              ((k : ℕ) : ZMod (p ^ 3)) ^ d3)) := by rw [hmul, mul_one]
      _ = 3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d1 - 3 * ((k : ℕ) : ZMod (p ^ 3)) ^ d2 +
            ((k : ℕ) : ZMod (p ^ 3)) ^ d3 := by rw [← mul_assoc, hk2a, one_mul]
  rw [Finset.sum_congr rfl hpow2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at h2zero
  -- Parity and coprimality facts for d1, d2, d3
  have hd1_even : Even d1 := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨k - 1, by omega⟩
  have hd2_even : Even d2 := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨2 * k - 1, by omega⟩
  have hd3_even : Even d3 := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨3 * k - 1, by omega⟩
  have hcop_d1_1 : Nat.Coprime (d1 + 1) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hcop_d2_1 : Nat.Coprime (d2 + 1) p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' : p ∣ 2 * p - 3 := by rwa [show d2 + 1 = 2 * p - 3 by omega] at hd
    have h2 : p ∣ 2 * p - (2 * p - 3) := Nat.dvd_sub (dvd_mul_left p 2) hd'
    have h3 : p ∣ 3 := by rwa [show 2 * p - (2 * p - 3) = 3 by omega] at h2
    have := Nat.le_of_dvd (by decide) h3; omega
  have hcop_d3_1 : Nat.Coprime (d3 + 1) p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' : p ∣ 3 * p - 4 := by rwa [show d3 + 1 = 3 * p - 4 by omega] at hd
    have h2 : p ∣ 3 * p - (3 * p - 4) := Nat.dvd_sub (dvd_mul_left p 3) hd'
    have h4 : p ∣ 4 := by rwa [show 3 * p - (3 * p - 4) = 4 by omega] at h2
    have := Nat.le_of_dvd (by decide) h4; omega
  have hcop_d1_2 : Nat.Coprime (bernoulli (d1 - 2)).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp (d1 - 2) (by obtain ⟨k, hk⟩ := hodd_p; exact ⟨k - 2, by omega⟩) ?_
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hcop_d2_2 : Nat.Coprime (bernoulli (d2 - 2)).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp (d2 - 2) (by obtain ⟨k, hk⟩ := hodd_p; exact ⟨2 * k - 2, by omega⟩) ?_
    intro ⟨t, ht⟩
    rcases le_or_gt t 1 with h | h
    · have := Nat.mul_le_mul_left (p - 1) h; omega
    · have := Nat.mul_le_mul_left (p - 1) (show 2 ≤ t by omega); omega
  have hcop_d3_2 : Nat.Coprime (bernoulli (d3 - 2)).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp (d3 - 2) (by obtain ⟨k, hk⟩ := hodd_p; exact ⟨3 * k - 2, by omega⟩) ?_
    intro ⟨t, ht⟩
    rcases le_or_gt t 2 with h | h
    · have := Nat.mul_le_mul_left (p - 1) h; omega
    · have := Nat.mul_le_mul_left (p - 1) (show 3 ≤ t by omega); omega
  have hB1_cop : Nat.Coprime (bernoulli d1).den p :=
    coprime_bernoulli_den_of_not_dvd p hp d1 hd1_even (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hB2_cop : Nat.Coprime (bernoulli d2).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp d2 hd2_even ?_
    intro ⟨t, ht⟩
    rcases le_or_gt t 1 with h | h
    · have := Nat.mul_le_mul_left (p - 1) h; omega
    · have := Nat.mul_le_mul_left (p - 1) (show 2 ≤ t by omega); omega
  have hB3_cop : Nat.Coprime (bernoulli d3).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp d3 hd3_even ?_
    intro ⟨t, ht⟩
    rcases le_or_gt t 2 with h | h
    · have := Nat.mul_le_mul_left (p - 1) h; omega
    · have := Nat.mul_le_mul_left (p - 1) (show 3 ≤ t by omega); omega
  -- Step 1: Faulhaber at n = p mod p^3 gives 3*B_d1 - 3*B_d2 + B_d3 = 0 in ZMod (p^2)
  have hf1 := faulhaber_even_mod_cube p d1 hp (by omega) hd1_even (by omega) hcop_d1_1 hcop_d1_2
  have hf2 := faulhaber_even_mod_cube p d2 hp (by omega) hd2_even (by omega) hcop_d2_1 hcop_d2_2
  have hf3 := faulhaber_even_mod_cube p d3 hp (by omega) hd3_even (by omega) hcop_d3_1 hcop_d3_2
  set b1_n : ZMod (p ^ 2) := ((bernoulli d1).num : ZMod (p ^ 2))
  set b2_n : ZMod (p ^ 2) := ((bernoulli d2).num : ZMod (p ^ 2))
  set b3_n : ZMod (p ^ 2) := ((bernoulli d3).num : ZMod (p ^ 2))
  set b1_d : ZMod (p ^ 2) := ((bernoulli d1).den : ZMod (p ^ 2))
  set b2_d : ZMod (p ^ 2) := ((bernoulli d2).den : ZMod (p ^ 2))
  set b3_d : ZMod (p ^ 2) := ((bernoulli d3).den : ZMod (p ^ 2))
  have hB_rel3 : (p : ZMod (p ^ 3)) *
      (3 * ((bernoulli d1).num : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) -
       3 * ((bernoulli d2).num : ZMod (p ^ 3)) * ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) +
       ((bernoulli d3).num : ZMod (p ^ 3)) * ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3))) = 0 := by
    linear_combination
      ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) * h2zero +
      3 * ((bernoulli d2).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) * hf1.symm -
      3 * ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) * hf2.symm +
      ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3)) * hf3.symm
  have hB_rel2 : 3 * b1_n * b2_d * b3_d - 3 * b2_n * b1_d * b3_d + b3_n * b1_d * b2_d = 0 := by
    have h1 : (p : ZMod (p ^ 3)) ^ 1 *
        (3 * ((bernoulli d1).num : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) -
         3 * ((bernoulli d2).num : ZMod (p ^ 3)) * ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d3).den : ZMod (p ^ 3)) +
         ((bernoulli d3).num : ZMod (p ^ 3)) * ((bernoulli d1).den : ZMod (p ^ 3)) * ((bernoulli d2).den : ZMod (p ^ 3))) = 0 := by
      simpa using hB_rel3
    have h0 := (mul_pow_eq_zero_iff p 1 2 3 hp rfl _).mp h1
    simpa [b1_n, b2_n, b3_n, b1_d, b2_d, b3_d, map_add, map_sub, map_mul, map_ofNat, map_intCast, map_natCast] using h0
  -- Step 2: Voronoi at N = p^2 mod p^4 + Faulhaber at n = p^2 mod p^4
  have vor_p2 : ∀ d : ℕ, Even d → 4 ≤ d → Nat.Coprime (d + 1) p →
      (((2 : ZMod (p ^ 2)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 2)) =
        (d : ZMod (p ^ 2)) * ((bernoulli d).den : ZMod (p ^ 2)) *
          ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d - 1) := by
    intro d hde hd4 hcd1
    have hfd := faulhaber_even_sq_mod_p4 p d hp (by omega) hde hd4 hcd1
    have hvd4 := voronoi_two_sum (p ^ 2) (p ^ 4) d (by ring) hodd_p2 (by nlinarith) (by omega)
    have hcomb : (p : ZMod (p ^ 4)) ^ 2 *
        ((((2 : ZMod (p ^ 4)) ^ d) - 1) * ((bernoulli d).num : ZMod (p ^ 4)) -
          (d : ZMod (p ^ 4)) * ((bernoulli d).den : ZMod (p ^ 4)) *
            ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 4)) ^ (d - 1)) = 0 := by
      have hfd' : ((bernoulli d).den : ZMod (p ^ 4)) * ∑ k ∈ Ico 1 (p ^ 2), ((k : ℕ) : ZMod (p ^ 4)) ^ d =
          (p : ZMod (p ^ 4)) ^ 2 * ((bernoulli d).num : ZMod (p ^ 4)) := by
        simpa [Nat.cast_pow] using hfd
      have hvd' : (((2 : ZMod (p ^ 4)) ^ d) - 1) * ∑ k ∈ Ico 1 (p ^ 2), ((k : ℕ) : ZMod (p ^ 4)) ^ d =
          (d : ZMod (p ^ 4)) * (p : ZMod (p ^ 4)) ^ 2 *
            ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 4)) ^ (d - 1) := by
        simpa [Nat.cast_pow] using hvd4
      linear_combination (((2 : ZMod (p ^ 4)) ^ d) - 1) * hfd'.symm +
        ((bernoulli d).den : ZMod (p ^ 4)) * hvd'
    have h0 := (mul_pow_eq_zero_iff p 2 2 4 hp rfl _).mp hcomb
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_intCast, map_natCast, map_sum] at h0
    exact sub_eq_zero.mp h0
  have hv1 := vor_p2 d1 hd1_even (by omega) hcop_d1_1
  have hv2 := vor_p2 d2 hd2_even (by omega) hcop_d2_1
  have hv3 := vor_p2 d3 hd3_even (by omega) hcop_d3_1
  -- Units in ZMod (p^2) for d1, d2, d3, b1_d, b2_d, b3_d
  have hunit_nat : ∀ n : ℕ, Nat.Coprime n p → IsUnit (n : ZMod (p ^ 2)) := fun n hc =>
    (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr (hc.pow_right 2)
  have hu_b1d : IsUnit b1_d := hunit_nat _ hB1_cop
  have hu_b2d : IsUnit b2_d := hunit_nat _ hB2_cop
  have hu_b3d : IsUnit b3_d := hunit_nat _ hB3_cop
  have hd1_cop : Nat.Coprime d1 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hd2_cop : Nat.Coprime d2 p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' : p ∣ 2 * p - 4 := hd
    have h2 : p ∣ 2 * p - (2 * p - 4) := Nat.dvd_sub (dvd_mul_left p 2) hd'
    have h4 : p ∣ 4 := by rwa [show 2 * p - (2 * p - 4) = 4 by omega] at h2
    have := Nat.le_of_dvd (by decide) h4; omega
  have hd3_cop : Nat.Coprime d3 p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' : p ∣ 3 * p - 5 := hd
    have h2 : p ∣ 3 * p - (3 * p - 5) := Nat.dvd_sub (dvd_mul_left p 3) hd'
    have h5 : p ∣ 5 := by rwa [show 3 * p - (3 * p - 5) = 5 by omega] at h2
    have := Nat.le_of_dvd (by decide) h5; omega
  have hu_d1 : IsUnit (d1 : ZMod (p ^ 2)) := hunit_nat d1 hd1_cop
  have hu_d2 : IsUnit (d2 : ZMod (p ^ 2)) := hunit_nat d2 hd2_cop
  have hu_d3 : IsUnit (d3 : ZMod (p ^ 2)) := hunit_nat d3 hd3_cop
  -- Define x_i = B_{d_i} / d_i in ZMod (p^2) using inverses of units
  let x1 : ZMod (p ^ 2) := b1_n * (↑(hu_d1.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b1d.unit⁻¹) : ZMod (p ^ 2))
  let x2 : ZMod (p ^ 2) := b2_n * (↑(hu_d2.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b2d.unit⁻¹) : ZMod (p ^ 2))
  let x3 : ZMod (p ^ 2) := b3_n * (↑(hu_d3.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b3d.unit⁻¹) : ZMod (p ^ 2))
  have hx1_eq : (d1 : ZMod (p ^ 2)) * b1_d * x1 = b1_n := by
    dsimp only [x1]
    have h1 : (d1 : ZMod (p ^ 2)) * (↑(hu_d1.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_d1.mul_val_inv
    have h2 : b1_d * (↑(hu_b1d.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_b1d.mul_val_inv
    calc (d1 : ZMod (p ^ 2)) * b1_d * (b1_n * (↑(hu_d1.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b1d.unit⁻¹) : ZMod (p ^ 2)))
        = b1_n * ((d1 : ZMod (p ^ 2)) * (↑(hu_d1.unit⁻¹) : ZMod (p ^ 2))) * (b1_d * (↑(hu_b1d.unit⁻¹) : ZMod (p ^ 2))) := by ring
      _ = b1_n := by rw [h1, h2, mul_one, mul_one]
  have hx2_eq : (d2 : ZMod (p ^ 2)) * b2_d * x2 = b2_n := by
    dsimp only [x2]
    have h1 : (d2 : ZMod (p ^ 2)) * (↑(hu_d2.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_d2.mul_val_inv
    have h2 : b2_d * (↑(hu_b2d.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_b2d.mul_val_inv
    calc (d2 : ZMod (p ^ 2)) * b2_d * (b2_n * (↑(hu_d2.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b2d.unit⁻¹) : ZMod (p ^ 2)))
        = b2_n * ((d2 : ZMod (p ^ 2)) * (↑(hu_d2.unit⁻¹) : ZMod (p ^ 2))) * (b2_d * (↑(hu_b2d.unit⁻¹) : ZMod (p ^ 2))) := by ring
      _ = b2_n := by rw [h1, h2, mul_one, mul_one]
  have hx3_eq : (d3 : ZMod (p ^ 2)) * b3_d * x3 = b3_n := by
    dsimp only [x3]
    have h1 : (d3 : ZMod (p ^ 2)) * (↑(hu_d3.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_d3.mul_val_inv
    have h2 : b3_d * (↑(hu_b3d.unit⁻¹) : ZMod (p ^ 2)) = 1 := hu_b3d.mul_val_inv
    calc (d3 : ZMod (p ^ 2)) * b3_d * (b3_n * (↑(hu_d3.unit⁻¹) : ZMod (p ^ 2)) * (↑(hu_b3d.unit⁻¹) : ZMod (p ^ 2)))
        = b3_n * ((d3 : ZMod (p ^ 2)) * (↑(hu_d3.unit⁻¹) : ZMod (p ^ 2))) * (b3_d * (↑(hu_b3d.unit⁻¹) : ZMod (p ^ 2))) := by ring
      _ = b3_n := by rw [h1, h2, mul_one, mul_one]
  set S1 := ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d1 - 1)
  set S2 := ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d2 - 1)
  set S3 := ∑ r ∈ (Ico 1 (p ^ 2)).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d3 - 1)
  have hvx1 : (((2 : ZMod (p ^ 2)) ^ d1) - 1) * x1 = S1 := by
    apply (hu_d1.mul hu_b1d).mul_left_cancel
    calc ((d1 : ZMod (p ^ 2)) * b1_d) * ((((2 : ZMod (p ^ 2)) ^ d1) - 1) * x1)
        = (((2 : ZMod (p ^ 2)) ^ d1) - 1) * ((d1 : ZMod (p ^ 2)) * b1_d * x1) := by ring
      _ = (((2 : ZMod (p ^ 2)) ^ d1) - 1) * b1_n := by rw [hx1_eq]
      _ = (d1 : ZMod (p ^ 2)) * b1_d * S1 := hv1
  have hvx2 : (((2 : ZMod (p ^ 2)) ^ d2) - 1) * x2 = S2 := by
    apply (hu_d2.mul hu_b2d).mul_left_cancel
    calc ((d2 : ZMod (p ^ 2)) * b2_d) * ((((2 : ZMod (p ^ 2)) ^ d2) - 1) * x2)
        = (((2 : ZMod (p ^ 2)) ^ d2) - 1) * ((d2 : ZMod (p ^ 2)) * b2_d * x2) := by ring
      _ = (((2 : ZMod (p ^ 2)) ^ d2) - 1) * b2_n := by rw [hx2_eq]
      _ = (d2 : ZMod (p ^ 2)) * b2_d * S2 := hv2
  have hvx3 : (((2 : ZMod (p ^ 2)) ^ d3) - 1) * x3 = S3 := by
    apply (hu_d3.mul hu_b3d).mul_left_cancel
    calc ((d3 : ZMod (p ^ 2)) * b3_d) * ((((2 : ZMod (p ^ 2)) ^ d3) - 1) * x3)
        = (((2 : ZMod (p ^ 2)) ^ d3) - 1) * ((d3 : ZMod (p ^ 2)) * b3_d * x3) := by ring
      _ = (((2 : ZMod (p ^ 2)) ^ d3) - 1) * b3_n := by rw [hx3_eq]
      _ = (d3 : ZMod (p ^ 2)) * b3_d * S3 := hv3
  -- Step 3: Second difference S3 - 2*S2 + S1 = 0 in ZMod (p^2) and first difference S3 - S2 = 0 mod p
  have hS_diff2 : S3 - 2 * S2 + S1 = 0 := by
    dsimp only [S1, S2, S3]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    by_cases hpr : p ∣ r
    · obtain ⟨t, rfl⟩ := hpr
      have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hpow0 : ∀ e : ℕ, 2 ≤ e → ((p * t : ℕ) : ZMod (p ^ 2)) ^ e = 0 := fun e he => by
        rw [Nat.cast_mul, mul_pow, show e = 2 + (e - 2) by omega, pow_add, hp2, zero_mul, zero_mul]
      rw [hpow0 (d3 - 1) (by omega), hpow0 (d2 - 1) (by omega), hpow0 (d1 - 1) (by omega)]
      ring
    · have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := by
        intro h0; exact hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
      set u : ZMod (p ^ 2) := ((r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) - 1
      have hu_p : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) u = 0 := by
        rw [map_sub, map_one, map_pow, map_natCast, ZMod.pow_card_sub_one_eq_one hr_ne, sub_self]
      have hu_sq : u ^ 2 = 0 := by
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
        rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.natCast_eq_zero_iff] at hu_p
        rw [← ZMod.natCast_zmod_val u, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow_of_dvd hu_p 2
      have h2 : ((r : ℕ) : ZMod (p ^ 2)) ^ (d2 - 1) =
          ((r : ℕ) : ZMod (p ^ 2)) ^ (d1 - 1) * (u + 1) := by
        rw [show u + 1 = ((r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) by ring, ← pow_add,
          show (d1 - 1) + (p - 1) = d2 - 1 by omega]
      have h3 : ((r : ℕ) : ZMod (p ^ 2)) ^ (d3 - 1) =
          ((r : ℕ) : ZMod (p ^ 2)) ^ (d1 - 1) * (u + 1) ^ 2 := by
        rw [show u + 1 = ((r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) by ring, ← pow_mul, ← pow_add,
          show (d1 - 1) + (p - 1) * 2 = d3 - 1 by omega]
      rw [h2, h3]
      linear_combination ((r : ℕ) : ZMod (p ^ 2)) ^ (d1 - 1) * hu_sq
  let φ := ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p)
  have hS_diff1 : φ (S3 - S2) = 0 := by
    dsimp only [S2, S3]
    rw [map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [map_pow, map_natCast]
    by_cases hpr : p ∣ r
    · have hr0 : ((r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff r p).mpr hpr
      rw [hr0, zero_pow (by omega), zero_pow (by omega), sub_self]
    · have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := by
        intro h0; exact hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
      rw [show d3 - 1 = (d2 - 1) + (p - 1) by omega, pow_add, ZMod.pow_card_sub_one_eq_one hr_ne,
        mul_one, sub_self]
  -- Step 4: Deduce Kummer order-2 congruence x3 - 2*x2 + x1 = 0 in ZMod (p^2)
  set c : ZMod (p ^ 2) := (2 : ZMod (p ^ 2)) ^ d1
  set w : ZMod (p ^ 2) := (2 : ZMod (p ^ 2)) ^ (p - 1) - 1
  have h2_ne_p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hw_p : φ w = 0 := by
    dsimp only [w, φ]
    rw [map_sub, map_one, map_pow, map_ofNat, ZMod.pow_card_sub_one_eq_one h2_ne_p, sub_self]
  have hw_sq : w ^ 2 = 0 := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff] at hw_p
    rw [← ZMod.natCast_zmod_val w, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hw_p 2
  have hc2 : (2 : ZMod (p ^ 2)) ^ d2 = c * (1 + w) := by
    rw [show 1 + w = (2 : ZMod (p ^ 2)) ^ (p - 1) by ring, ← pow_add, show d1 + (p - 1) = d2 by omega]
  have hc3 : (2 : ZMod (p ^ 2)) ^ d3 = c * (1 + 2 * w) := by
    have h1 : (2 : ZMod (p ^ 2)) ^ d3 = c * (1 + w) ^ 2 := by
      rw [show 1 + w = (2 : ZMod (p ^ 2)) ^ (p - 1) by ring, ← pow_mul, ← pow_add,
        show d1 + (p - 1) * 2 = d3 by omega]
    rw [h1]
    linear_combination c * hw_sq
  have hcm1_ne_p : φ (c - 1) ≠ 0 := by
    intro h0
    have h4 : (4 : ZMod p) * φ (c - 1) = 1 - 4 := by
      dsimp only [c, φ]
      rw [map_sub, map_one, map_pow, map_ofNat, mul_sub, mul_one,
        show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, ← pow_add,
        show 2 + d1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h2_ne_p]
    rw [h0, mul_zero] at h4
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h4
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    omega
  have hx32_p : φ (x3 - x2) = 0 := by
    have h1 : φ (c - 1) * φ (x3 - x2) = 0 := by
      have hdiff : S3 - S2 = (c * (1 + 2 * w) - 1) * x3 - (c * (1 + w) - 1) * x2 := by
        rw [← hvx3, ← hvx2, hc3, hc2]
      have hmap := congrArg φ hdiff
      rw [hS_diff1] at hmap
      simp only [map_sub, map_mul, map_add, map_one, map_ofNat, hw_p, mul_zero, add_zero, mul_one] at hmap
      rw [map_sub, map_sub, map_one]
      linear_combination -hmap
    exact (mul_eq_zero.mp h1).resolve_left hcm1_ne_p
  have hw_x32 : w * (x3 - x2) = 0 := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff] at hw_p
    rw [← ZMod.natCast_zmod_val (x3 - x2), map_natCast, ZMod.natCast_eq_zero_iff] at hx32_p
    rw [← ZMod.natCast_zmod_val w, ← ZMod.natCast_zmod_val (x3 - x2), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    have hd : p * p ∣ w.val * (x3 - x2).val := mul_dvd_mul hw_p hx32_p
    rwa [← sq] at hd
  have hkummer_mul : (c - 1) * (x3 - 2 * x2 + x1) = 0 := by
    have hsub : S3 - 2 * S2 + S1 =
        (c * (1 + 2 * w) - 1) * x3 - 2 * (c * (1 + w) - 1) * x2 + (c - 1) * x1 := by
      rw [← hvx3, ← hvx2, ← hvx1, hc3, hc2]
      ring
    rw [hS_diff2] at hsub
    linear_combination -hsub - 2 * c * hw_x32
  have hu_cm1 : IsUnit (c - 1) := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (c - 1), ZMod.isUnit_iff_coprime]
    refine ((hp.coprime_iff_not_dvd.mpr ?_).symm).pow_right 2
    intro hdvd
    apply hcm1_ne_p
    rw [← ZMod.natCast_zmod_val (c - 1), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hkummer : x3 - 2 * x2 + x1 = 0 := hu_cm1.mul_left_cancel (hkummer_mul.trans (mul_zero _).symm)
  -- Step 5: Eliminate x3 from 3*d1*x1 - 3*d2*x2 + d3*x3 = 0
  have hB_in_x : (3 * (d1 : ZMod (p ^ 2)) * x1 - 3 * (d2 : ZMod (p ^ 2)) * x2 + (d3 : ZMod (p ^ 2)) * x3) = 0 := by
    apply (hu_b1d.mul (hu_b2d.mul hu_b3d)).mul_left_cancel
    rw [mul_zero]
    rw [← hx1_eq, ← hx2_eq, ← hx3_eq] at hB_rel2
    linear_combination hB_rel2
  have hfinal_x : 4 * x1 - 2 * x2 = 0 := by
    have hcoeff1 : (3 * (d1 : ZMod (p ^ 2)) - (d3 : ZMod (p ^ 2))) = -4 := by
      have : ((3 * d1 + 4 : ℕ) : ZMod (p ^ 2)) = ((d3 : ℕ) : ZMod (p ^ 2)) := by
        congr 1; omega
      push_cast at this
      linear_combination this
    have hcoeff2 : (-3 * (d2 : ZMod (p ^ 2)) + 2 * (d3 : ZMod (p ^ 2))) = 2 := by
      have : ((2 * d3 : ℕ) : ZMod (p ^ 2)) = ((3 * d2 + 2 : ℕ) : ZMod (p ^ 2)) := by
        congr 1; omega
      push_cast at this
      linear_combination this
    linear_combination -hB_in_x + (d3 : ZMod (p ^ 2)) * hkummer + x1 * hcoeff1 + x2 * hcoeff2
  -- Multiply by (p - 2) * d1 * b1_d * b2_d (note d2 = 2 * (p - 2))
  have hgoal_zmod :
      ((4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
    have hd2_2 : (d2 : ZMod (p ^ 2)) = 2 * ((p - 2 : ℕ) : ZMod (p ^ 2)) := by
      have : d2 = 2 * (p - 2) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    change 4 * ((p - 2 : ℕ) : ZMod (p ^ 2)) * b1_n * b2_d - (d1 : ZMod (p ^ 2)) * b2_n * b1_d = 0
    rw [← hx1_eq, ← hx2_eq, hd2_2]
    linear_combination ((p - 2 : ℕ) : ZMod (p ^ 2)) * (d1 : ZMod (p ^ 2)) * b1_d * b2_d * hfinal_x
  have hdvd_nat : ((p ^ 2 : ℕ) : ℤ) ∣
      4 * ((p - 2 : ℕ) : ℤ) * (bernoulli (p - 3)).num * ((bernoulli (2 * p - 4)).den : ℤ) -
        ((p - 3 : ℕ) : ℤ) * (bernoulli (2 * p - 4)).num * ((bernoulli (p - 3)).den : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hgoal_zmod
  simpa using hdvd_nat
