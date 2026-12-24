import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Bernoulli

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246133.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a246133.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)

/-!
# Proof of oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2 (Glaisher 1900, both directions)

For every prime `p ≥ 11`, `∑_{k=1}^{p-1} (k : ZMod (p ^ 3))⁻¹ ^ 3 = 0` if and only if
`(p : ℤ) ∣ (bernoulli (p - 5)).num`. The two directions are the proofs of the steps
`oeis-a246133.R1.H1.R2.H1.R1.H3.R1.H1` (forward) and `oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H1` (reverse).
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

private lemma faulhaber_even_mod_sq (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd_even : Even d) (hd4 : 4 ≤ d) (hcop_d1 : Nat.Coprime (d + 1) p) :
    ((bernoulli d).den : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d =
      (p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2)) := by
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
    else (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) * (p : ℤ) ^ (d - 2 - i) *
      (R i : ℤ) * (M i : ℤ)
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 2 * ∑ i ∈ range d, termZ i : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp only [termZ]
    split_ifs with hlast_i
    · subst hlast_i
      have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
    · have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * (C i : ℚ) * (M i : ℚ) := by
        have h1 : ∏ j ∈ range d, C j = C i * M i :=
          (Finset.mul_prod_erase (range d) C (mem_range.2 hi)).symm
        rw [show D = (d + 1) * ∏ j ∈ range d, C j from rfl, h1]
        push_cast; ring
      have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
      have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
        ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
      have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (d - 2 - i) * (p : ℚ) := by
        rw [← pow_add, ← pow_succ, show 2 + (d - 2 - i) + 1 = d + 1 - i by omega]
      have hC_eq : (p : ℚ) * (C i : ℚ) = ((bernoulli i).den : ℚ) * (R i : ℚ) := by
        exact_mod_cast (hR_eq i).symm
      calc
        bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) * ((B : ℚ) * (D : ℚ))
          = (p : ℚ) ^ 2 * (B : ℚ) * (bernoulli i * ((p : ℚ) * (C i : ℚ))) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 2 - i) * (M i : ℚ) *
              (((d + 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
            rw [hD_eq, hpow]; push_cast; ring
        _ = (p : ℚ) ^ 2 * (B : ℚ) * ((bernoulli i * ((bernoulli i).den : ℚ)) * (R i : ℚ)) *
              ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 2 - i) * (M i : ℚ) := by
            rw [hC_eq, div_self hd1_ne, mul_one]; ring
        _ = (p : ℚ) ^ 2 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
              (p : ℚ) ^ (d - 2 - i) * (R i : ℚ) * (M i : ℚ)) := by
            rw [hnum_den]; ring
        _ = (p : ℚ) ^ 2 * (((B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
              (p : ℤ) ^ (d - 2 - i) * (R i : ℤ) * (M i : ℤ) : ℤ) : ℚ) := by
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
      (p : ℤ) ^ 2 * ∑ i ∈ range d, termZ i + (p : ℤ) * (bernoulli d).num * (D : ℤ) :=
    Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hint
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at hzmod
  rw [hp2, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 2)).2 (hD_cop.pow_right 2)
  have hcancel : (D : ZMod (p ^ 2)) *
      ((B : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (D : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2))) := by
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

private lemma voronoi_two_sum (N d : ℕ) (hN_odd : Odd N) (hN3 : 3 ≤ N) (hd : 2 ≤ d) :
    (((2 : ZMod (N ^ 2)) ^ d) - 1) * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod (N ^ 2)) ^ d) =
      (d : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod (N ^ 2)) ^ (d - 1) := by
  set h := N / 2
  have hN_eq : N = 2 * h + 1 := by obtain ⟨k, hk⟩ := hN_odd; omega
  have hN2 : (N : ZMod (N ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hmul2 : (2 : ZMod (N ^ 2)) ^ d * ∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod (N ^ 2)) ^ d =
      ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hsplit : ∑ k ∈ Ico 1 N, ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d =
      (∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d) +
      (∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d) :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have heven : ∑ k ∈ Ico 1 (h + 1), ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d =
      ∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod (N ^ 2)) ^ d := by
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
  have hodd : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d =
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod (N ^ 2)) ^ d) +
      (d : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod (N ^ 2)) ^ (d - 1) := by
    have hbij : ∑ k ∈ Ico (h + 1) N, ((2 * k : ℕ) : ZMod (N ^ 2)) ^ d =
        ∑ r ∈ (Ico 1 N).filter Odd, (((r + N : ℕ) : ZMod (N ^ 2)) ^ d) := by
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
        ((r + N : ℕ) : ZMod (N ^ 2)) ^ d =
          ((r : ℕ) : ZMod (N ^ 2)) ^ d +
            (d : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) * ((r : ℕ) : ZMod (N ^ 2)) ^ (d - 1) := fun r _ => by
      rw [Nat.cast_add]
      exact add_pow_of_sq_zero _ _ hN2 d (by omega)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpart : (∑ r ∈ (Ico 1 N).filter Even, ((r : ℕ) : ZMod (N ^ 2)) ^ d) +
      (∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod (N ^ 2)) ^ d) =
      ∑ r ∈ Ico 1 N, ((r : ℕ) : ZMod (N ^ 2)) ^ d := by
    have hnot : (Ico 1 N).filter Odd = (Ico 1 N).filter (fun r => ¬ Even r) := by
      ext r; simp [Nat.not_even_iff_odd]
    rw [hnot]
    exact Finset.sum_filter_add_sum_filter_not (Ico 1 N) Even _
  have htot : (2 : ZMod (N ^ 2)) ^ d * (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod (N ^ 2)) ^ d) =
      (∑ k ∈ Ico 1 N, ((k : ℕ) : ZMod (N ^ 2)) ^ d) +
      (d : ZMod (N ^ 2)) * (N : ZMod (N ^ 2)) *
        ∑ r ∈ (Ico 1 N).filter Odd, ((r : ℕ) : ZMod (N ^ 2)) ^ (d - 1) := by
    rw [hmul2, hsplit, heven, hodd, ← add_assoc, hpart]
  linear_combination htot

private lemma mul_p_eq_zero_iff (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔
      ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : p * p ∣ p * x.val := by rwa [← sq]
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h'
  · intro h
    have h' : p * p ∣ p * x.val := mul_dvd_mul_left p h
    rwa [← sq] at h'

private lemma inv_sum_pow4_zero (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hh3 : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0) :
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4 = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hnil3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hpair : ∀ k ∈ Ico 1 p,
      ((k : ZMod (p ^ 3)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3 =
        -(3 * (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)))⁻¹ ^ 4) -
          6 * (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3)))⁻¹ ^ 5 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hpk : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
    have hka : (k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 k hp hk)
    have hkb : ((p - k : ℕ) : ZMod (p ^ 3)) * (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 (p - k) hp hpk)
    have hsum : (k : ZMod (p ^ 3)) + ((p - k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    set a := ((k : ZMod (p ^ 3)))⁻¹
    set b := (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹
    set P := (p : ZMod (p ^ 3))
    have hba : ((p - k : ℕ) : ZMod (p ^ 3)) = P - (k : ZMod (p ^ 3)) := eq_sub_of_add_eq' hsum
    have hb_eq : b = -a - P * a ^ 2 - P ^ 2 * a ^ 3 := by
      have hmul : ((p - k : ℕ) : ZMod (p ^ 3)) * (-a - P * a ^ 2 - P ^ 2 * a ^ 3) = 1 := by
        rw [hba]
        linear_combination (1 + P * a + P ^ 2 * a ^ 2) * hka - a ^ 3 * hnil3
      linear_combination (-a - P * a ^ 2 - P ^ 2 * a ^ 3) * hkb - b * hmul
    rw [hb_eq]
    linear_combination (-7 * a ^ 6 - 6 * P * a ^ 7 - 3 * P ^ 2 * a ^ 8 - P ^ 3 * a ^ 9) * hnil3
  have h2sum : ∑ k ∈ Ico 1 p,
      (((k : ZMod (p ^ 3)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3) = 0 := by
    rw [Finset.sum_add_distrib, hh3, zero_add]
    have href : ∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3 =
        ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq; obtain ⟨_, _⟩ := mem_Ico.mp hk₁; obtain ⟨_, _⟩ := mem_Ico.mp hk₂; omega
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact ⟨p - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [href, hh3]
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at h2sum
  have hsum5_modp : ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 3)) (ZMod (p ^ 1))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 5) = 0 := by
    have h0 : ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p)
        (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 5) = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [map_sum]
      have hpow : ∀ k ∈ Ico 1 p,
          ZMod.castHom (show p ∣ p ^ 3 from ⟨p ^ 2, by ring⟩) (ZMod p) (((k : ZMod (p ^ 3)))⁻¹ ^ 5) =
            ((k : ℕ) : ZMod p) ^ (p - 6) := by
        intro k hk
        obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
        rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
          (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 k hp hk)]
        have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have := (ZMod.natCast_eq_zero_iff k p).mp h0
          have := Nat.le_of_dvd hk1 this
          omega
        have hferm : ((k : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk_ne
        have h5 : ((k : ℕ) : ZMod p) ^ 5 * ((k : ℕ) : ZMod p) ^ (p - 6) = 1 := by
          rw [← pow_add, show 5 + (p - 6) = p - 1 by omega, hferm]
        calc ((k : ZMod p))⁻¹ ^ 5 = ((k : ZMod p))⁻¹ ^ 5 * (((k : ℕ) : ZMod p) ^ 5 * ((k : ℕ) : ZMod p) ^ (p - 6)) := by
              rw [h5, mul_one]
          _ = (((k : ℕ) : ZMod p) * ((k : ZMod p))⁻¹) ^ 5 * ((k : ℕ) : ZMod p) ^ (p - 6) := by ring
          _ = ((k : ℕ) : ZMod p) ^ (p - 6) := by rw [mul_inv_cancel₀ hk_ne, one_pow, one_mul]
      rw [Finset.sum_congr rfl hpow]
      have hdvd := (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_sum_pow p hp (p - 6) (by omega) (by omega))
      simpa using hdvd
    set S := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 5
    rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff] at h0
    rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    exact h0
  have hp2_sum5 : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 5 = 0 :=
    OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pow_mul_eq_zero_of_castHom hp.pos (a := 1) (c := 2) (b := 3) rfl _ hsum5_modp
  have hp_sum4 : (3 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 4) = 0 := by
    linear_combination -h2sum - 6 * hp2_sum5
  have hu3 : IsUnit (3 : ZMod (p ^ 3)) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ 3))
    exact OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 3 hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hp_sum4' : (p : ZMod (p ^ 3)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 4 = 0 :=
    hu3.mul_left_cancel (hp_sum4.trans (mul_zero (3 : ZMod (p ^ 3))).symm)
  have hcast : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 4) = 0 := by
    set S := ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 4
    rw [← ZMod.natCast_zmod_val S, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hp_sum4'
    rw [← ZMod.natCast_zmod_val S, map_natCast, ZMod.natCast_eq_zero_iff]
    have h' : p * p ^ 2 ∣ p * S.val := by rwa [← pow_succ']
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h'
  rw [map_sum] at hcast
  rw [← hcast]
  refine (Finset.sum_congr rfl fun k hk => ?_).symm
  rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
    (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 k hp hk)]

private theorem glaisher_cubic_forward : ∀ p : ℕ, p.Prime → 11 ≤ p →
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 →
      (p : ℤ) ∣ (bernoulli (p - 5)).num := by
  intro p hp hp11 hh3
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have h4zero : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2)))⁻¹ ^ 4 = 0 := inv_sum_pow4_zero p hp hp11 hh3
  have hpow4 : ∀ k ∈ Ico 1 p,
      ((k : ZMod (p ^ 2)))⁻¹ ^ 4 =
        2 * ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) - ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 6) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hka : (k : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 k hp hk)
    set t : ZMod (p ^ 2) := ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 1)
    have htm1 : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) (t - 1) = 0 := by
      rw [map_sub, map_one, map_pow, map_natCast]
      have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).mp h0)
        omega
      rw [ZMod.pow_card_sub_one_eq_one hk_ne, sub_self]
    have htsq : (t - 1) ^ 2 = 0 := by
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (t - 1), map_natCast, ZMod.natCast_eq_zero_iff] at htm1
      rw [← ZMod.natCast_zmod_val (t - 1), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd htm1 2
    have hmul : ((k : ℕ) : ZMod (p ^ 2)) ^ 4 * (2 * ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) -
        ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 6)) = 1 := by
      have h1 : ((k : ℕ) : ZMod (p ^ 2)) ^ 4 * ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) = t := by
        rw [← pow_add, show 4 + (p - 5) = p - 1 by omega]
      have h2 : ((k : ℕ) : ZMod (p ^ 2)) ^ 4 * ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 6) = t ^ 2 := by
        rw [← pow_add, ← pow_mul, show 4 + (2 * p - 6) = (p - 1) * 2 by omega]
      rw [mul_sub, mul_left_comm, h1, h2]
      linear_combination -htsq
    have hk4a : ((k : ZMod (p ^ 2)))⁻¹ ^ 4 * ((k : ℕ) : ZMod (p ^ 2)) ^ 4 = 1 := by
      rw [← mul_pow, mul_comm, hka, one_pow]
    calc ((k : ZMod (p ^ 2)))⁻¹ ^ 4
        = ((k : ZMod (p ^ 2)))⁻¹ ^ 4 * (((k : ℕ) : ZMod (p ^ 2)) ^ 4 *
            (2 * ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) - ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 6))) := by
          rw [hmul, mul_one]
      _ = 2 * ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) - ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 6) := by
          rw [← mul_assoc, hk4a, one_mul]
  rw [Finset.sum_congr rfl hpow4, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4zero
  set d1 := p - 5
  set d2 := 2 * p - 6
  have hd1_even : Even d1 := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨k - 2, by omega⟩
  have hd2_even : Even d2 := by obtain ⟨k, hk⟩ := hodd_p; exact ⟨2 * k - 2, by omega⟩
  have hcop_d1_1 : Nat.Coprime (d1 + 1) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hcop_d2_1 : Nat.Coprime (d2 + 1) p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have h2 : p ∣ 2 * p - (2 * p - 5) := Nat.dvd_sub (dvd_mul_left p 2) (by rwa [show d2 + 1 = 2 * p - 5 by omega] at hd)
    have h5 : p ∣ 5 := by rwa [show 2 * p - (2 * p - 5) = 5 by omega] at h2
    have := Nat.le_of_dvd (by decide) h5
    omega
  have hf1 := faulhaber_even_mod_sq p d1 hp (by omega) hd1_even (by omega) hcop_d1_1
  have hf2 := faulhaber_even_mod_sq p d2 hp (by omega) hd2_even (by omega) hcop_d2_1
  have hB1_cop : Nat.Coprime (bernoulli d1).den p :=
    coprime_bernoulli_den_of_not_dvd p hp d1 hd1_even (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hB2_cop : Nat.Coprime (bernoulli d2).den p := by
    refine coprime_bernoulli_den_of_not_dvd p hp d2 hd2_even ?_
    intro ⟨t, ht⟩
    have hmul : (p - 1) * t = 2 * p - 6 := ht.symm
    rcases (show t ≤ 1 ∨ 2 ≤ t by omega) with ht1 | ht2
    · have := Nat.mul_le_mul_left (p - 1) ht1; omega
    · have := Nat.mul_le_mul_left (p - 1) ht2; omega
  set S1 := ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d1
  set S2 := ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d2
  have hrel_S : (p : ZMod (p ^ 2)) *
      (2 * ((bernoulli d1).num : ZMod (p ^ 2)) * ((bernoulli d2).den : ZMod (p ^ 2)) -
        ((bernoulli d2).num : ZMod (p ^ 2)) * ((bernoulli d1).den : ZMod (p ^ 2))) = 0 := by
    linear_combination ((bernoulli d1).den : ZMod (p ^ 2)) * ((bernoulli d2).den : ZMod (p ^ 2)) * h4zero +
      2 * ((bernoulli d2).den : ZMod (p ^ 2)) * hf1.symm - ((bernoulli d1).den : ZMod (p ^ 2)) * hf2.symm
  have hrel_modp :
      2 * ((bernoulli d1).num : ZMod p) * ((bernoulli d2).den : ZMod p) -
        ((bernoulli d2).num : ZMod p) * ((bernoulli d1).den : ZMod p) = 0 := by
    have h0 := (mul_p_eq_zero_iff p hp _).mp hrel_S
    simpa [map_sub, map_mul, map_ofNat, map_intCast, map_natCast] using h0
  -- Voronoi for d1 and d2 at N = p
  have hv1 := voronoi_two_sum p d1 hodd_p (by omega) (by omega)
  have hv2 := voronoi_two_sum p d2 hodd_p (by omega) (by omega)
  have hv1_B : (p : ZMod (p ^ 2)) *
      ((((2 : ZMod (p ^ 2)) ^ d1) - 1) * ((bernoulli d1).num : ZMod (p ^ 2)) -
        (d1 : ZMod (p ^ 2)) * ((bernoulli d1).den : ZMod (p ^ 2)) *
          ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d1 - 1)) = 0 := by
    linear_combination (((2 : ZMod (p ^ 2)) ^ d1) - 1) * hf1.symm +
      ((bernoulli d1).den : ZMod (p ^ 2)) * hv1
  have hv2_B : (p : ZMod (p ^ 2)) *
      ((((2 : ZMod (p ^ 2)) ^ d2) - 1) * ((bernoulli d2).num : ZMod (p ^ 2)) -
        (d2 : ZMod (p ^ 2)) * ((bernoulli d2).den : ZMod (p ^ 2)) *
          ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod (p ^ 2)) ^ (d2 - 1)) = 0 := by
    linear_combination (((2 : ZMod (p ^ 2)) ^ d2) - 1) * hf2.symm +
      ((bernoulli d2).den : ZMod (p ^ 2)) * hv2
  have hv1_p : (((2 : ZMod p) ^ d1) - 1) * ((bernoulli d1).num : ZMod p) =
      (d1 : ZMod p) * ((bernoulli d1).den : ZMod p) *
        ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (d1 - 1) := by
    have h0 := (mul_p_eq_zero_iff p hp _).mp hv1_B
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_intCast, map_natCast, map_sum] at h0
    exact sub_eq_zero.mp h0
  have hv2_p : (((2 : ZMod p) ^ d2) - 1) * ((bernoulli d2).num : ZMod p) =
      (d2 : ZMod p) * ((bernoulli d2).den : ZMod p) *
        ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (d2 - 1) := by
    have h0 := (mul_p_eq_zero_iff p hp _).mp hv2_B
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_intCast, map_natCast, map_sum] at h0
    exact sub_eq_zero.mp h0
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have h2_eq : (2 : ZMod p) ^ d2 = (2 : ZMod p) ^ d1 := by
    rw [show d2 = d1 + (p - 1) by omega, pow_add, ZMod.pow_card_sub_one_eq_one h2_ne, mul_one]
  have hsum_eq : ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (d2 - 1) =
      ∑ r ∈ (Ico 1 p).filter Odd, ((r : ℕ) : ZMod p) ^ (d1 - 1) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hrp⟩ := mem_Ico.mp (mem_filter.mp hr).1
    have hr_ne : ((r : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd hr1 ((ZMod.natCast_eq_zero_iff r p).mp h0)
      omega
    rw [show d2 - 1 = (d1 - 1) + (p - 1) by omega, pow_add, ZMod.pow_card_sub_one_eq_one hr_ne, mul_one]
  have hkummer :
      (((2 : ZMod p) ^ d1) - 1) *
        ((d2 : ZMod p) * ((bernoulli d2).den : ZMod p) * ((bernoulli d1).num : ZMod p) -
          (d1 : ZMod p) * ((bernoulli d1).den : ZMod p) * ((bernoulli d2).num : ZMod p)) = 0 := by
    rw [h2_eq, hsum_eq] at hv2_p
    linear_combination (d2 : ZMod p) * ((bernoulli d2).den : ZMod p) * hv1_p -
      (d1 : ZMod p) * ((bernoulli d1).den : ZMod p) * hv2_p
  have h2pow_ne : ((2 : ZMod p) ^ d1) - 1 ≠ 0 := by
    intro h0
    have h16 : (16 : ZMod p) * (((2 : ZMod p) ^ d1) - 1) = (1 : ZMod p) - 16 := by
      have hpow : (16 : ZMod p) * (2 : ZMod p) ^ d1 = (2 : ZMod p) ^ (p - 1) := by
        rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num, ← pow_add, show 4 + d1 = p - 1 by omega]
      rw [mul_sub, mul_one, hpow, ZMod.pow_card_sub_one_eq_one h2_ne]
    rw [h0, mul_zero] at h16
    have h15 : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h16
    have hd15 : p ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
    rcases hp.dvd_mul.mp hd15 with h3 | h5
    · have := Nat.le_of_dvd (by decide) h3; omega
    · have := Nat.le_of_dvd (by decide) h5; omega
  have hkummer' : (d2 : ZMod p) * ((bernoulli d2).den : ZMod p) * ((bernoulli d1).num : ZMod p) -
      (d1 : ZMod p) * ((bernoulli d1).den : ZMod p) * ((bernoulli d2).num : ZMod p) = 0 :=
    (mul_eq_zero.mp hkummer).resolve_left h2pow_ne
  have hd1_cast : (d1 : ZMod p) = -5 := by
    have : ((d1 + 5 : ℕ) : ZMod p) = 0 := by
      rw [show d1 + 5 = p by omega, ZMod.natCast_self]
    push_cast at this
    linear_combination this
  have hd2_cast : (d2 : ZMod p) = -6 := by
    have : ((d2 + 6 : ℕ) : ZMod p) = 0 := by
      rw [show d2 + 6 = 2 * p by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    push_cast at this
    linear_combination this
  have h4B : (4 : ZMod p) * ((bernoulli d2).den : ZMod p) * ((bernoulli d1).num : ZMod p) = 0 := by
    rw [hd1_cast, hd2_cast] at hkummer'
    linear_combination hkummer' + 5 * hrel_modp
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0))
    omega
  have hB2_ne : ((bernoulli d2).den : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have := Nat.dvd_gcd hdvd (dvd_refl p)
    rw [hB2_cop.gcd_eq_one] at this
    have := Nat.le_of_dvd (by decide) this
    omega
  have hB1_zero : ((bernoulli d1).num : ZMod p) = 0 := by
    have h1 := (mul_eq_zero.mp h4B).resolve_left (mul_ne_zero h4_ne hB2_ne)
    exact h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hB1_zero

namespace OMA.GlaisherCubicReverse

open Finset

theorem not_dvd_bernoulli_den (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (i : ℕ) (hi : i < p - 1) :
    Nat.Coprime (bernoulli i).den p := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bernoulli_zero]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    have hden : ((-1 : ℚ) / 2).den = 2 := by norm_num
    rw [hden]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_)
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm2 : i = 2 * m := by omega
    subst hm2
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
    have hcop_prod : (∏ q ∈ s, ((1 : ℚ) / q).den).Coprime p := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      simp only [s, mem_filter, mem_range] at hq
      obtain ⟨_, hqp, hqdvd⟩ := hq
      have hden : ((1 : ℚ) / q).den = q := by
        rw [one_div]
        simp [hqp.ne_zero]
      rw [hden]
      have hq_le : q - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hqdvd
      have hqp_lt : q < p := by omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hqp.pos hqp_lt))
    exact hcop_prod.coprime_dvd_left (hdvd1.trans hdvd2)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp

theorem faulhaber_mod_sq_p5 (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    ((bernoulli (p - 5)).den : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) := by
  set d := p - 5 with hd_def
  have hd6 : 6 ≤ d := by omega
  set B := (bernoulli d).den with hB_def
  set D := (d + 1) * ∏ j ∈ range d, (bernoulli j).den with hD_def
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, (bernoulli j).den
  have hD_cop : Nat.Coprime D p := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    · refine Nat.Coprime.prod_left fun j hj => ?_
      rw [mem_range] at hj
      exact not_dvd_bernoulli_den p hp (by omega) j (by omega)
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
    push_cast
    ring
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * ((bernoulli i).den : ℚ) * (M i : ℚ) := by
      have h1 : ∏ j ∈ range d, (bernoulli j).den = (bernoulli i).den * M i :=
        (Finset.mul_prod_erase (range d) (fun j => (bernoulli j).den) (mem_range.2 hi)).symm
      rw [hD_def, h1]
      push_cast
      ring
    have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
    have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
      ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
    have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (d - 1 - i) := by
      rw [← pow_add, show 2 + (d - 1 - i) = d + 1 - i by omega]
    calc bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) *
          ((B : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 2 * ((B : ℚ) * (bernoulli i * ((bernoulli i).den : ℚ)) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) *
            (((d : ℚ) + 1) / ((d : ℚ) + 1)) := by
          rw [hD_eq, hpow]
          push_cast
          ring
      _ = (p : ℚ) ^ 2 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
            (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) := by
          rw [hnum_den, div_self hd1_ne, mul_one]
  have hlast_mul : bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) := by
      rw [hB_def]
      exact ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1
        (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) +
      (p : ℤ) * (bernoulli d).num * (D : ℤ) := Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hint
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have := ZMod.natCast_self (p ^ 2)
    push_cast at this
    exact this
  push_cast at hzmod
  rw [hp2, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 2)).2 (hD_cop.pow_right 2)
  have hcancel : (D : ZMod (p ^ 2)) *
      ((B : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (D : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

open Polynomial in
theorem coeff_zero_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (X + C (f i))).coeff 0 = ∏ i ∈ s, f i := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

open Polynomial in
theorem coeff_one_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (hfg : ∀ i ∈ s, f i * g i = 1) :
    (∏ i ∈ s, (X + C (f i))).coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i * g i = 1 := fun i hi => hfg i (mem_insert_of_mem hi)
    have ha1 : f a * g a = 1 := hfg a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (X + C (f i))
    have hP0 : P.coeff 0 = ∏ i ∈ s, f i := coeff_zero_prod_X_add_C s f
    have hP1 : P.coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := ih hs
    have hc : ((X + C (f a)) * P).coeff 1 = P.coeff 0 + f a * P.coeff 1 := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [hc, hP0, hP1]
    linear_combination -((∏ i ∈ s, f i) * ha1)

open Polynomial in
theorem coeff_two_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (hfg : ∀ i ∈ s, f i * g i = 1) :
    2 * (∏ i ∈ s, (X + C (f i))).coeff 2 =
      (∏ i ∈ s, f i) * ((∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, g i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i * g i = 1 := fun i hi => hfg i (mem_insert_of_mem hi)
    have ha1 : f a * g a = 1 := hfg a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (X + C (f i))
    have hP1 : P.coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := coeff_one_prod_X_add_C s f g hs
    have ih' : 2 * P.coeff 2 = (∏ i ∈ s, f i) * ((∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, g i ^ 2) := ih hs
    have hc : ((X + C (f a)) * P).coeff 2 = P.coeff 1 + f a * P.coeff 2 := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [hc]
    linear_combination 2 * hP1 + f a * ih' - 2 * (∏ i ∈ s, f i) * (∑ i ∈ s, g i) * ha1

theorem mul_eq_of_castHom_eq {p : ℕ} (hp : 0 < p) (x y w : ZMod (p ^ 2))
    (hxy : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) x =
      ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) y)
    (hw : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) w = 0) :
    x * w = y * w := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
  have h1 : ZMod.castHom hdvd (ZMod p) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hd1 : p ∣ (x - y).val := by
    rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hd2 : p ∣ w.val := by
    rw [← ZMod.natCast_zmod_val w, map_natCast] at hw
    exact (ZMod.natCast_eq_zero_iff _ _).1 hw
  have hd12 : p ^ 2 ∣ (x - y).val * w.val := by
    have hmul_dvd := mul_dvd_mul hd1 hd2
    rwa [← sq] at hmul_dvd
  have hmul : (x - y) * w = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), ← ZMod.natCast_zmod_val w, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd12
  exact eq_of_sub_eq_zero (by rw [← sub_mul]; exact hmul)

theorem symm_sum_double {M : Type*} [AddCommMonoid M] (p : ℕ) (ho : Odd p)
    (f : ℕ → M) (hsym : ∀ j ∈ Ico 1 (p / 2 + 1), f (p - j) = f j) :
    ∑ k ∈ Ico 1 p, f k = 2 • ∑ j ∈ Ico 1 (p / 2 + 1), f j := by
  rw [OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p ho f, two_smul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hsym j hj]

open Polynomial in
theorem poly_bridge_p5 (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpow0 : ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) = 0) :
    ∑ j ∈ Ico 1 (p / 2 + 1), (((j * (p - j) : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 2 = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set h := p / 2 with hh_def
  have hp_eq : p = 2 * h + 1 := by obtain ⟨m, hm⟩ := hp_odd; omega
  have hh5 : 5 ≤ h := by omega
  let a : ℕ → ZMod (p ^ 2) := fun j => ((j * (p - j) : ℕ) : ZMod (p ^ 2))
  let u : ℕ → ZMod (p ^ 2) := fun k => - a k
  have ha_inv : ∀ k ∈ Ico 1 p, a k * (a k)⁻¹ = 1 := fun k hk =>
    ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pair_unit p 2 k hp hk)
  have hu2_inv : ∀ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * (u k ^ 2) = 1 := by
    intro k hk
    dsimp [u]
    have hi := ha_inv k hk
    linear_combination ((a k)⁻¹ * (a k) + 1) * hi
  let T : Polynomial (ZMod (p ^ 2)) := ∏ j ∈ Ico 1 (h + 1), (X + C (a j))
  have hT_monic : T.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)
  have hT_deg : T.natDegree = h := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)]
    simp [hh_def]
  have hdvd_p : p ∣ p ^ 2 := ⟨p, by ring⟩
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hdvd_p (ZMod p)
  have ha_mod : ∀ j ∈ Ico 1 (h + 1), φ (a j) = - (((j : ℕ) : ZMod p) ^ 2) := by
    intro j hj
    obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
    dsimp [a]
    rw [map_natCast, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
    ring
  have hT_map_eq_prod : T.map φ = ∏ j ∈ Ico 1 (h + 1), (X - C (((j : ℕ) : ZMod p) ^ 2)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ha_mod j hj, sub_eq_add_neg, C_neg]
  let sq_p : ℕ → ZMod p := fun j => ((j : ℕ) : ZMod p) ^ 2
  have hsq_inj : Set.InjOn sq_p (Ico 1 (h + 1)) := by
    intro j1 hj1 j2 hj2 heq
    obtain ⟨hj1_1, hj1_h⟩ := mem_Ico.1 hj1
    obtain ⟨hj2_1, hj2_h⟩ := mem_Ico.1 hj2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with hpos | hneg
    · have := congrArg ZMod.val hpos
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      exact this
    · have hsum : ((j1 + j2 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [hneg, neg_add_cancel]
      have hdvd_sum := (ZMod.natCast_eq_zero_iff _ _).1 hsum
      have := Nat.le_of_dvd (by omega) hdvd_sum
      omega
  set S : Finset (ZMod p) := (Ico 1 (h + 1)).image sq_p
  have hS_card : S.card = h := by
    rw [card_image_of_injOn hsq_inj]
    simp [hh_def]
  have hS_dvd : (∏ z ∈ S, (X - C z)) ∣ (X ^ h - C (1 : ZMod p)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro z1 _ z2 _ hne
      exact pairwise_coprime_X_sub_C Function.injective_id hne
    · intro z hz
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
      rcases mem_image.1 hz with ⟨j, hj, rfl⟩
      obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
      have hj_ne : ((j : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd hj1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
        omega
      dsimp [sq_p]
      rw [← pow_mul, show 2 * h = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hj_ne
  have hT_map_S : T.map φ = ∏ z ∈ S, (X - C z) := by
    rw [hT_map_eq_prod, prod_image hsq_inj]
  have hT_map : T.map φ = X ^ h - C (1 : ZMod p) := by
    rw [hT_map_S]
    refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
      (monic_X_pow_sub_C 1 (by omega)) hS_dvd ?_).symm
    rw [natDegree_X_pow_sub_C, natDegree_finsetProd_X_sub_C_eq_card, hS_card]
  have hcoeff0_mod : φ (T.coeff 0) = -1 := by
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_pos rfl, zero_sub]
  have hcoeff_mod : ∀ r, 1 ≤ r → r < h → φ (T.coeff r) = 0 := by
    intro r hr1 hrh
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_neg (by omega), sub_zero]
  have ha_symm : ∀ j ∈ Ico 1 (h + 1), a (p - j) = a j := by
    intro j hj
    obtain ⟨_, hjh⟩ := mem_Ico.1 hj
    dsimp [a]
    rw [Nat.sub_sub_self (by omega : j ≤ p), mul_comm]
  have hT_eval_zero : ∀ k ∈ Ico 1 p, T.eval (u k) = 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    rw [eval_prod]
    rcases le_or_gt k h with hkh | hhk
    · refine Finset.prod_eq_zero (mem_Ico.2 ⟨hk1, by omega⟩) ?_
      simp [u]
    · have hpk_mem : p - k ∈ Ico 1 (h + 1) := mem_Ico.2 ⟨by omega, by omega⟩
      refine Finset.prod_eq_zero hpk_mem ?_
      have heq : a (p - k) = a k := by
        dsimp [a]
        rw [Nat.sub_sub_self hkp.le, mul_comm]
      simp [u, heq]
  have hsum_eval : ∑ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * T.eval (u k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hT_eval_zero k hk, mul_zero]
  have hexpand : ∀ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * T.eval (u k) =
      u k ^ (h - 2) +
      (∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2)) +
      T.coeff 2 +
      T.coeff 1 * (- (a k)⁻¹) +
      T.coeff 0 * ((a k)⁻¹ ^ 2) := by
    intro k hk
    rw [eval_eq_sum_range' (by omega : T.natDegree < h + 1), sum_range_succ]
    have hlead : T.coeff h = 1 := by rw [← hT_deg]; exact hT_monic.coeff_natDegree
    rw [hlead, one_mul]
    have hsplit : ∑ x ∈ range h, T.coeff x * u k ^ x =
        T.coeff 0 * u k ^ 0 + T.coeff 1 * u k ^ 1 + T.coeff 2 * u k ^ 2 +
        ∑ r ∈ Ico 3 h, T.coeff r * u k ^ r := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
        sum_eq_sum_Ico_succ_bot (by omega)]
      ring
    rw [hsplit]
    have hu_h : ((a k)⁻¹ ^ 2) * u k ^ h = u k ^ (h - 2) := by
      have hh_eq : u k ^ h = u k ^ 2 * u k ^ (h - 2) := by
        rw [← pow_add, show 2 + (h - 2) = h by omega]
      rw [hh_eq, ← mul_assoc, hu2_inv k hk, one_mul]
    have hu_2 : ((a k)⁻¹ ^ 2) * (T.coeff 2 * u k ^ 2) = T.coeff 2 := by
      calc ((a k)⁻¹ ^ 2) * (T.coeff 2 * u k ^ 2)
          = T.coeff 2 * (((a k)⁻¹ ^ 2) * u k ^ 2) := by ring
        _ = T.coeff 2 := by rw [hu2_inv k hk, mul_one]
    have hu_1 : ((a k)⁻¹ ^ 2) * (T.coeff 1 * u k ^ 1) = T.coeff 1 * (- (a k)⁻¹) := by
      dsimp [u]
      have hi := ha_inv k hk
      linear_combination -T.coeff 1 * (a k)⁻¹ * hi
    have hu_0 : ((a k)⁻¹ ^ 2) * (T.coeff 0 * u k ^ 0) = T.coeff 0 * ((a k)⁻¹ ^ 2) := by
      rw [pow_zero, mul_one, mul_comm]
    have hu_mid : ((a k)⁻¹ ^ 2) * ∑ r ∈ Ico 3 h, T.coeff r * u k ^ r =
        ∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hr3, _⟩ := mem_Ico.1 hr
      have hr_eq : u k ^ r = u k ^ 2 * u k ^ (r - 2) := by
        rw [← pow_add, show 2 + (r - 2) = r by omega]
      rw [hr_eq]
      calc ((a k)⁻¹ ^ 2) * (T.coeff r * (u k ^ 2 * u k ^ (r - 2)))
          = T.coeff r * ((((a k)⁻¹ ^ 2) * u k ^ 2) * u k ^ (r - 2)) := by ring
        _ = T.coeff r * u k ^ (r - 2) := by rw [hu2_inv k hk, one_mul]
    rw [mul_add, mul_add, mul_add, mul_add, hu_h, hu_2, hu_1, hu_0, hu_mid]
    ring
  rw [Finset.sum_congr rfl hexpand, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib] at hsum_eval
  have hu_mod_sq : ∀ k ∈ Ico 1 p, φ (u k) = ((k : ℕ) : ZMod p) ^ 2 := by
    intro k hk
    obtain ⟨_, hkp⟩ := mem_Ico.1 hk
    dsimp [u, a]
    rw [map_neg, map_natCast, Nat.cast_mul, Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub]
    ring
  have hmid_zero : ∑ k ∈ Ico 1 p, ∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨hr3, hrh⟩ := mem_Ico.1 hr
    have hcoeff_r : φ (T.coeff r) = 0 := hcoeff_mod r (by omega) hrh
    have hterm_eq : ∑ k ∈ Ico 1 p, T.coeff r * u k ^ (r - 2) =
        T.coeff r * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpow_eq : φ (u k ^ (r - 2)) = φ (((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2))) := by
        rw [map_pow, map_pow, hu_mod_sq k hk, map_natCast, ← pow_mul]
      rw [mul_comm (T.coeff r), mul_comm (T.coeff r)]
      exact mul_eq_of_castHom_eq hp.pos _ _ (T.coeff r) hpow_eq hcoeff_r
    rw [hterm_eq]
    obtain ⟨t, ht⟩ := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (2 * (r - 2)) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2))) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    rw [hsum_cast]
    have hzero : φ ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) = 0 := by simp [φ]
    have := mul_eq_of_castHom_eq hp.pos (T.coeff r) 0 ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)))
      (by rw [hcoeff_r, map_zero]) hzero
    simpa using this
  have htop_eq : ∑ k ∈ Ico 1 p, u k ^ (h - 2) =
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) := by
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      have := ZMod.natCast_self (p ^ 2)
      push_cast at this
      exact this
    have hu_exp : ∀ k ∈ Ico 1 p, u k ^ (h - 2) =
        ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) -
          ((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
            ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) := by
      intro k hk
      obtain ⟨_, hkp⟩ := mem_Ico.1 hk
      have huk : u k = ((k : ℕ) : ZMod (p ^ 2)) ^ 2 -
          (p : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2)) := by
        dsimp [u, a]
        push_cast [Nat.cast_sub hkp.le]
        ring
      rw [huk, sub_eq_add_neg, add_pow]
      have hsplit : ∑ i ∈ range (h - 2 + 1), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
          (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 2 - i) *
          ((h - 2).choose i : ZMod (p ^ 2)) =
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 2) +
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 3) *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) * ((h - 2 : ℕ) : ZMod (p ^ 2)) := by
        have hrest : ∑ i ∈ range (h - 3), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 2 - i) *
            ((h - 2).choose i : ZMod (p ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          rw [show h - 2 - i = 2 + (h - 4 - i) by omega, pow_add]
          have hsq : (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ 2 = 0 := by
            linear_combination ((k : ZMod (p ^ 2)) ^ 2) * hp2z
          rw [hsq]
          ring
        rw [show h - 2 + 1 = (h - 3) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hrest, zero_add, show (h - 3) + 1 = h - 2 by omega]
        have hch : (h - 2).choose (h - 3) = h - 2 := by
          rw [show h - 2 = (h - 3) + 1 by omega]
          exact Nat.choose_succ_self_right (h - 3)
        rw [show h - 2 - (h - 3) = 1 by omega, show h - 2 - (h - 2) = 0 by omega,
          pow_one, pow_zero, mul_one, hch, Nat.choose_self]
        push_cast
        ring
      rw [hsplit, ← pow_mul, ← pow_mul, show 2 * (h - 2) = p - 5 by omega]
      have hpow6 : ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (h - 3)) * (k : ZMod (p ^ 2)) =
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) := by
        rw [← pow_succ, show 2 * (h - 3) + 1 = p - 6 by omega]
      linear_combination -((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * hpow6
    rw [Finset.sum_congr rfl hu_exp, Finset.sum_sub_distrib]
    obtain ⟨t, ht⟩ := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (p - 6) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6)) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    have hsub_zero : ∑ k ∈ Ico 1 p,
        ((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) = 0 := by
      rw [← Finset.mul_sum, hsum_cast]
      linear_combination ((h - 2 : ℕ) : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * hp2z
    rw [hsub_zero, sub_zero]
  set Shalf1 : ZMod (p ^ 2) := ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹
  set Shalf2 : ZMod (p ^ 2) := ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹ ^ 2
  have hT0_eq : T.coeff 0 = ∏ j ∈ Ico 1 (h + 1), a j := coeff_zero_prod_X_add_C _ _
  have hT1 : T.coeff 1 = T.coeff 0 * Shalf1 := by
    rw [hT0_eq]
    exact coeff_one_prod_X_add_C (Ico 1 (h + 1)) a (fun j => (a j)⁻¹) fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have hT2 : 2 * T.coeff 2 = T.coeff 0 * (Shalf1 ^ 2 - Shalf2) := by
    rw [hT0_eq]
    exact coeff_two_prod_X_add_C (Ico 1 (h + 1)) a (fun j => (a j)⁻¹) fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have hShalf1_mod : φ Shalf1 = 0 := by
    have hm := congrArg φ hT1
    rw [hcoeff_mod 1 (by omega) (by omega), map_mul, hcoeff0_mod] at hm
    linear_combination hm
  have hShalf1_sq : Shalf1 ^ 2 = 0 := by
    have hmul0 : Shalf1 * Shalf1 = 0 := by
      simpa using mul_eq_of_castHom_eq hp.pos Shalf1 0 Shalf1 (by rw [hShalf1_mod, map_zero]) hShalf1_mod
    linear_combination hmul0
  rw [hShalf1_sq, zero_sub] at hT2
  have hr1_zero : ∑ k ∈ Ico 1 p, T.coeff 1 * (- (a k)⁻¹) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    have hW1 : ∑ k ∈ Ico 1 p, (a k)⁻¹ = 2 * Shalf1 := by
      rw [symm_sum_double p hp_odd (fun k => (a k)⁻¹)
        (fun j hj => by rw [ha_symm j hj]), two_smul, two_mul]
    rw [hW1, mul_comm]
    have hneg_mod : φ (-(2 * Shalf1)) = 0 := by
      rw [map_neg, map_mul, hShalf1_mod, mul_zero, neg_zero]
    simpa using mul_eq_of_castHom_eq hp.pos (-(2 * Shalf1)) 0 (T.coeff 1)
      (by rw [hneg_mod, map_zero]) (hcoeff_mod 1 (by omega) (by omega))
  have hr2_eq : ∑ _k ∈ Ico 1 p, T.coeff 2 = - T.coeff 2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hp1_mod : φ ((p - 1 : ℕ) : ZMod (p ^ 2)) = φ (-1) := by
      rw [map_natCast, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one,
        map_neg, map_one]
    simpa using mul_eq_of_castHom_eq hp.pos ((p - 1 : ℕ) : ZMod (p ^ 2)) (-1) (T.coeff 2)
      hp1_mod (hcoeff_mod 2 (by omega) (by omega))
  have hr0_eq : ∑ k ∈ Ico 1 p, T.coeff 0 * ((a k)⁻¹ ^ 2) = T.coeff 0 * (2 * Shalf2) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [symm_sum_double p hp_odd (fun k => (a k)⁻¹ ^ 2)
      (fun j hj => by rw [ha_symm j hj]), two_smul, two_mul]
  rw [htop_eq, hpow0, hmid_zero, hr2_eq, hr1_zero, hr0_eq] at hsum_eval
  have h5 : (5 : ZMod (p ^ 2)) * (T.coeff 0 * Shalf2) = 0 := by
    linear_combination 2 * hsum_eval + hT2
  have hu5 : IsUnit (5 : ZMod (p ^ 2)) := by
    change IsUnit ((5 : ℕ) : ZMod (p ^ 2))
    exact OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 2 5 hp
      (mem_Ico.mpr ⟨by omega, by omega⟩)
  have huT0 : IsUnit (T.coeff 0) := by
    rw [hT0_eq, isUnit_iff_exists_inv]
    refine ⟨∏ j ∈ Ico 1 (h + 1), (a j)⁻¹, ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have h0' : T.coeff 0 * Shalf2 = 0 :=
    hu5.mul_left_cancel (h5.trans (mul_zero (5 : ZMod (p ^ 2))).symm)
  exact huT0.mul_left_cancel (h0'.trans (mul_zero (T.coeff 0)).symm)

theorem glaisher_cubic_reverse :
    ∀ p : ℕ, p.Prime → 11 ≤ p →
      (p : ℤ) ∣ (bernoulli (p - 5)).num →
        ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 := by
  intro p hp hp11 hbern
  have h2 : ((bernoulli (p - 5)).den : ZMod (p ^ 2)) *
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) :=
    faulhaber_mod_sq_p5 p hp hp11
  have hrhs0 : (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) = 0 := by
    have hcast : (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) =
        (((p : ℤ) * (bernoulli (p - 5)).num : ℤ) : ZMod (p ^ 2)) := by
      push_cast; rfl
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sq]
    exact Int.mul_dvd_mul_left (p : ℤ) hbern
  rw [hrhs0] at h2
  have hden_unit : IsUnit ((bernoulli (p - 5)).den : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2
      ((not_dvd_bernoulli_den p hp (by omega) (p - 5) (by omega)).pow_right 2)
  have hpow0 : ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) = 0 :=
    hden_unit.mul_left_cancel (h2.trans (mul_zero _).symm)
  have hw2 : ∑ j ∈ Ico 1 (p / 2 + 1), (((j * (p - j) : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 2 = 0 :=
    poly_bridge_p5 p hp hp11 hpow0
  let S := Ico 1 (p / 2 + 1)
  let w3 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 3))⁻¹)
  have h23 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w3 k) ^ 2) = 0 := by
    rw [map_sum, ← hw2]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.cast_inv _ _
      (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pair_unit p 3 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have hmul : (p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2 = 0 := by
    simpa only [pow_one] using
      OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pow_mul_eq_zero_of_castHom hp.pos
        (a := 2) (c := 1) (b := 3) rfl (∑ k ∈ S, (w3 k) ^ 2) h23
  have hnil : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  calc
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3
      = ∑ k ∈ S, (((k : ZMod (p ^ 3)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3) :=
        OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.paired_sum p (hp.odd_of_ne_two (by omega))
          (fun k => ((k : ZMod (p ^ 3)))⁻¹ ^ 3)
    _ = ∑ k ∈ S, -(3 * ((p : ZMod (p ^ 3)) * (w3 k) ^ 2)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨lo, hi⟩ := mem_Ico.mp hk
        have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
        have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
        refine OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.inv_pair_cube_add
          (p : ZMod (p ^ 3)) (k : ZMod (p ^ 3)) ((p - k : ℕ) : ZMod (p ^ 3))
          ((k : ZMod (p ^ 3)))⁻¹ (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ (w3 k) ?_
          (ZMod.mul_inv_of_unit _
            (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 k hp hk_full))
          (ZMod.mul_inv_of_unit _
            (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.single_unit p 3 (p - k) hp hpk_full))
          ?_ hnil
        · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        · rw [← Nat.cast_mul]
          exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.pair_unit p 3 k hp hk_full)
    _ = -(3 * ((p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2)) := by
        rw [sum_neg_distrib, mul_sum, mul_sum]
    _ = 0 := by rw [hmul, mul_zero, neg_zero]

end OMA.GlaisherCubicReverse

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := fun p hp hp11 =>
  ⟨glaisher_cubic_forward p hp hp11, OMA.GlaisherCubicReverse.glaisher_cubic_reverse p hp hp11⟩
