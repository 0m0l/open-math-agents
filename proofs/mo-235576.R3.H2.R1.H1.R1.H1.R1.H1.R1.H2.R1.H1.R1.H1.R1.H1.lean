import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1`

Eliminates `b.primeFactors = {5, 17, 19, 29, 31}` with `125 ∣ b`:
using the existing hypotheses `hs307`, `hs3`, `hs67`, and `hs5`, we force
`5^3, 17^2, 19^2, 29^2, 31^3 ∣ b`, giving `σ(b^2)/b^2 ≥ 1.50035625 > 3/2`,
contradicting `b^2 - 1 = 2 * (σ(b^2) - b^2)`.
-/

open ArithmeticFunction

private lemma dvd_sigma_of_factorization_eq_h1 {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (b ^ 2) := by
  let m := b / p ^ k
  have hbm : b = p ^ k * m := by
    dsimp [m]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := by simpa [m, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (m ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * k) * m ^ 2 := by rw [hbm]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower_h1 {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_step_h1 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma ratio_const_h1 :
    3 * (15625 * 83521 * 130321 * 707281 * 887503681) ≤
      2 * (19531 * 88741 * 137561 * 732541 * 917087137) := by norm_num

private lemma factor_b5_h1 {b : ℕ} (hb0 : b ≠ 0) (hpf : b.primeFactors = {5, 17, 19, 29, 31}) :
    b ^ 2 = 5 ^ (2 * b.factorization 5) * 17 ^ (2 * b.factorization 17) *
      19 ^ (2 * b.factorization 19) * 29 ^ (2 * b.factorization 29) *
      31 ^ (2 * b.factorization 31) ∧
    sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * b.factorization 5)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (19 ^ (2 * b.factorization 19)) *
      sigma 1 (29 ^ (2 * b.factorization 29)) * sigma 1 (31 ^ (2 * b.factorization 31)) := by
  have hb_eq : b = 5 ^ b.factorization 5 * 17 ^ b.factorization 17 * 19 ^ b.factorization 19 *
      29 ^ b.factorization 29 * 31 ^ b.factorization 31 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        5 ^ b.factorization 5 * 17 ^ b.factorization 17 * 19 ^ b.factorization 19 *
        29 ^ b.factorization 29 * 31 ^ b.factorization 31 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = 5 ^ (2 * b.factorization 5) * 17 ^ (2 * b.factorization 17) *
      19 ^ (2 * b.factorization 19) * 29 ^ (2 * b.factorization 29) *
      31 ^ (2 * b.factorization 31) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (5 ^ (2 * b.factorization 5)) (17 ^ (2 * b.factorization 17) *
      19 ^ (2 * b.factorization 19) * 29 ^ (2 * b.factorization 29) *
      31 ^ (2 * b.factorization 31)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)) (hcop (by decide) (by decide) (by decide) _ _)
  have c1 : Nat.Coprime (17 ^ (2 * b.factorization 17)) (19 ^ (2 * b.factorization 19) *
      29 ^ (2 * b.factorization 29) * 31 ^ (2 * b.factorization 31)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _))
      (hcop (by decide) (by decide) (by decide) _ _)
  have c2 : Nat.Coprime (19 ^ (2 * b.factorization 19))
      (29 ^ (2 * b.factorization 29) * 31 ^ (2 * b.factorization 31)) :=
    Nat.Coprime.mul_right
      (hcop (by decide) (by decide) (by decide) _ _) (hcop (by decide) (by decide) (by decide) _ _)
  have c3 : Nat.Coprime (29 ^ (2 * b.factorization 29)) (31 ^ (2 * b.factorization 31)) :=
    hcop (by decide) (by decide) (by decide) _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma elim_final_h1 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro b hodd _ h125 _ _ hpf _ _ _ hs3 hs5 _ _ _ hs67 hs307 _ heq_raw
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb2_ge1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
  have hb1 : 1 ≤ 3 * b ^ 2 :=
    le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (pow_pos hb_pos 2))
  have hbsq_le : b ^ 2 ≤ sigma 1 (b ^ 2) := by
    have hmem : b ^ 2 ∈ (b ^ 2).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, pow_ne_zero 2 hb0⟩
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
  have heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    zify [hb2_ge1, hbsq_le, hb1] at heq_raw ⊢
    linarith only [heq_raw]
  have hf_ge1 : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5_3 : 3 ≤ b.factorization 5 := by
    rw [show (125 : ℕ) = 5 ^ 3 by norm_num] at h125
    exact ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hb0).mp h125
  have he17_1 : 1 ≤ b.factorization 17 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he17_2 : 2 ≤ b.factorization 17 := by
    by_contra hlt
    have heq1 : b.factorization 17 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he17_1
    have hd : 307 ∣ sigma 1 (17 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs307 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq1 hd)
  have he19_1 : 1 ≤ b.factorization 19 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he19_2 : 2 ≤ b.factorization 19 := by
    by_contra hlt
    have heq1 : b.factorization 19 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he19_1
    have hd : 3 ∣ sigma 1 (19 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 19), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs3 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq1 hd)
  have he29_1 : 1 ≤ b.factorization 29 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he29_2 : 2 ≤ b.factorization 29 := by
    by_contra hlt
    have heq1 : b.factorization 29 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he29_1
    have hd : 67 ∣ sigma 1 (29 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs67 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq1 hd)
  have he31_1 : 1 ≤ b.factorization 31 := hf_ge1 (by decide) (by rw [hpf]; simp)
  have he31_2 : 2 ≤ b.factorization 31 := by
    by_contra hlt
    have heq1 : b.factorization 31 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he31_1
    have hd : 3 ∣ sigma 1 (31 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs3 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq1 hd)
  have he31_3 : 3 ≤ b.factorization 31 := by
    by_contra hlt
    have heq2 : b.factorization 31 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he31_2
    have hd : 5 ∣ sigma 1 (31 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    exact hs5 (dvd_sigma_of_factorization_eq_h1 hb0 (by decide) heq2 hd)
  have hl0 : 19531 * 5 ^ (2 * b.factorization 5) ≤ 15625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 5) he5_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl1 : 88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 17) he17_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl2 : 137561 * 19 ^ (2 * b.factorization 19) ≤ 130321 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 19) he19_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl3 : 732541 * 29 ^ (2 * b.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * b.factorization 29)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 29) he29_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl4 : 917087137 * 31 ^ (2 * b.factorization 31) ≤ 887503681 * sigma 1 (31 ^ (2 * b.factorization 31)) := by
    have h := sigma_p2e_lower_h1 (by decide : Nat.Prime 31) he31_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  obtain ⟨hbsq, hs0⟩ := factor_b5_h1 hb0 hpf
  have hL := lo_step_h1 (lo_step_h1 (lo_step_h1 (lo_step_h1 hl0 hl1) hl2) hl3) hl4
  rw [← hbsq, ← hs0] at hL
  exact elim_final_h1 (by positivity) heq hb1 hL ratio_const_h1
