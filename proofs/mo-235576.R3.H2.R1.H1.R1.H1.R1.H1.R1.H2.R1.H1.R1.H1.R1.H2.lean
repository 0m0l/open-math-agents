import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`

Eliminates all four `b.primeFactors` sets with `125, 169, 289 ∣ b`:
- `{5, 13, 17, 29, 149}` -> `(5^3, 13^2, 17^2, 29^2, 149^2)` via `hs67, hs7`
- `{5, 13, 17, 29, 151}` -> `(5^3, 13^2, 17^2, 29^2, 151^3)` via `hs67, hs3, hs5`
- `{5, 13, 17, 31, 113}` -> `(5^3, 13^2, 17^2, 31^3, 113^1)` via `hs3, hs5`
- `{5, 13, 17, 41, 59}`  -> `(5^3, 13^2, 17^2, 41^3, 59^1)` via `hs1723, hs5`
All give `σ(b^2)/b^2 > 3/2`, contradicting `b^2 - 1 = 2 * (σ(b^2) - b^2)`.
-/

open ArithmeticFunction

private lemma dvd_sigma_of_factorization_eq_h2 {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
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

private lemma sigma_p2e_lower_h2 {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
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

private lemma lo_step_h2 {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma factor_b5_h2 {b p1 p2 p3 p4 p5 : ℕ} (hb0 : b ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h15 : p1 ≠ p5)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h25 : p2 ≠ p5)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h45 : p4 ≠ p5)
    (hpf : b.primeFactors = {p1, p2, p3, p4, p5}) :
    b ^ 2 = p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5) ∧
    sigma 1 (b ^ 2) = sigma 1 (p1 ^ (2 * b.factorization p1)) *
      sigma 1 (p2 ^ (2 * b.factorization p2)) * sigma 1 (p3 ^ (2 * b.factorization p3)) *
      sigma 1 (p4 ^ (2 * b.factorization p4)) * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
  have hb_eq : b = p1 ^ b.factorization p1 * p2 ^ b.factorization p2 * p3 ^ b.factorization p3 *
      p4 ^ b.factorization p4 * p5 ^ b.factorization p5 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have h1m : p1 ∉ ({p2, p3, p4, p5} : Finset ℕ) := by simp [h12, h13, h14, h15]
    have h2m : p2 ∉ ({p3, p4, p5} : Finset ℕ) := by simp [h23, h24, h25]
    have h3m : p3 ∉ ({p4, p5} : Finset ℕ) := by simp [h34, h35]
    have h4m : p4 ∉ ({p5} : Finset ℕ) := by simp [h45]
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        p1 ^ b.factorization p1 * p2 ^ b.factorization p2 * p3 ^ b.factorization p3 *
        p4 ^ b.factorization p4 * p5 ^ b.factorization p5 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert h1m, Finset.prod_insert h2m,
        Finset.prod_insert h3m, Finset.prod_insert h4m, Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hbsq : b ^ 2 = p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5) := by
    conv_lhs => rw [hb_eq]
    ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a ≠ c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hne x y => ((Nat.coprime_primes ha hc).mpr hne).pow x y
  have c0 : Nat.Coprime (p1 ^ (2 * b.factorization p1)) (p2 ^ (2 * b.factorization p2) *
      p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
      p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _))
      (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _)
  have c1 : Nat.Coprime (p2 ^ (2 * b.factorization p2)) (p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _)
  have c2 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
      (p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5)) :=
    Nat.Coprime.mul_right (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)
  have c3 : Nat.Coprime (p4 ^ (2 * b.factorization p4)) (p5 ^ (2 * b.factorization p5)) :=
    hcop hp4 hp5 h45 _ _
  refine ⟨hbsq, ?_⟩
  rw [hbsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c0),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma elim_final_h2 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb1 : 1 ≤ 3 * b ^ 2) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [hb1] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

private lemma ratio_c1_h2 :
    3 * (15625 * 28561 * 83521 * 707281 * 492884401) ≤
      2 * (19531 * 30941 * 88741 * 732541 * 496214701) := by norm_num

private lemma ratio_c2_h2 :
    3 * (15625 * 28561 * 83521 * 707281 * 11853911588401) ≤
      2 * (19531 * 30941 * 88741 * 732541 * 11932937665657) := by norm_num

private lemma ratio_c3_h2 :
    3 * (15625 * 28561 * 83521 * 887503681 * 12769) ≤
      2 * (19531 * 30941 * 88741 * 917087137 * 12883) := by norm_num

private lemma ratio_c4_h2 :
    3 * (15625 * 28561 * 83521 * 4750104241 * 3481) ≤
      2 * (19531 * 30941 * 88741 * 4868856847 * 3541) := by norm_num

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro b hodd _ h125 _ _ h169 h289 hpf _ _ _ hs3 hs5 hs7 _ _ hs67 _ hs1723 heq_raw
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
  have he13_2 : 2 ≤ b.factorization 13 := by
    rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at h169
    exact ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp h169
  have he17_2 : 2 ≤ b.factorization 17 := by
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at h289
    exact ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp h289
  have hl5 : 19531 * 5 ^ (2 * b.factorization 5) ≤ 15625 * sigma 1 (5 ^ (2 * b.factorization 5)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 5) he5_3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl13 : 30941 * 13 ^ (2 * b.factorization 13) ≤ 28561 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 13) he13_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  have hl17 : 88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
    have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 17) he17_2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢; exact h
  rcases hpf with hpf | hpf | hpf | hpf
  · have he29_1 : 1 ≤ b.factorization 29 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he29_2 : 2 ≤ b.factorization 29 := by
      by_contra hlt
      have heq1 : b.factorization 29 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he29_1
      have hd : 67 ∣ sigma 1 (29 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs67 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have he149_1 : 1 ≤ b.factorization 149 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he149_2 : 2 ≤ b.factorization 149 := by
      by_contra hlt
      have heq1 : b.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he149_1
      have hd : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 149), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs7 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have hl3 : 732541 * 29 ^ (2 * b.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * b.factorization 29)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 29) he29_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 496214701 * 149 ^ (2 * b.factorization 149) ≤ 492884401 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 149) he149_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h2 hb0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 hl5 hl13) hl17) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h2 (by positivity) heq hb1 hL ratio_c1_h2
  · have he29_1 : 1 ≤ b.factorization 29 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he29_2 : 2 ≤ b.factorization 29 := by
      by_contra hlt
      have heq1 : b.factorization 29 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he29_1
      have hd : 67 ∣ sigma 1 (29 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs67 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have he151_1 : 1 ≤ b.factorization 151 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he151_2 : 2 ≤ b.factorization 151 := by
      by_contra hlt
      have heq1 : b.factorization 151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he151_1
      have hd : 3 ∣ sigma 1 (151 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 151), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs3 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have he151_3 : 3 ≤ b.factorization 151 := by
      by_contra hlt
      have heq2 : b.factorization 151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he151_2
      have hd : 5 ∣ sigma 1 (151 ^ (2 * 2)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 151), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs5 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq2 hd)
    have hl3 : 732541 * 29 ^ (2 * b.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * b.factorization 29)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 29) he29_2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 11932937665657 * 151 ^ (2 * b.factorization 151) ≤
        11853911588401 * sigma 1 (151 ^ (2 * b.factorization 151)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 151) he151_3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h2 hb0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 hl5 hl13) hl17) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h2 (by positivity) heq hb1 hL ratio_c2_h2
  · have he31_1 : 1 ≤ b.factorization 31 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he31_2 : 2 ≤ b.factorization 31 := by
      by_contra hlt
      have heq1 : b.factorization 31 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he31_1
      have hd : 3 ∣ sigma 1 (31 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs3 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have he31_3 : 3 ≤ b.factorization 31 := by
      by_contra hlt
      have heq2 : b.factorization 31 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he31_2
      have hd : 5 ∣ sigma 1 (31 ^ (2 * 2)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs5 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq2 hd)
    have he113_1 : 1 ≤ b.factorization 113 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have hl3 : 917087137 * 31 ^ (2 * b.factorization 31) ≤ 887503681 * sigma 1 (31 ^ (2 * b.factorization 31)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 31) he31_3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 12883 * 113 ^ (2 * b.factorization 113) ≤ 12769 * sigma 1 (113 ^ (2 * b.factorization 113)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 113) he113_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h2 hb0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 hl5 hl13) hl17) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h2 (by positivity) heq hb1 hL ratio_c3_h2
  · have he41_1 : 1 ≤ b.factorization 41 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have he41_2 : 2 ≤ b.factorization 41 := by
      by_contra hlt
      have heq1 : b.factorization 41 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he41_1
      have hd : 1723 ∣ sigma 1 (41 ^ (2 * 1)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 41), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs1723 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq1 hd)
    have he41_3 : 3 ≤ b.factorization 41 := by
      by_contra hlt
      have heq2 : b.factorization 41 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he41_2
      have hd : 5 ∣ sigma 1 (41 ^ (2 * 2)) := by
        rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 41), Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      exact hs5 (dvd_sigma_of_factorization_eq_h2 hb0 (by decide) heq2 hd)
    have he59_1 : 1 ≤ b.factorization 59 := hf_ge1 (by decide) (by rw [hpf]; simp)
    have hl3 : 4868856847 * 41 ^ (2 * b.factorization 41) ≤
        4750104241 * sigma 1 (41 ^ (2 * b.factorization 41)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 41) he41_3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have hl4 : 3541 * 59 ^ (2 * b.factorization 59) ≤ 3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
      have h := sigma_p2e_lower_h2 (by decide : Nat.Prime 59) he59_1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    obtain ⟨hbsq, hs0⟩ := factor_b5_h2 hb0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
    have hL := lo_step_h2 (lo_step_h2 (lo_step_h2 (lo_step_h2 hl5 hl13) hl17) hl3) hl4
    rw [← hbsq, ← hs0] at hL
    exact elim_final_h2 (by positivity) heq hb1 hL ratio_c4_h2
