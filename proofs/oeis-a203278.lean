/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 56e471c046c39753933228043b23c1a295ab665a).
Proof from @NOELOO6 (PR #106341, commit 2f57bd4fdd5595956915e4421527da2848b7ec63).
Source: https://github.com/NOELOO6/open-math-agents/blob/2f57bd4fdd5595956915e4421527da2848b7ec63/proofs/oeis-a203278.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a203278

/-!
Author: NOELOO6 (prime-row consequences). License: Apache-2.0.
Denominator theorem: RoaringRagnar, LeftToSolve PR #91381.
The polynomial model follows max-otc, LeftToSolve PR #70563.
-/

/-!
Adapted from RoaringRagnar's Lean proof of the square-power factorial denominator formula
in LeftToSolve PR #91381 at revision ee47bc1f1c2544a736967c855269aa102d1bd958.
The proof credits the family argument in PR #89825. Apache License 2.0, copyright 2026
Guillaume Baud and the Left to Solve contributors. This edition divides the prerequisite
into modules and retains the lemmas needed for the prime-row corollaries.
-/

/-!
The square-power generalized factorial of Shevelev and Moses.
The Newton expansion gives a pole bound for each partition, and the
extremal coefficient in the residue field makes the bound exact.
-/
open Finset PowerSeries
open scoped PowerSeries

namespace SquareFactorial

noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma geom_mul (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [geom]
  | succ j => simp [coeff_succ_mul_X, geom, pow_succ]

lemma geom_deriv (c : ℚ) : derivative ℚ (geom c) = C c * geom c * geom c := by
  have h := congrArg (derivative ℚ) (geom_mul c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  calc
    derivative ℚ (geom c) = (derivative ℚ (geom c) * (1 - C c * X)) * geom c := by
      rw [mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]
    _ = _ := by linear_combination geom c * h

noncomputable def values (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def moments (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^2)^(n+1)

lemma values_step (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (k : ℕ) :
    values Q (k+1) = values Q k * geom (((k+1 : ℕ) : ℚ)^2) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^2
  have h : values Q (k+1) * (1 - C c * X) = values Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [values, h0]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, values, coeff_mk]
      rw [hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * geom c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]

lemma moments_step (k : ℕ) :
    moments (k+1) = moments k + C (((k+1 : ℕ) : ℚ)^2) * geom (((k+1 : ℕ) : ℚ)^2) := by
  ext n
  simp only [map_add, coeff_C_mul, moments, geom, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem newton_series (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (k : ℕ) :
    derivative ℚ (values Q k) = values Q k * moments k := by
  induction k with
  | zero =>
    have h : values Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [values, h0]
      | succ j => simpa [values] using hQ j 0
    have hm : moments 0 = 0 := by ext; simp [moments]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [values_step Q h0 hQ, moments_step, Derivation.leibniz, ih, geom_deriv]
    simp only [smul_eq_mul]
    ring

noncomputable def powerSum (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma eval_powerSum (k e : ℕ) : (powerSum e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [powerSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem newton_poly (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * powerSum (2*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (newton_series Q h0 hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_powerSum]
  simpa only [values, moments, coeff_mk, ← pow_mul] using h

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma integral_prime_bernoulli (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (p : ℚ) * bernoulli' j ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | hodd
  · rw [show j = 2*k by omega, bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k) with hI
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he, mul_sub, mul_sum]
    apply A.sub_mem (A.mul_mem (natCast_mem A _) (intCast_mem A _))
    apply A.sum_mem; intro q hq
    have hp : p.Prime := Fact.out
    have hqp := (Finset.mem_filter.mp hq).2.1
    by_cases h : p = q
    · subst q
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp [hne]
    · apply A.mul_mem (natCast_mem A _)
      apply Rat.padicValuation_le_one_iff.mpr
      rw [one_div, Rat.inv_natCast_den, if_neg hqp.ne_zero]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  · by_cases h1 : j = 1
    · subst j; rw [bernoulli'_one]
      by_cases h : p = 2
      · subst p; norm_num
      · apply A.mul_mem (natCast_mem A _)
        apply Rat.padicValuation_le_one_iff.mpr
        norm_num
        exact fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    · rw [bernoulli'_eq_zero_of_odd hodd (by rcases hodd with ⟨k,hk⟩; omega), mul_zero]
      exact A.zero_mem

noncomputable def localPolys (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma constant_local (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ localPolys p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma x_local (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ localPolys p :=
  ⟨Polynomial.X, by simp⟩

lemma local_coeff (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ localPolys p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

noncomputable def coeffDen (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree+1)).lcm (fun j => (P.coeff j).den)

lemma coeffDen_ne_zero (P : Polynomial ℚ) : coeffDen P ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

lemma coeffDen_bound (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) (D : ℕ) (hD : D ≠ 0)
    (hP : Polynomial.C (D : ℚ) * P ∈ localPolys p) :
    (coeffDen P).factorization p ≤ D.factorization p := by
  rw [coeffDen, Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le; intro i hi
  have hlocal := local_coeff p hP i
  rw [Polynomial.coeff_C_mul] at hlocal
  let c := P.coeff i
  have hunit : ¬ p ∣ ((D : ℚ) * c).den := Rat.padicValuation_le_one_iff.mp hlocal
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D : ℚ) * c) * (D : ℚ)⁻¹ = c := by field_simp
  have hd := Rat.mul_den_dvd ((D : ℚ) * c) (D : ℚ)⁻¹
  rw [he, Rat.inv_natCast_den, if_neg hD] at hd
  have hf := (Nat.factorization_le_iff_dvd (Rat.den_nz c) (Nat.mul_ne_zero (Rat.den_nz _) hD)).mpr hd p
  simpa [Nat.factorization_mul (Rat.den_nz _) hD, Nat.factorization_eq_zero_of_not_dvd hunit] using hf

lemma inv_local (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  apply Rat.padicValuation_le_one_iff.mpr
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  rwa [Rat.inv_natCast_den, if_neg h0]

lemma good_bernoulli (p i : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hi : ¬(p-1) ∣ i) :
    bernoulli' i ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ho
  · have hik : i = 2*k := by omega
    rw [hik] at hi ⊢
    rw [bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k)
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he]
    apply A.sub_mem (intCast_mem A _); apply A.sum_mem; intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq',hq''⟩
    rw [one_div]
    apply inv_local
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hd
    exact hi (h ▸ hq'')
  · by_cases h : i = 1
    · subst i; rw [bernoulli'_one, one_div]
      exact inv_local p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rw [bernoulli'_eq_zero_of_odd ho (by rcases ho with ⟨a,ha⟩; omega)]
      exact A.zero_mem

lemma clear_small_divisor (p u n : ℕ) [Fact p.Prime] (hn : 0<n) (hsize : n<p^(u+1)) :
    ((p : ℚ)^u / n) ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  obtain ⟨e,m,hpm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hmp : 0 < m := by apply Nat.pos_of_ne_zero; rintro rfl; exact hpm (dvd_zero p)
  have heu : e≤u := by
    have hle : p^e ≤ n := he ▸ Nat.le_mul_of_pos_right _ hmp
    have := (pow_lt_pow_iff_right₀ hp.one_lt).mp (lt_of_le_of_lt hle hsize)
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le heu
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hrewrite : ((p : ℚ)^(e+v)/n) = p^v * (m : ℚ)⁻¹ := by
    rw [he, Nat.cast_mul, Nat.cast_pow, pow_add]; field_simp
  rw [hrewrite]
  exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _) (inv_local p m hpm)

noncomputable def scaledBlock (p k j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((p : ℚ)^k / j) * powerSum (2*j)

lemma scaled_block_of_terms (p k j : ℕ) [Fact p.Prime]
    (h : ∀ i < 2*j+1, (p : ℚ)^k / (j * (2*j+1)) *
      (bernoulli' i * (↑((2*j+1).choose i) : ℚ)) ∈ (Rat.padicValuation p).integer) :
    scaledBlock p k j ∈ localPolys p := by
  rw [scaledBlock, powerSum, Finset.mul_sum]
  apply (localPolys p).sum_mem; intro i hi
  rw [← mul_assoc, ← map_mul]
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  convert h i (Finset.mem_range.mp hi) using 1
  push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma crude_block (p k j : ℕ) [Fact p.Prime] (_hj : 0<j)
    (hb : (p : ℚ)^k / (j * (2*j+1)) ∈ (Rat.padicValuation p).integer) :
    scaledBlock p (k+1) j ∈ localPolys p := by
  apply scaled_block_of_terms; intro i hi
  have h := Subring.mul_mem _ (Subring.mul_mem _ hb (integral_prime_bernoulli p i))
    (natCast_mem (Rat.padicValuation p).integer ((2*j+1).choose i))
  convert h using 1; rw [pow_succ]; ring

lemma bernoulli_mul_choose (p N i : ℕ) [Fact p.Prime] (hp : 3≤p)
    (hbad : i ≠ 0 → (p-1) ∣ i → p ∣ N.choose i) :
    bernoulli' i * (N.choose i : ℚ) ∈ (Rat.padicValuation p).integer := by
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases h : (p-1) ∣ i
  · obtain ⟨t,ht⟩ := hbad h0 h
    rw [ht,Nat.cast_mul,←mul_assoc,mul_comm (bernoulli' _)]
    exact Subring.mul_mem _ (integral_prime_bernoulli p i) (natCast_mem _ _)
  · exact Subring.mul_mem _ (good_bernoulli p i hp h) (natCast_mem _ _)

lemma block_of_small_factors (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hjlt : j<p^(k+1)) (hNlt : 2*j+1<p^(k+1)) :
    scaledBlock p (k+1) j ∈ localPolys p := by
  apply crude_block p k j hj
  have he : ((2*j+1 : ℕ) : ℚ) = 2*(j : ℚ)+1 := by push_cast; ring
  by_cases hd : p ∣ j
  · have hN : ¬p ∣ 2*j+1 := by
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)]
      exact (Fact.out : p.Prime).not_dvd_one
    rw [← he, div_mul_eq_div_div, div_eq_mul_inv _ (↑(2*j+1) : ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor p k j hj hjlt) (inv_local p _ hN)
  · rw [← he, mul_comm (j:ℚ), div_mul_eq_div_div, div_eq_mul_inv _ (j:ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor p k _ (by omega) hNlt) (inv_local p j hd)


lemma double_index_unit (p j : ℕ) [Fact p.Prime] (h : p ∣ j) :
    ¬ p ∣ 2*j+1 := by
  rw [Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)]
  exact (Fact.out : p.Prime).not_dvd_one

lemma unscaled_factor (p j : ℕ) [Fact p.Prime] (hj : ¬p ∣ j) (hN : ¬p ∣ 2*j+1) :
    (p : ℚ)^0 / (j*(2*j+1)) ∈ (Rat.padicValuation p).integer := by
  have he : (p : ℚ)^0 / (j*(2*j+1)) = (j : ℚ)⁻¹ * ((2*j+1 : ℕ) : ℚ)⁻¹ := by
    push_cast
    simp [mul_comm]
  rw [he]
  exact Subring.mul_mem _ (inv_local p j hj) (inv_local p _ hN)

lemma square_first_block (p d : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 2*d+1=p) :
    scaledBlock p 1 d ∈ localPolys p := by
  have hden : (p : ℚ)^1 / (d*(2*d+1)) ∈ (Rat.padicValuation p).integer := by
    have he : 2*(d : ℚ)+1 = p := by exact_mod_cast hd
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [he,pow_one,div_mul_eq_div_div_swap,div_self hpq,one_div]
    exact inv_local p d (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply scaled_block_of_terms
  intro i hi
  apply Subring.mul_mem _ hden
  apply bernoulli_mul_choose p _ i hp
  rw [hd] at hi ⊢
  intro hi0 _
  exact (Fact.out : p.Prime).dvd_choose_self hi0 hi

lemma odd_square_exp_bound (p k : ℕ) (hp : 3≤p) (hk : 2≤k) : (k+1)*p ≤ p^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_two]; exact Nat.mul_le_mul_right p hp
  | succ k hk ih =>
    rw [pow_succ]
    calc
      (k+1+1)*p ≤ ((k+1)*p)*2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem odd_square_block (p d j : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 2*d+1=p) (hj : 0<j) :
    scaledBlock p (j/d) j ∈ localPolys p := by
  have hd0 : 0<d := by omega
  have hm := Nat.mod_add_div j d
  have hr := Nat.mod_lt j hd0
  generalize hk : j/d = k
  rw [hk] at hm
  rcases k with _|k
  · have hjd : j<d := by simp at hm; omega
    have hN : 2*j+1<p := by omega
    have hden := unscaled_factor p j (Nat.not_dvd_of_pos_of_lt hj (by omega))
      (Nat.not_dvd_of_pos_of_lt (by omega) hN)
    apply scaled_block_of_terms
    intro i hi
    apply Subring.mul_mem _ hden
    apply bernoulli_mul_choose p _ i hp
    intro hi0 h
    exact False.elim (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (by omega : i<p-1) h)
  · cases k with
    | zero =>
      change scaledBlock p 1 j ∈ _
      by_cases he : j=d
      · subst j; exact square_first_block p d hp hd
      have hjlt : j<p := by simp at hm; omega
      have hNlt : 2*j+1 < 2*p := by simp at hm; omega
      have hNu : ¬p ∣ 2*j+1 := by
        rintro ⟨b,hb⟩
        have hb2 : b<2 := by by_contra! h; have hm := Nat.mul_le_mul_left p h; omega
        interval_cases b <;> simp_all; omega
      exact crude_block p 0 j hj
        (unscaled_factor p j (Nat.not_dvd_of_pos_of_lt hj hjlt) hNu)
    | succ k =>
      have hb : j < (k+3)*d := by
        calc
          j = j%d + (k+2)*d := by simpa [Nat.mul_comm] using hm.symm
          _ < d + (k+2)*d := Nat.add_lt_add_right hr _
          _ = _ := by ring
      have hbound : 2*j+1 < p^(k+2) := by
        apply lt_of_lt_of_le _ (odd_square_exp_bound p (k+2) hp (by omega))
        rw [show k+2+1=k+3 by omega]
        have h : (k+3)*p = 2*((k+3)*d)+(k+3) := by rw [←hd]; ring
        omega
      exact block_of_small_factors p (k+1) j hj (lt_trans (by omega : j<2*j+1) hbound) hbound

lemma dyadic_square_local (j : ℕ) (hj : 0<j) : scaledBlock 2 j j ∈ localPolys 2 := by
  have hpow : j<2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have he : j-1+1=j := by omega
  have hn : ¬2 ∣ 2*j+1 := by omega
  have hden :
      (2 : ℚ)^(j-1)/(j*(2*j+1)) ∈ (Rat.padicValuation 2).integer := by
    have he' : ((2*j+1 : ℕ):ℚ) = 2*(j:ℚ)+1 := by push_cast; ring
    rw [←he',div_mul_eq_div_div,div_eq_mul_inv _ (↑(2*j+1) : ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor 2 (j-1) j hj (he ▸ hpow)) (inv_local 2 _ hn)
  simpa [he] using crude_block 2 (j-1) j hj hden

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma ternary_square_strict (j : ℕ) (hj : 2≤j) :
    scaledBlock 3 (j-1) j ∈ localPolys 3 := by
  by_cases h : j=2
  · subst j
    exact crude_block 3 0 2 (by decide) (unscaled_factor 3 2 (by decide) (by decide))
  have hsize : 2*j+1 < 3^(j-1) := by
    have hj3 : 3≤j := by omega
    induction j, hj3 using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-1=(j-1)+1 by omega,pow_succ]
      omega
  have he : j-2+1=j-1 := by omega
  have hsize' : 2*j+1 < 3^(j-2+1) := by rwa [he]
  simpa [he] using block_of_small_factors 3 (j-2) j (by omega)
    (lt_trans (by omega : j<2*j+1) hsize') hsize'


end SquareFactorial

open Finset PowerSeries
open scoped PowerSeries

open PowerSeries Finset
open scoped PowerSeries

namespace SquareFactorial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def expFactor (j : ℕ) (b : R) : R⟦X⟧ :=
  (rescale b (exp R)).subst ((X : R⟦X⟧)^j)

theorem coeff_expFactor {j : ℕ} (hj : j ≠ 0) (b : R) (k : ℕ) :
    coeff k (expFactor j b) = if j ∣ k then
      b^(k/j) * algebraMap ℚ R (1 / (k/j).factorial) else 0 := by
  simp [expFactor, coeff_subst_X_pow hj, coeff_rescale]

lemma deriv_rescale_exp (b : R) :
    derivative R (rescale b (exp R)) = rescale b (exp R) * C b := by
  ext n
  have h := congrArg (coeff n) (derivative_exp R)
  rw [coeff_derivative] at h
  rw [coeff_derivative, coeff_mul_C, coeff_rescale, coeff_rescale, pow_succ]
  linear_combination (b ^ n * b) * h

lemma deriv_expFactor {j : ℕ} (hj : j≠0) (b : R) :
    derivative R (expFactor j b) = expFactor j b * (C ((j : R)*b) * X^(j-1)) := by
  have hg : HasSubst ((X : R⟦X⟧)^j) := .X_pow hj
  rw [expFactor, derivative_subst hg, deriv_rescale_exp, subst_mul hg, show (C b).subst (X^j : R⟦X⟧) = C b from subst_C b]
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul]
  ring

theorem deriv_expProduct (s : Finset ℕ) (b : ℕ → R) (hs : 0 ∉ s) :
    derivative R (∏ j ∈ s, expFactor j (b j)) =
      (∏ j ∈ s, expFactor j (b j)) *
        ∑ j ∈ s, C ((j : R)*b j) * X^(j-1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hne : j≠0 := by rintro rfl; simp at hs
    have hs' : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, deriv_expFactor hne, ih hs']
    simp only [smul_eq_mul]; ring

omit [Algebra ℚ R] in
lemma coeff_log_poly (a : ℕ → R) {k N : ℕ} (hk : k<N) :
    coeff k (∑ j ∈ Icc 1 N, C (a j) * X^(j-1)) = a (k+1) := by
  rw [map_sum, Finset.sum_eq_single (k+1)]
  · simp [coeff_C_mul]
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · simp [show k+1 ≤ N by omega]

/-- A Newton recurrence determines the coefficients through the chosen truncation order. -/
theorem coeff_product_of_newton [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (N k : ℕ) (hk : k≤N) :
    coeff k (∏ j ∈ Icc 1 N, expFactor j (b j)) = a k := by
  let P := ∏ j ∈ Icc 1 N, expFactor j (b j)
  change coeff k P = a k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [h0, coeff_zero_eq_constantCoeff, show P = _ by rfl, map_prod]
      apply Finset.prod_eq_one; intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      rw [← coeff_zero_eq_constantCoeff, coeff_expFactor (by omega)]
      simp
    | succ k =>
      apply mul_right_cancel₀ (show (k : R)+1≠0 by exact_mod_cast (Nat.succ_ne_zero k))
      rw [← coeff_derivative, hrec]
      have h := deriv_expProduct (Icc 1 N) b (by simp)
      change derivative R P = P * _ at h
      rw [h, coeff_mul]
      apply Finset.sum_congr rfl; intro ij hij
      have he : ij.1+ij.2=k := by simpa using hij
      rw [ih _ (by omega) (by omega), coeff_log_poly (fun j => (j : R)*b j) (by omega)]
      
theorem expansion_of_newton [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (n : ℕ) :
    a n = ∑ l ∈ (Icc 1 n).finsuppAntidiag n, ∏ j ∈ Icc 1 n,
      if j ∣ l j then b j^(l j / j) * algebraMap ℚ R (1/(l j / j).factorial) else 0 := by
  rw [← coeff_product_of_newton a b h0 hrec n n le_rfl, PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.prod_congr rfl; intro j hj
  exact coeff_expFactor (by have := (Finset.mem_Icc.mp hj).1; omega) _ _

omit [CommRing R] [Algebra ℚ R] in
theorem factorial_budget (p d s t q : ℕ) [Fact p.Prime]
    (hd : d ≤ p-1) (hs : s ≤ q) (ht : t < d*(q-s+1)) :
    s + padicValNat p s.factorial + padicValNat p t.factorial ≤
    q + padicValNat p q.factorial := by
  have hs' : padicValNat p s.factorial ≤ padicValNat p q.factorial := by
    rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial hs) p
  have ht' : padicValNat p t.factorial ≤ q-s := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · have hl := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p htpos.ne'
      have hb := Nat.mul_le_mul_right (q-s+1) hd
      by_contra! hh
      have hm := Nat.mul_le_mul_left (p-1) hh
      change (p-1)*(q-s+1) ≤ (p-1)*padicValNat p t.factorial at hm
      exact (not_lt_of_ge hm) (lt_of_lt_of_le (lt_trans hl ht) hb)
  omega

/-- Predicted odd-prime pole order at total weight n. -/
def poleBudget (p d n : ℕ) : ℕ :=
  n/d + padicValNat p (n/d).factorial

theorem factorial_valuation_mono (p : ℕ) [Fact p.Prime] {a b : ℕ} (h : a≤b) :
    padicValNat p a.factorial ≤ padicValNat p b.factorial := by
  rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h) p

theorem poleBudget_add (p d a b : ℕ) [Fact p.Prime] :
    poleBudget p d a + poleBudget p d b ≤ poleBudget p d (a+b) := by
  have hq : a/d+b/d ≤ (a+b)/d := Nat.div_add_div_le_add_div
  have hprod : (a/d).factorial * (b/d).factorial ∣ ((a+b)/d).factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial hq)
  have hval := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr hprod p
  simp only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] at hval
  unfold poleBudget; omega

theorem multiplicity_budget (p d j m : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d ≤ p-1)
    (hj : 0<j) :
    (j/d)*m + padicValNat p m.factorial ≤ poleBudget p d (j*m) := by
  let q := (j*m)/d
  have hq : (j/d)*m ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc
      j / d * m * d = (j / d * d) * m := by ring
      _ ≤ j*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  by_cases h : j<d
  · rw [Nat.div_eq_of_lt h, zero_mul, zero_add]
    have ht : m < d*(q-0+1) := by
      simp only [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
      have he := Nat.mod_add_div (j*m) d
      have hr := Nat.mod_lt (j*m) hd
      have hm : m ≤ j*m := Nat.le_mul_of_pos_left _ hj
      dsimp [q]; omega
    simpa [poleBudget,q] using factorial_budget p d 0 m q hsmall (Nat.zero_le _) ht
  · have hk : 1 ≤ j/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hm : m ≤ q := (Nat.le_mul_of_pos_left _ hk).trans hq
    exact Nat.add_le_add hq (factorial_valuation_mono p hm)

theorem partition_budget {ι : Type*} (p d : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d≤p-1)
    (s : Finset ι) (j m : ι → ℕ) (hj : ∀ i ∈ s, 0<j i) :
    (∑ i ∈ s, (((j i)/d)*(m i) + padicValNat p (m i).factorial)) ≤
      poleBudget p d (∑ i ∈ s, j i*m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add (multiplicity_budget p d _ _ hd hsmall (hj _ (mem_insert_self _ _)))
      (ih fun t ht => hj t (mem_insert_of_mem ht))).trans (poleBudget_add p d _ _)

lemma factorialVal_add_le (p a b : ℕ) [Fact p.Prime] :
    padicValNat p a.factorial + padicValNat p b.factorial ≤ padicValNat p (a+b).factorial := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  simpa only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] using h

theorem replacement_factorial_bound {ι : Type*} (p : ℕ) [Fact p.Prime] (u : Finset ι)
    (m s t : ι → ℕ) (h : ∀ i ∈ u, m i ≤ s i ∨ m i ≤ t i) :
    (∑ i ∈ u, padicValNat p (m i).factorial) ≤
      padicValNat p (∑ i ∈ u, s i).factorial + padicValNat p (∑ i ∈ u, t i).factorial := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    have hprev := ih (fun a ha => h a (mem_insert_of_mem ha))
    have hs := factorialVal_add_le p (s i) (∑ a ∈ u, s a)
    have ht := factorialVal_add_le p (t i) (∑ a ∈ u, t a)
    rcases h i (mem_insert_self i u) with h | h
    · have := factorial_valuation_mono p h; omega
    · have := factorial_valuation_mono p h; omega

lemma replaced_count {j d : ℕ} (hj : 0<j) (hd : 2≤d) :
    1 ≤ j/d+j%d ∧ (j/d+j%d=1 ↔ j=1 ∨ j=d) := by
  have he := Nat.mod_add_div j d
  constructor
  · by_cases h : j<d
    · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,zero_add]; omega
    · have hq : 1≤j/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by omega)
      exact hq.trans (Nat.le_add_right _ _)
  · constructor
    · intro h
      rcases Nat.eq_zero_or_pos (j/d) with z | hp
      · rw [z, mul_zero, add_zero] at he
        omega
      · have hq : j/d=1 := by omega
        have hr : j%d=0 := by omega
        rw [hq,hr,mul_one,zero_add] at he
        exact Or.inr he.symm
    · rintro (rfl|rfl)
      · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp [Nat.div_self (by omega : 0<j)]

end SquareFactorial


namespace SquareFactorial

noncomputable def blockWeight (j : ℕ) : Polynomial ℚ :=
    Polynomial.C (j : ℚ)⁻¹ * powerSum (2*j)

theorem squareExpansion (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) (n : ℕ) :
    Q n = ∑ l ∈ (Finset.Icc 1 n).finsuppAntidiag n, ∏ j ∈ Finset.Icc 1 n,
      if j ∣ l j then blockWeight j^(l j / j) *
        algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0 := by
  apply expansion_of_newton Q blockWeight h0
  intro k
  convert newton_poly Q h0 hQ k using 1
  · simp [map_add]
  · apply Finset.sum_congr rfl; intro ij hij
    have he : (↑(ij.2+1) : Polynomial ℚ) * blockWeight (ij.2+1) =
        powerSum (2*(ij.2+1)) := by
      unfold blockWeight
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul]
      rw [mul_inv_cancel₀ (by positivity), map_one, one_mul]
    rw [he]
end SquareFactorial


namespace SquareFactorial

lemma primePow_local (p k : ℕ) [Fact p.Prime] :
    (p : Polynomial ℚ)^k ∈ localPolys p :=
  (localPolys p).pow_mem (natCast_mem _ p) _

lemma valuation_clear (p n : ℕ) [Fact p.Prime] (hn : n≠0) :
    (p : ℚ)^(padicValNat p n) / n ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p n * (Nat.divMaxPow n p : ℚ) = n := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p n
  have hu := inv_local p _ (Nat.not_dvd_divMaxPow hp.one_lt hn)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]
  exact hu

lemma scaledBlock_eq (p k j : ℕ) :
    scaledBlock p k j = (p : Polynomial ℚ)^k * blockWeight j := by
  unfold scaledBlock blockWeight
  rw [←mul_assoc, ←Polynomial.C_eq_natCast, ←map_pow, ←map_mul, div_eq_mul_inv]

lemma scaledBlock_mono (p j a b : ℕ) [Fact p.Prime] (hab : a≤b)
    (h : scaledBlock p a j ∈ localPolys p) : scaledBlock p b j ∈ localPolys p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [scaledBlock_eq] at h ⊢
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact (localPolys p).mul_mem (primePow_local p t) h

lemma multiplicity_local (p d j m : ℕ) [Fact p.Prime]
    (h : scaledBlock p (j/d) j ∈ localPolys p) :
    (p : Polynomial ℚ)^((j/d)*m+padicValNat p m.factorial) *
      (blockWeight j^m * algebraMap ℚ (Polynomial ℚ) (1/m.factorial)) ∈ localPolys p := by
  have ha := (localPolys p).pow_mem h m
  rw [scaledBlock_eq, mul_pow, ←pow_mul] at ha
  have hb := constant_local p _ (valuation_clear p m.factorial (Nat.factorial_ne_zero _))
  rw [div_eq_mul_inv, map_mul, map_pow, Polynomial.C_eq_natCast] at hb
  have hab := (localPolys p).mul_mem ha hb
  rw [pow_add, Polynomial.algebraMap_eq, one_div]
  convert hab using 1; ring

lemma partition_local (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) :
    (p : Polynomial ℚ)^(poleBudget p d n) * (∏ j ∈ Icc 1 n, if j ∣ l j then
      blockWeight j^(l j/j) * algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0)
      ∈ localPolys p := by
  classical
  by_cases h : ∀ j ∈ Icc 1 n, j ∣ l j
  · let m := fun j => l j/j
    let e := fun j => (j/d)*m j + padicValNat p (m j).factorial
    have hsum : (∑ j ∈ Icc 1 n, j*m j) = n := by
      convert (mem_finsuppAntidiag.mp hl).1 using 1
      exact sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
    have he := partition_budget p d hd hdp (Icc 1 n) id m (fun j hj => (mem_Icc.mp hj).1)
    change (∑ j ∈ Icc 1 n, e j) ≤ poleBudget p d (∑ j ∈ Icc 1 n, j*m j) at he
    rw [hsum] at he
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
    rw [ht, Nat.add_comm, pow_add, mul_assoc]
    apply (localPolys p).mul_mem (primePow_local p t)
    rw [←prod_pow_eq_pow_sum, ←prod_mul_distrib]
    apply (localPolys p).prod_mem
    intro j hj
    rw [if_pos (h j hj)]
    exact multiplicity_local p d j _ (hb _ (mem_Icc.mp hj).1)
  · push Not at h
    obtain ⟨j,hj,hbad⟩ := h
    rw [prod_eq_zero hj (if_neg hbad), mul_zero]
    exact (localPolys p).zero_mem


end SquareFactorial


namespace SquareFactorial

abbrev pIntegers (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

local instance pIntegersLocal (p : ℕ) [Fact p.Prime] : IsLocalRing (pIntegers p) :=
  inferInstanceAs (IsLocalRing (Rat.padicValuation p).valuationSubring)

abbrev residueK (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (pIntegers p)

noncomputable def liftEquiv (p : ℕ) [Fact p.Prime] :
    Polynomial (pIntegers p) ≃+* localPolys p := by
  let f := Polynomial.mapRingHom (pIntegers p).subtype
  apply RingEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    exact Polynomial.map_injective _ Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨x,u,hu⟩
    exact ⟨u, Subtype.ext hu⟩

noncomputable def reducePoly (p : ℕ) [Fact p.Prime] :
    localPolys p →+* Polynomial (residueK p) :=
  (Polynomial.mapRingHom (IsLocalRing.residue (pIntegers p))).comp (liftEquiv p).symm.toRingHom

lemma reducePoly_coeff (p : ℕ) [Fact p.Prime] (P : localPolys p) (i : ℕ) :
    (reducePoly p P).coeff i = IsLocalRing.residue _ ⟨P.val.coeff i,local_coeff p P.property i⟩ := by
  obtain ⟨A,rfl⟩ := (liftEquiv p).surjective P
  simp only [reducePoly, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  change (A.map _).coeff i = _
  rw [Polynomial.coeff_map]
  congr 1
  apply Subtype.ext
  change (A.coeff i : ℚ) = (A.map (pIntegers p).subtype).coeff i
  simp

lemma residue_prime_zero (p : ℕ) [Fact p.Prime] : (p : residueK p) = 0 := by
  rw [←map_natCast (IsLocalRing.residue (pIntegers p))]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
  exact (Int.padicValuation_lt_one_iff (p:=p) (x:=(p : ℤ))).mpr (dvd_refl _)

lemma reducePoly_prime_mul (p : ℕ) [Fact p.Prime] (P : localPolys p) :
    reducePoly p ((p : localPolys p)*P) = 0 := by
  rw [map_mul, map_natCast, ← Polynomial.C_eq_natCast, residue_prime_zero, map_zero, zero_mul]

lemma denom_scaled_local (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    Polynomial.C (coeffDen P : ℚ) * P ∈ localPolys p := by
  let D := coeffDen P
  change Polynomial.C (D : ℚ) * P ∈ _
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply (localPolys p).sum_mem
  intro i hi
  rw [←mul_assoc, ←map_mul]
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  set a := P.coeff i
  have hd : a.den ∣ D := Finset.dvd_lcm hi
  obtain ⟨u,hu⟩ := hd
  have ha : (a.den : ℚ)*a = a.num := by
    have h := a.num_div_den
    exact (mul_comm _ _).trans ((eq_div_iff (by exact_mod_cast a.den_ne_zero)).mp h.symm)
  rw [hu,Nat.cast_mul,mul_right_comm,ha]
  exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

lemma minimal_scaled_local (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    (p : Polynomial ℚ)^((coeffDen P).factorization p) * P ∈ localPolys p := by
  let D := coeffDen P
  have hz : (D : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero P
  have hu := constant_local p _ (valuation_clear p D (coeffDen_ne_zero P))
  have h := (localPolys p).mul_mem hu (denom_scaled_local p P)
  rw [←mul_assoc, ←map_mul] at h
  change Polynomial.C ((p : ℚ)^padicValNat p D/D * D) * P ∈ _ at h
  rwa [div_mul_cancel₀ _ hz, map_pow, Polynomial.C_eq_natCast, ←Nat.factorization_def _ (Fact.out : p.Prime)] at h

theorem exact_denom_of_nonzero_reduction (p k : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (h : (p : Polynomial ℚ)^k * P ∈ localPolys p)
    (hne : reducePoly p ⟨_,h⟩ ≠ 0) : (coeffDen P).factorization p = k := by
  let v := (coeffDen P).factorization p
  have hupper : v≤k := by
    have h' := coeffDen_bound p P (p^k) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [Nat.factorization_pow_self (Fact.out : p.Prime)] at h'
    apply h'; simpa using h
  by_contra! hbad
  have hv : v+1≤k := by dsimp [v] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let A : localPolys p := ⟨_,minimal_scaled_local p P⟩
  have he : (⟨_,h⟩ : localPolys p) = (p : localPolys p)*(p^t*A) := by
    apply Subtype.ext
    change (p : Polynomial ℚ)^k * P = p*(p^t*(p^v*P))
    rw [ht,pow_add,pow_succ]; ring
  exact hne (he ▸ reducePoly_prime_mul p _)

lemma reducePoly_X (p : ℕ) [Fact p.Prime] :
    reducePoly p ⟨Polynomial.X,x_local p⟩ = Polynomial.X := by
  have he : (liftEquiv p) Polynomial.X = ⟨Polynomial.X,x_local p⟩ := by
    apply Subtype.ext
    change Polynomial.map (pIntegers p).subtype Polynomial.X = _
    simp
  rw [←he]
  simp [reducePoly]


end SquareFactorial

open Finset PowerSeries
open scoped PowerSeries

namespace SquareFactorial

open Polynomial in
lemma powerSum_degree_bound (e : ℕ) : (powerSum e).natDegree ≤ e+1 := by
  unfold powerSum
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

lemma powerSum_top (e : ℕ) : (powerSum e).coeff (e+1) = 1/(e+1) := by
  unfold powerSum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero]
  · intro i hi hi0
    have hne : e+1-i ≠ e+1 := by omega
    simp [Ne.symm hne]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

lemma block_degree_bound (j : ℕ) : (blockWeight j).natDegree ≤ 2*j+1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (powerSum_degree_bound _)

lemma block_top (j : ℕ) :
    (blockWeight j).coeff (2*j+1) = ((j : ℚ)*(2*j+1))⁻¹ := by
  rw [blockWeight, Polynomial.coeff_C_mul, powerSum_top]
  push_cast
  simp [one_div,mul_comm]

noncomputable def partitionWeight (u : Finset ℕ) (m : ℕ → ℕ) : Polynomial ℚ :=
  ∏ j ∈ u, blockWeight j^(m j) * Polynomial.C ((m j).factorial : ℚ)⁻¹

lemma partitionWeight_degree_bound (u : Finset ℕ) (m : ℕ → ℕ) :
    (partitionWeight u m).natDegree ≤ (∑ j ∈ u, (2*(j*m j)+m j)) := by
  unfold partitionWeight
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le_of_le (m j) (block_degree_bound j)).trans ?_)
  exact le_of_eq (by ring)

lemma replacement_weight (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ) :
    d*(∑ j ∈ u, (j/d)*m j) + (∑ j ∈ u, (j%d)*m j) = ∑ j ∈ u, j*m j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc, ←add_mul, add_comm, Nat.mod_add_div]

lemma replacement_amount (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j) :
    (∑ j∈u, m j) ≤ (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [←add_mul]
  exact Nat.le_mul_of_pos_left _ (replaced_count (hu j hj) hd).1

lemma replacement_amount_strict (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j)
    (h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d) :
    (∑ j∈u, m j) < (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  obtain ⟨j,hj,hm,h1,hdd⟩ := h
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [←add_mul]
    exact Nat.le_mul_of_pos_left _ (replaced_count (hu i hi) hd).1
  · refine ⟨j,hj,?_⟩
    rw [←add_mul]
    have hc := replaced_count (hu j hj) hd
    have hne : j/d+j%d≠1 := fun he => (hc.2.mp he).elim h1 hdd
    simpa using Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hc.1 hne.symm) hm

def partitionPole (p : ℕ) (u : Finset ℕ) (k m : ℕ → ℕ) : ℕ :=
  ∑ j ∈ u, (k j*m j + padicValNat p (m j).factorial)

lemma replacement_pole (p d : ℕ) [Fact p.Prime] (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    partitionPole p u (fun j => j/d) m ≤ s + padicValNat p s.factorial + padicValNat p t.factorial := by
  dsimp [partitionPole]
  rw [Finset.sum_add_distrib, add_assoc]
  apply Nat.add_le_add_left
  apply replacement_factorial_bound
  intro j hj
  by_cases hd : j<d
  · exact Or.inr (Nat.le_mul_of_pos_left _ (by rw [Nat.mod_eq_of_lt hd]; exact hu j hj))
  · rcases Nat.eq_zero_or_pos d with rfl|hd0
    · exact Or.inr (by simpa using Nat.le_mul_of_pos_left (m j) (hu j hj))
    · exact Or.inl (Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le hd0).2 (by omega)))

lemma replacement_pole_tight (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j = n)
    (he : partitionPole p u (fun j => j/d) m = poleBudget p d n) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    s + padicValNat p s.factorial + padicValNat p t.factorial = poleBudget p d n := by
  dsimp
  have hw := replacement_weight u d m
  rw [hn] at hw
  let s := ∑ j∈u, (j/d)*m j
  let t := ∑ j∈u, (j%d)*m j
  change d*s+t=n at hw
  change s + padicValNat p s.factorial + padicValNat p t.factorial = _
  have hlo := replacement_pole p d u m hu
  rw [he] at hlo
  refine le_antisymm ?_ hlo
  have hs : s≤n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm, ←hw]; omega)
  have hq := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  have hdsub : d*(n/d-s)=d*(n/d)-d*s := Nat.mul_sub ..
  have ht : t<d*(n/d-s+1) := by
    rw [Nat.mul_add, mul_one,hdsub]
    omega
  exact factorial_budget p d s t (n/d) hdp hs ht

end SquareFactorial


namespace SquareFactorial

noncomputable def normalizedFactorial (p m : ℕ) [Fact p.Prime] : localPolys p :=
  ⟨_,constant_local p _ (valuation_clear p m.factorial (Nat.factorial_ne_zero _))⟩

noncomputable def normalizedPartition (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p) : localPolys p :=
  u.attach.prod fun j =>
    (⟨_,hb j j.property⟩ : localPolys p)^(m j) * normalizedFactorial p (m j)

lemma normalizedFactorial_eq (p m : ℕ) [Fact p.Prime] :
    (normalizedFactorial p m : Polynomial ℚ) =
      Polynomial.C ((Nat.divMaxPow m.factorial p : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p m.factorial * (Nat.divMaxPow m.factorial p : ℚ) = m.factorial := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p m.factorial
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change Polynomial.C ((p : ℚ)^padicValNat p m.factorial / m.factorial) = _
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]

lemma normalizedPartition_eq (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p) :
    (normalizedPartition p u k m hb : Polynomial ℚ) =
      (p : Polynomial ℚ)^(partitionPole p u k m) * partitionWeight u m := by
  change ((localPolys p).subtype (normalizedPartition p u k m hb)) = _
  unfold normalizedPartition partitionPole partitionWeight
  rw [map_prod]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach u]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [map_mul,map_pow]
  change (scaledBlock p (k j) j)^(m j) * Polynomial.C ((p : ℚ)^padicValNat p (m j).factorial /
    (m j).factorial) = _
  rw [scaledBlock_eq, mul_pow, ←pow_mul, div_eq_mul_inv, map_mul,map_pow,
    Polynomial.C_eq_natCast, pow_add]
  ring

lemma residue_from_pole (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p)
    (e : ℕ) (he : partitionPole p u k m ≤ e) :
    ∃ h : (p : Polynomial ℚ)^e * partitionWeight u m ∈ localPolys p,
      reducePoly p ⟨_,h⟩ =
        if e = partitionPole p u k m then reducePoly p (normalizedPartition p u k m hb) else 0 := by
  classical
  have hv := normalizedPartition_eq p u k m hb
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
  let A := normalizedPartition p u k m hb
  let B := (p : localPolys p)^t*A
  have heq : (B : Polynomial ℚ) = (p : Polynomial ℚ)^e*partitionWeight u m := by
    change (p : Polynomial ℚ)^t * (A : Polynomial ℚ) = _
    rw [hv, ht, pow_add]; ring
  refine ⟨heq ▸ B.property,?_⟩
  have hB : (⟨_,heq ▸ B.property⟩ : localPolys p)=B := Subtype.ext heq.symm
  rw [hB]
  cases t with
  | zero => simp [B,A,ht]
  | succ t =>
    have hne : e ≠ partitionPole p u k m := by omega
    rw [if_neg hne]
    change reducePoly p ((p : localPolys p)^(t+1)*A) = 0
    rw [pow_succ', mul_assoc, reducePoly_prime_mul]

lemma reducePoly_degree_bound (p : ℕ) [Fact p.Prime] (P : localPolys p) :
    (reducePoly p P).natDegree ≤ P.val.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [reducePoly_coeff]
  have hz : (⟨P.val.coeff i,local_coeff p P.property i⟩ : pIntegers p) = 0 :=
    Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  rw [hz,map_zero]

lemma scalar_inverse_residue_nonzero (p n : ℕ) [Fact p.Prime] (hn : ¬p ∣ n)
    (h : (n : ℚ)⁻¹ ∈ pIntegers p) :
    IsLocalRing.residue (pIntegers p) ⟨(n : ℚ)⁻¹,h⟩ ≠ 0 := by
  intro hz
  have hval := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
    ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz))
  have hu : Rat.padicValuation p (n : ℚ) = 1 := by
    exact (Int.padicValuation_eq_one_iff (p:=p) (x:=(n : ℤ))).mpr (by exact_mod_cast hn)
  change Rat.padicValuation p ((n : ℚ)⁻¹) < 1 at hval
  rw [map_inv₀,hu,inv_one] at hval
  exact (lt_irrefl 1) hval

end SquareFactorial


namespace SquareFactorial

def twoPart (i j a b k : ℕ) : ℕ := if k=i then a else if k=j then b else 0

lemma twoPart_prod {M : Type*} [CommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 1) :
    (∏ k ∈ u, f k (twoPart i j a b k)) = f i a * f j b := by
  classical
  calc
    (∏ k ∈ u, f k (twoPart i j a b k)) =
        ∏ k∈u, ((if k=i then f i a else 1) * (if k=j then f j b else 1)) := by
      apply Finset.prod_congr rfl
      intro k hk
      by_cases hki : k=i
      · subst k; simp [twoPart,hij]
      by_cases hkj : k=j
      · subst k; simp [twoPart,hij.symm]
      · simp [twoPart,hki,hkj,hf]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq']
      split_ifs with h₁ h₂ h₂ <;> simp_all

lemma twoPart_sum {M : Type*} [AddCommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    (∑ k ∈ u, f k (twoPart i j a b k)) = f i a + f j b :=
  twoPart_prod (M:=Multiplicative M) u i j a b hij hi hj f hf

lemma pure_replacement (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hsupport : ∀ j, j∉u → m j=0)
    (hpure : ∀ j∈u, j≠1 → j≠d → m j=0) :
    m = twoPart d 1 (∑ j∈u, (j/d)*m j) (∑ j∈u, (j%d)*m j) := by
  have hf : m = twoPart d 1 (m d) (m 1) := by
    funext j
    by_cases hjd : j=d
    · subst j; simp [twoPart]
    by_cases hj1 : j=1
    · subst j; simp [twoPart,show 1≠d by omega]
    · by_cases hj : j∈u
      · simp [twoPart,hjd,hj1,hpure j hj hj1 hjd]
      · simp [twoPart,hjd,hj1,hsupport j hj]
  have hdu : m d ≠ 0 → d∈u := fun h => not_not.mp (mt (hsupport d) h)
  have h1u : m 1 ≠ 0 → 1∈u := fun h => not_not.mp (mt (hsupport 1) h)
  have ha : (∑ j∈u, (j/d)*m j)=m d := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [twoPart_sum u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j/d*x) (by simp)]
    simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]
  have hb : (∑ j∈u, (j%d)*m j)=m 1 := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [twoPart_sum u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j%d*x) (by simp)]
    simp [Nat.mod_eq_of_lt (by omega : 1<d)]
  rwa [ha,hb]

lemma tight_twoPart_exists (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1) :
    ∃ s≤n/d, s + padicValNat p s.factorial + padicValNat p (n-d*s).factorial = poleBudget p d n := by
  refine ⟨n/d,le_rfl,?_⟩
  have he : n-d*(n/d) = n%d := by
    have hm := Nat.mod_add_div n d
    omega
  have hp : p.Prime := Fact.out
  have hunit : ¬p ∣ (n%d).factorial :=
    fun h => (not_le.mpr (by have := Nat.mod_lt n hd; omega)) (hp.dvd_factorial.mp h)
  rw [he, padicValNat.eq_zero_of_not_dvd hunit, add_zero, poleBudget]

lemma large_prime_degree_isolation (p d n : ℕ) [Fact p.Prime]
    (hd : 2≤d) (hdp : d≤p-1)
    (u : Finset ℕ) (m : ℕ → ℕ) (hsupport : ∀ j, j∉u → m j=0)
    (hpos : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j=n)
    (he : partitionPole p u (fun j=>j/d) m = poleBudget p d n) :
    let s := Nat.find (tight_twoPart_exists p d n (by omega) hdp)
    m = twoPart d 1 s (n-d*s) ∨
      (partitionWeight u m).natDegree < 2*n+s+(n-d*s) := by
  dsimp only
  let s := Nat.find (tight_twoPart_exists p d n (by omega) hdp)
  let a := ∑ j∈u, (j/d)*m j
  let b := ∑ j∈u, (j%d)*m j
  change m = twoPart d 1 s (n-d*s) ∨
    (partitionWeight u m).natDegree < 2*n+s+(n-d*s)
  have hwt : d*a+b=n := by simpa [a,b,hn] using replacement_weight u d m
  have hat : a≤n/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by rw [mul_comm,←hwt]; omega)
  have hb : b=n-d*a := by omega
  have hav := replacement_pole_tight p d n (by omega) hdp u m hpos hn he
  change a + padicValNat p a.factorial + padicValNat p b.factorial = _ at hav
  have hsa : s≤a := by
    apply Nat.find_min'
    exact ⟨hat,hb ▸ hav⟩
  have hsum : (partitionWeight u m).natDegree ≤ 2*n+(∑ j∈u,m j) := by
    simpa only [Finset.sum_add_distrib, ←Finset.mul_sum, hn] using partitionWeight_degree_bound u m
  have hcount : (∑ j∈u,m j) ≤ a+b := replacement_amount u d m hd hpos
  have hsd : d*s ≤ n := by
    have h := Nat.mul_le_mul_left d hsa
    omega
  by_cases hlt : s<a
  · have hdiff : a-s<d*(a-s) :=
      lt_mul_of_one_lt_left (by omega) (by omega)
    rw [Nat.mul_sub] at hdiff
    exact Or.inr (by omega)
  have hsa' : a=s := by omega
  have heqwt : d*a=d*s := congrArg (d*·) hsa'
  by_cases h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d
  · have hc : (∑ j∈u,m j) < a+b := replacement_amount_strict u d m hd hpos h
    exact Or.inr (by omega)
  · have hz : ∀ j∈u, j≠1 → j≠d → m j=0 := by
      intro j hj h1 h2
      by_contra! hn
      exact h ⟨j,hj,by omega,h1,h2⟩
    have heq := pure_replacement u d m hd hsupport hz
    change m=twoPart d 1 a b at heq
    rw [heq,hb,hsa']
    exact Or.inl rfl

end SquareFactorial


namespace SquareFactorial

lemma local_powerScalar_mul (p e : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    ((p : Polynomial ℚ)^e * P).natDegree ≤ P.natDegree := by
  rw [←Polynomial.C_eq_natCast,←map_pow]
  exact Polynomial.natDegree_C_mul_le _ _

lemma scaledBlock_top (p e j : ℕ) :
    (scaledBlock p e j).coeff (2*j+1) = (p : ℚ)^e * ((j : ℚ)*(2*j+1))⁻¹ := by
  rw [scaledBlock_eq,←Polynomial.C_eq_natCast,←map_pow, Polynomial.coeff_C_mul,block_top]

lemma scaledBlock_degree_bound (p e j : ℕ) [Fact p.Prime]
    (hb : scaledBlock p e j ∈ localPolys p) :
    (reducePoly p ⟨_,hb⟩).natDegree ≤ 2*j+1 := by
  refine (reducePoly_degree_bound p ⟨_,hb⟩).trans ?_
  change (scaledBlock p e j).natDegree ≤ _
  rw [scaledBlock_eq]
  exact (local_powerScalar_mul p e _).trans (block_degree_bound j)

lemma scaledBlock_degree_exact (p e j n : ℕ) [Fact p.Prime]
    (hb : scaledBlock p e j ∈ localPolys p)
    (hn : ¬p ∣ n) (ht : (p : ℚ)^e * ((j : ℚ)*(2*j+1))⁻¹ = (n : ℚ)⁻¹) :
    (reducePoly p ⟨_,hb⟩).natDegree = 2*j+1 := by
  refine le_antisymm (scaledBlock_degree_bound p e j hb) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [reducePoly_coeff]
  have h := scalar_inverse_residue_nonzero p n hn (inv_local p n hn)
  convert h using 2
  apply Subtype.ext
  exact (scaledBlock_top p e j).trans ht

lemma residue_normalizedFactorial (p m : ℕ) [Fact p.Prime] :
    ∃ a : residueK p, a≠0 ∧ reducePoly p (normalizedFactorial p m) = Polynomial.C a := by
  let n := Nat.divMaxPow m.factorial p
  have hn : ¬p ∣ n := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt (Nat.factorial_ne_zero _)
  let a : pIntegers p := ⟨_,inv_local p n hn⟩
  have he : (normalizedFactorial p m) = liftEquiv p (Polynomial.C a) := by
    apply Subtype.ext
    rw [normalizedFactorial_eq]
    change Polynomial.C ((n : ℚ)⁻¹) = (Polynomial.C a).map (pIntegers p).subtype
    simp [a]
  refine ⟨IsLocalRing.residue _ a,scalar_inverse_residue_nonzero p n hn _,?_⟩
  rw [he]
  simp [reducePoly]

lemma reduce_normalizedPartition (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j, scaledBlock p (k j) j ∈ localPolys p) :
    reducePoly p (normalizedPartition p u k m (fun j _ => hb j)) =
      ∏ j ∈ u, (reducePoly p ⟨_,hb j⟩)^(m j) * reducePoly p (normalizedFactorial p (m j)) := by
  unfold normalizedPartition
  rw [map_prod,← Finset.prod_attach u (fun j : ℕ =>
    (reducePoly p ⟨_,hb j⟩)^(m j) * reducePoly p (normalizedFactorial p (m j)))]
  simp only [map_mul,map_pow]

lemma scaledBlock_zero_index (p e : ℕ) [Fact p.Prime] :
    scaledBlock p e 0 ∈ localPolys p := by
  simp [scaledBlock]

lemma twoPart_residue_degree (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k : ℕ → ℕ)
    (hb : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (i j a b : ℕ) (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (hni : reducePoly p ⟨_,hb i⟩≠0) (hnj : reducePoly p ⟨_,hb j⟩≠0) :
    let R := reducePoly p (normalizedPartition p u k (twoPart i j a b) (fun l _ => hb l))
    R ≠ 0 ∧ R.natDegree =
      a*(reducePoly p ⟨_,hb i⟩).natDegree + b*(reducePoly p ⟨_,hb j⟩).natDegree := by
  dsimp only
  rw [reduce_normalizedPartition, twoPart_prod u i j a b hij hi hj
    (fun l c => (reducePoly p ⟨_,hb l⟩)^c * reducePoly p (normalizedFactorial p c))]
  · obtain ⟨c,hc,hC⟩ := residue_normalizedFactorial p a
    obtain ⟨d,hd,hD⟩ := residue_normalizedFactorial p b
    rw [hC,hD]
    constructor
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))
    · rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))]
      rw [Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hc),
        Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hd)]
      simp only [Polynomial.natDegree_pow]
  · intro l
    have h : normalizedFactorial p 0 = 1 := by
      apply Subtype.ext
      simp [normalizedFactorial]
    simp only [pow_zero, h, map_one, mul_one]

end SquareFactorial

open Finset PowerSeries
open scoped PowerSeries

namespace SquareFactorial

lemma large_prime_block_degrees (p d : ℕ) [Fact p.Prime] (hp : 5≤p) (hd : 2*d+1=p) :
    (reducePoly p ⟨_,odd_square_block p d 1 (by omega) hd (by decide)⟩).natDegree = 3 ∧
    (reducePoly p ⟨_,odd_square_block p d d (by omega) hd (by omega)⟩).natDegree = 2*d+1 := by
  have hd0 : 0<d := by omega
  constructor
  · have hdiv : 1/d=0 := Nat.div_eq_of_lt (by omega)
    simp only [hdiv]
    exact scaledBlock_degree_exact p 0 1 3 _
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (by norm_num)
  · simp only [Nat.div_self hd0]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply scaledBlock_degree_exact p 1 d d _ (Nat.not_dvd_of_pos_of_lt hd0 (by omega))
    rw [show 2*(d:ℚ)+1 = p by exact_mod_cast hd,pow_one]
    field_simp

end SquareFactorial


namespace SquareFactorial

noncomputable def squarePartition (n : ℕ) (l : ℕ →₀ ℕ) : Polynomial ℚ :=
  ∏ j ∈ Icc 1 n, if j ∣ l j then blockWeight j^(l j/j) *
    algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0

lemma squarePartition_eq (n : ℕ) (l : ℕ →₀ ℕ) (h : ∀ j∈Icc 1 n, j∣l j) :
    squarePartition n l = partitionWeight (Icc 1 n) (fun j => l j/j) := by
  unfold squarePartition partitionWeight
  apply Finset.prod_congr rfl
  intro j hj
  simp [h j hj, Polynomial.algebraMap_eq, one_div]

lemma squarePartition_zero (n : ℕ) (l : ℕ →₀ ℕ) (h : ¬∀ j∈Icc 1 n, j∣l j) :
    squarePartition n l = 0 := by
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact Finset.prod_eq_zero hj (if_neg h)

lemma squarePartition_multiplicities (n : ℕ) (l : ℕ →₀ ℕ)
    (hl : l ∈ (Icc 1 n).finsuppAntidiag n) (h : ∀ j∈Icc 1 n, j∣l j) :
    (∑ j∈Icc 1 n, j*(l j/j)) = n ∧ ∀ j, j∉Icc 1 n → l j/j=0 := by
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  refine ⟨?_,?_⟩
  · convert hsum using 1
    exact Finset.sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
  · intro j hj
    have hz : l j=0 := Finsupp.notMem_support_iff.mp fun hmem =>
      hj ((Finset.mem_finsuppAntidiag.mp hl).2 hmem)
    simp [hz]

lemma squarePartition_inj (n : ℕ) (a b : ℕ →₀ ℕ)
    (ha : a ∈ (Icc 1 n).finsuppAntidiag n) (hb : b ∈ (Icc 1 n).finsuppAntidiag n)
    (had : ∀ j∈Icc 1 n, j∣a j) (hbd : ∀ j∈Icc 1 n, j∣b j)
    (he : (fun j => a j/j) = fun j => b j/j) : a=b := by
  ext j
  by_cases hj : j∈Icc 1 n
  · calc
      a j = j*(a j/j) := (Nat.mul_div_cancel' (had j hj)).symm
      _ = j*(b j/j) := congrArg (j*·) (congrFun he j)
      _ = b j := Nat.mul_div_cancel' (hbd j hj)
  · have hz (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) : l j=0 :=
      Finsupp.notMem_support_iff.mp fun hm => hj ((Finset.mem_finsuppAntidiag.mp hl).2 hm)
    rw [hz a ha,hz b hb]

lemma twoPart_mem (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    (a≠0 → d ∈ Icc 1 n) ∧ (b≠0 → 1 ∈ Icc 1 n) := by
  constructor
  · intro ha
    have hl := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hb
    exact mem_Icc.mpr ⟨le_rfl,by omega⟩

lemma realize_twoPart (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    ∃ l ∈ (Icc 1 n).finsuppAntidiag n,
      (∀ j∈Icc 1 n, j∣l j) ∧ (fun j => l j/j) = twoPart d 1 a b := by
  classical
  obtain ⟨ha,hb⟩ := twoPart_mem d n a b hd hw
  let m := twoPart d 1 a b
  have hs : ∀ j, j*m j≠0 → j∈Icc 1 n := by
    intro j hj
    by_cases h : j=d
    · subst j; apply ha; intro h; simp [m,twoPart,h] at hj
    by_cases h1 : j=1
    · subst j; apply hb; intro hh; simp [m,twoPart,h,hh] at hj
    · simp [m,twoPart,h,h1] at hj
  refine ⟨Finsupp.onFinset (Icc 1 n) (fun j => j*m j) hs, ?_, ?_, ?_⟩
  · apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_,Finsupp.support_onFinset_subset⟩
    change (∑ j∈Icc 1 n, j*(twoPart d 1 a b j)) = n
    rw [twoPart_sum (Icc 1 n) d 1 a b (by omega) ha hb (fun j c => j*c) (by simp),one_mul,hw]
  · intro j hj
    exact dvd_mul_right j (m j)
  · funext j
    change (j*m j)/j = m j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [m,twoPart,show 0≠d by omega]
    · rw [Nat.mul_div_cancel_left _ h]

lemma twoPart_pole (p d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    partitionPole p (Icc 1 n) (fun j => j/d) (twoPart d 1 a b) =
      a + padicValNat p a.factorial + padicValNat p b.factorial := by
  obtain ⟨ha,hb⟩ := twoPart_mem d n a b hd hw
  unfold partitionPole
  rw [twoPart_sum _ d 1 a b (by omega) ha hb
    (fun j c => (j/d)*c + padicValNat p c.factorial) (by simp)]
  simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]

lemma normalized_upper_sum (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) :
    ∃ h : (p : Polynomial ℚ)^(poleBudget p d n)*Q n ∈ localPolys p,
      reducePoly p ⟨_,h⟩ = ∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
        reducePoly p ⟨_,partition_local p d n hd hdp hb l l.property⟩ := by
  let A := ((Icc 1 n).finsuppAntidiag n).attach.sum fun l =>
      (⟨_,partition_local p d n hd hdp hb l l.property⟩ : localPolys p)
  have hA : (A : Polynomial ℚ) = (p : Polynomial ℚ)^(poleBudget p d n)*Q n := by
    change (localPolys p).subtype A = _
    unfold A
    rw [map_sum,squareExpansion Q h0 hQ n,Finset.mul_sum]
    change (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
      (p : Polynomial ℚ)^(poleBudget p d n)*squarePartition n l.val) =
      ∑ l ∈ (Icc 1 n).finsuppAntidiag n,
      (p : Polynomial ℚ)^(poleBudget p d n)*squarePartition n l
    exact Finset.sum_attach _ (fun l => (p : Polynomial ℚ)^(poleBudget p d n)*squarePartition n l)
  refine ⟨hA ▸ A.property,?_⟩
  have he : (⟨_,hA ▸ A.property⟩ : localPolys p) = A := Subtype.ext hA.symm
  rw [he]
  exact map_sum _ _ _

end SquareFactorial

namespace SquareFactorial

lemma squarePartition_scaled_residue (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (k : ℕ → ℕ) (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n)
    (hgood : ∀ j∈Icc 1 n, j∣l j)
    (hle : partitionPole p (Icc 1 n) k (fun j => l j/j) ≤ poleBudget p d n) :
    reducePoly p ⟨_,partition_local p d n hd hdp hb l hl⟩ =
      if poleBudget p d n = partitionPole p (Icc 1 n) k (fun j => l j/j)
      then reducePoly p (normalizedPartition p (Icc 1 n) k (fun j => l j/j) (fun j _ => hk j))
      else 0 := by
  obtain ⟨h,he⟩ := residue_from_pole p (Icc 1 n) k (fun j => l j/j)
    (fun j _ => hk j) (poleBudget p d n) hle
  have hc : (⟨_,partition_local p d n hd hdp hb l hl⟩ : localPolys p) =
      ⟨_,h⟩ := Subtype.ext (congrArg ((p : Polynomial ℚ)^(poleBudget p d n) * ·)
        (squarePartition_eq n l hgood))
  exact hc.symm ▸ he

theorem large_prime_denom_exact (p d : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 2*d+1=p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p d n := by
  classical
  have hd2 : 2≤d := by omega
  have hd0 : 0<d := by omega
  have hdp : d≤p-1 := by omega
  have hb (j : ℕ) (hj : 0<j) := odd_square_block p d j (by omega) hd hj
  let k := fun j => j/d
  have hk (j : ℕ) : scaledBlock p (k j) j ∈ localPolys p := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact scaledBlock_zero_index _ _
    · exact hb j hj
  obtain ⟨hQloc,hQsum⟩ := normalized_upper_sum p d n hd0 hdp hb Q h0 hQ
  apply exact_denom_of_nonzero_reduction p _ (Q n) hQloc
  rw [hQsum]
  let s := Nat.find (tight_twoPart_exists p d n hd0 hdp)
  let t := n-d*s
  let D := 2*n+s+t
  have hspec : s≤n/d ∧ s + padicValNat p s.factorial + padicValNat p t.factorial =
      poleBudget p d n := Nat.find_spec (tight_twoPart_exists p d n hd0 hdp)
  have hwt : d*s+t=n := Nat.add_sub_of_le (by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd0).mp hspec.1)
  obtain ⟨v,hv,hvdiv,hvm⟩ := realize_twoPart d n s t hd2 hwt
  let V : {l // l ∈ (Icc 1 n).finsuppAntidiag n} := ⟨v,hv⟩
  let R (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n}) :=
    reducePoly p ⟨_,partition_local p d n hd0 hdp hb l l.property⟩
  have hR (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n})
      (hgood : ∀ j∈Icc 1 n, j∣l.val j) :
      R l = if poleBudget p d n = partitionPole p (Icc 1 n) k (fun j => l.val j/j)
        then reducePoly p (normalizedPartition p (Icc 1 n) k (fun j => l.val j/j) (fun j _ => hk j))
        else 0 := by
    have hwt := (squarePartition_multiplicities n l l.property hgood).1
    apply squarePartition_scaled_residue p d n hd0 hdp hb k hk l l.property hgood
    simpa only [partitionPole,k,id_eq,hwt] using
      partition_budget p d hd0 hdp (Icc 1 n) id (fun j => l.val j/j) (fun j hj => (mem_Icc.mp hj).1)
  have htop : (R V).coeff D ≠ 0 := by
    have hspec' := (twoPart_pole p d n s t hd2 hwt).trans hspec.2
    have hRV := hR V hvdiv
    change R V = _ at hRV
    dsimp only [V] at hRV
    rw [hvm] at hRV
    change partitionPole p (Icc 1 n) k (twoPart d 1 s t) = poleBudget p d n at hspec'
    rw [if_pos hspec'.symm] at hRV
    obtain ⟨hs,ht⟩ := twoPart_mem d n s t hd2 hwt
    obtain ⟨h1,hdg⟩ := large_prime_block_degrees p d hp hd
    change (reducePoly p ⟨_,hk 1⟩).natDegree = 3 at h1
    change (reducePoly p ⟨_,hk d⟩).natDegree = 2*d+1 at hdg
    have hn1 : reducePoly p ⟨_,hk 1⟩ ≠ 0 := by intro hz; simp [hz] at h1
    have hnd : reducePoly p ⟨_,hk d⟩ ≠ 0 := by intro hz; simp [hz] at hdg
    obtain ⟨hne,hdeg⟩ := twoPart_residue_degree p (Icc 1 n) k hk d 1 s t (by omega) hs ht hnd hn1
    rw [hdg,h1] at hdeg
    have hD : s*(2*d+1)+t*3 = D := by
      dsimp [D]
      rw [←hwt]
      ring
    rw [hD] at hdeg
    rw [hRV,←hdeg,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (residueK p) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  change (∑ l∈((Icc 1 n).finsuppAntidiag n).attach, (R l).coeff D) ≠ 0
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact htop
  intro l hl hne
  by_cases hgood : ∀ j∈Icc 1 n, j∣l.val j
  · rw [hR l hgood]
    split_ifs with he
    · have ⟨hn,hsupp⟩ := squarePartition_multiplicities n l l.property hgood
      rcases large_prime_degree_isolation p d n hd2 hdp (Icc 1 n) (fun j => l.val j/j)
          hsupp (fun j hj => (mem_Icc.mp hj).1) hn he.symm with hcanon | hlt
      · exact False.elim (hne (Subtype.ext (squarePartition_inj n l v l.property hv hgood hvdiv (hcanon.trans hvm.symm))))
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt ((reducePoly_degree_bound p _).trans ?_) hlt
        rw [normalizedPartition_eq]
        exact local_powerScalar_mul _ _ _
    · simp
  · have hr : (⟨_,partition_local p d n hd0 hdp hb l l.property⟩ : localPolys p)=0 := by
      apply Subtype.ext
      change (p : Polynomial ℚ)^(poleBudget p d n)*squarePartition n l=0
      rw [squarePartition_zero n l hgood,mul_zero]
    change (reducePoly p ⟨_,partition_local p d n hd0 hdp hb l l.property⟩).coeff D = 0
    rw [hr,map_zero,Polynomial.coeff_zero]

end SquareFactorial

open Finset PowerSeries
open scoped PowerSeries

namespace SquareFactorial
private lemma factorialVal_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (w : ι → ℕ) :
    (∑ i∈s, padicValNat p (w i).factorial) ≤ padicValNat p (∑ i∈s,w i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (factorialVal_add_le p _ _)

/-- For any partition containing a part of size at least two, its multiplicity factorials
have strictly smaller total binary valuation than the factorial of its weight. -/
theorem dyadic_nontrivial_partition (s : Finset ℕ) (m : ℕ → ℕ)
    (hs : ∀ j∈s, 0<j) (ht : ∃ j : ℕ, j∈s ∧ 2≤j ∧ 0 < m j) :
    (∑ j∈s, padicValNat 2 (m j).factorial) <
      padicValNat 2 (∑ j∈s, j*m j).factorial := by
  obtain ⟨j,hj,hj2,hm⟩ := ht
  refine lt_of_lt_of_le ?_ (factorialVal_sum 2 s (fun j => j*m j))
  apply Finset.sum_lt_sum
  · intro i hi
    exact factorial_valuation_mono 2 (Nat.le_mul_of_pos_left _ (hs i hi))
  · refine ⟨j,hj,?_⟩
    have hval := factorial_valuation_mono 2 (Nat.mul_le_mul_right (m j) hj2)
    rw [padicValNat_factorial_mul] at hval
    omega


end SquareFactorial


namespace SquareFactorial

local instance threePrimeWork : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma square_denom_at_one_exact (p : ℕ) [Fact p.Prime] (k : ℕ → ℕ)
    (hk1 : k 1=1) (hb : ∀ j, 0<j → scaledBlock p j j ∈ localPolys p)
    (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (hunit : reducePoly p ⟨_,hk 1⟩ ≠ 0)
    (hbudget : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      partitionPole p u k m ≤ poleBudget p 1 (∑ j∈u,j*m j))
    (hstrict : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      (∃ j : ℕ, j∈u ∧ 2≤j ∧ 0 < m j) →
      partitionPole p u k m < poleBudget p 1 (∑ j∈u,j*m j))
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p 1 n := by
  classical
  by_cases hn : n=0
  · subst n; simp [h0,coeffDen,poleBudget]
  have hs (j : ℕ) (hj : 0<j) : scaledBlock p (j/1) j ∈ localPolys p := by simpa using hb j hj
  have hd : 1≤p-1 := by have := (Fact.out : p.Prime).two_le; omega
  let u := Icc 1 n
  have h1 : 1∈u := mem_Icc.mpr ⟨le_rfl,by omega⟩
  let v : ℕ →₀ ℕ := Finsupp.single 1 n
  have hv : v ∈ u.finsuppAntidiag n := by
    apply Finset.mem_finsuppAntidiag.mpr
    constructor
    · change (∑ j ∈ u, v j) = _
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp [v]
      · intro j hj hjn
        simp [v,Finsupp.single_eq_of_ne hjn]
    · intro j hj
      have hj1 : j=1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      simpa [hj1] using h1
  have hvdiv : ∀ j∈u, j∣v j := by
    intro j hj
    by_cases h : j=1
    · subst j; simp
    · simp [v,Finsupp.single_eq_of_ne h]
  let V : {l // l ∈ u.finsuppAntidiag n} := ⟨v,hv⟩
  obtain ⟨hlocal,hsum⟩ := normalized_upper_sum p 1 n (by decide) hd hs Q h0 hQ
  apply exact_denom_of_nonzero_reduction p _ (Q n) hlocal
  rw [hsum]
  let R (l : {l // l ∈ u.finsuppAntidiag n}) :=
    reducePoly p ⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩
  change (∑ l ∈ (u.finsuppAntidiag n).attach, R l) ≠ 0
  have hu (j : ℕ) (hj : j ∈ u) : 0<j := (mem_Icc.mp hj).1
  have hR (l : {l // l ∈ u.finsuppAntidiag n})
      (hgood : ∀ j ∈ u, j∣l.val j) :
      R l = if poleBudget p 1 n = partitionPole p u k (fun j => l.val j/j) then
        reducePoly p (normalizedPartition p u k (fun j => l.val j/j) (fun j _ => hk j)) else 0 := by
    have hwt := (squarePartition_multiplicities n l l.property hgood).1
    apply squarePartition_scaled_residue p 1 n (by decide) hd hs k hk l l.property hgood
    simpa only [u,hwt] using hbudget u (fun j => l.val j/j) hu
  have hpole : partitionPole p u k (fun j => v j/j) = poleBudget p 1 n := by
    unfold partitionPole
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [v,hk1,poleBudget]
    · intro j hj hj1
      simp [v,Finsupp.single_eq_of_ne hj1]
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]
  · have he := hR V hvdiv
    dsimp only [V] at he
    rw [if_pos hpole.symm] at he
    rw [he,reduce_normalizedPartition,Finset.prod_eq_single_of_mem 1 h1]
    · obtain ⟨z,hz,hC⟩ := residue_normalizedFactorial p n
      simpa [v,hC] using mul_ne_zero (pow_ne_zero n hunit) (Polynomial.C_ne_zero.mpr hz)
    · intro j hj hj1
      have hone : normalizedFactorial p 0=1 := by
        apply Subtype.ext
        simp [normalizedFactorial]
      simp [v,Finsupp.single_eq_of_ne hj1,hone]
  · intro l hl hne
    by_cases hgood : ∀ j∈u, j∣l.val j
    · rw [hR l hgood]
      have ⟨hwt,hsupp⟩ := squarePartition_multiplicities n l l.property hgood
      have hbigger : ∃ j : ℕ, j∈u ∧ 2≤j ∧ 0 < l.val j/j := by
        by_contra! h
        have hz (j : ℕ) (hj : j∈u) (hj1 : j≠1) : l.val j/j=0 :=
          Nat.eq_zero_of_le_zero (h j hj (by have := hu j hj; omega))
        have hsingle : l.val 1/1=n := by
          change (∑ j ∈ u, j*(l.val j/j)) = n at hwt
          rw [Finset.sum_eq_single_of_mem 1 h1] at hwt
          · simpa using hwt
          · intro j hj hj1
            simp [hz j hj hj1]
        apply hne
        apply Subtype.ext
        apply squarePartition_inj n l v l.property hv hgood hvdiv
        funext j
        by_cases hj1 : j=1
        · subst j; simpa [v] using hsingle
        · rw [show v j/j=0 by simp [v,Finsupp.single_eq_of_ne hj1]]
          by_cases hj : j∈u
          · exact hz j hj hj1
          · exact hsupp j hj
      have hlt := hstrict u (fun j => l.val j/j) hu hbigger
      change (∑ j ∈ u, j*(l.val j/j)) = n at hwt
      rw [hwt] at hlt
      rw [if_neg hlt.ne']
    · have hz : (⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩ : localPolys p)=0 := by
        apply Subtype.ext
        change (p : Polynomial ℚ)^(poleBudget p 1 n)*squarePartition n l=0
        rw [squarePartition_zero n l hgood,mul_zero]
      change reducePoly p ⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩ = 0
      rw [hz,map_zero]

end SquareFactorial

namespace SquareFactorial

lemma small_pole_bound (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hu : ∀ j∈u,0<j) (hk : ∀ j∈u,k j≤j) :
    partitionPole p u k m ≤ poleBudget p 1 (∑ j∈u,j*m j) := by
  have hp : p.Prime := Fact.out
  have htwo := hp.two_le
  have hle := partition_budget p 1 (by decide) (by omega) u id m hu
  simp only [id_eq,Nat.div_one] at hle
  apply le_trans _ hle
  exact Finset.sum_le_sum fun j hj =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk j hj)) _

lemma dyadic_square_nonzero :
    reducePoly 2 ⟨_,dyadic_square_local 1 (by decide)⟩ ≠ 0 := by
  let P : localPolys 2 := ⟨_,dyadic_square_local 1 (by decide)⟩
  have hc : (scaledBlock 2 1 1).coeff 2=1 := by
    norm_num [scaledBlock,powerSum,Finset.mul_sum,Finset.sum_range_succ,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ←mul_assoc,bernoulli'_zero,bernoulli'_one,bernoulli'_two,Nat.choose]
  intro hz
  have he := congrArg (fun A : Polynomial (residueK 2) => A.coeff 2) hz
  change (reducePoly 2 P).coeff 2 = _ at he
  rw [reducePoly_coeff,Polynomial.coeff_zero] at he
  have hunit := scalar_inverse_residue_nonzero 2 1 (by decide) (inv_local 2 1 (by decide))
  apply hunit
  convert he using 2
  apply Subtype.ext
  simpa [P] using hc.symm

lemma dyadic_square_denom (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization 2 = poleBudget 2 1 n := by
  have hb (j : ℕ) : scaledBlock 2 j j ∈ localPolys 2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact scaledBlock_zero_index _ _
    · exact dyadic_square_local j hj
  apply square_denom_at_one_exact 2 id rfl dyadic_square_local hb dyadic_square_nonzero
    (fun u m hu => small_pole_bound 2 u id m hu (by simp)) _ Q h0 hQ n
  intro u m hu hj
  simp only [partitionPole, id_eq, sum_add_distrib, poleBudget, Nat.div_one]
  exact Nat.add_lt_add_left (dyadic_nontrivial_partition u m hu hj) _

def ternarySquareExponent (j : ℕ) : ℕ := if 2≤j then j-1 else j

lemma ternarySquare_local (j : ℕ) : scaledBlock 3 (ternarySquareExponent j) j ∈ localPolys 3 := by
  unfold ternarySquareExponent
  split_ifs with h
  · exact ternary_square_strict j h
  · interval_cases j
    · exact scaledBlock_zero_index _ _
    · exact square_first_block 3 1 (by decide) (by decide)

lemma ternary_square_nonzero : reducePoly 3 ⟨_,ternarySquare_local 1⟩ ≠ 0 := by
  have h := scaledBlock_degree_exact 3 1 1 1 (square_first_block 3 1 (by decide) (by decide))
    (by decide) (by norm_num)
  change (reducePoly 3 ⟨_,ternarySquare_local 1⟩).natDegree = 3 at h
  intro hz
  simp [hz] at h

lemma ternary_square_denom (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization 3 = poleBudget 3 1 n := by
  have hb (j : ℕ) (hj : 0<j) : scaledBlock 3 j j ∈ localPolys 3 := by
    simpa only [Nat.div_one] using odd_square_block 3 1 j (by decide) (by decide) hj
  have hk (j : ℕ) : ternarySquareExponent j ≤ j := by
    unfold ternarySquareExponent
    split_ifs <;> omega
  apply square_denom_at_one_exact 3 ternarySquareExponent (by decide) hb ternarySquare_local
    ternary_square_nonzero (fun u m hu => small_pole_bound 3 u _ m hu (fun j _ => hk j)) _ Q h0 hQ n
  intro u m hu hj
  simp only [partitionPole,sum_add_distrib,poleBudget,Nat.div_one]
  have hs : (∑ j∈u, ternarySquareExponent j*m j) < ∑ j∈u,j*m j := by
    obtain ⟨a,ha,ha2,hma⟩ := hj
    apply Finset.sum_lt_sum
    · intro j hj
      exact Nat.mul_le_mul_right _ (hk j)
    · refine ⟨a,ha,?_⟩
      rw [ternarySquareExponent,if_pos ha2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hma
  have hv : (∑ j∈u, padicValNat 3 (m j).factorial) ≤
      padicValNat 3 (∑ j∈u,j*m j).factorial := by
    apply le_trans _ (factorialVal_sum 3 u (fun j => j*m j))
    exact Finset.sum_le_sum fun j hj => factorial_valuation_mono 3 (Nat.le_mul_of_pos_left _ (hu j hj))
  exact Nat.add_lt_add_of_lt_of_le hs hv

theorem square_denom_at_prime (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n p : ℕ) (hp : p.Prime) :
    (coeffDen (Q n)).factorization p = poleBudget p (p/2) n := by
  by_cases h2 : p=2
  · subst p; exact dyadic_square_denom Q h0 hQ n
  by_cases h3 : p=3
  · subst p; exact ternary_square_denom Q h0 hQ n
  have hp5 : 5≤p := by
    have := hp.two_le
    by_contra! hp'
    interval_cases p <;> simp_all
    exact (by decide : ¬Nat.Prime 4) hp
  have hodd : 2*(p/2)+1=p := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
    omega
  let : Fact p.Prime := ⟨hp⟩
  exact large_prime_denom_exact p (p/2) hp5 hodd Q h0 hQ n

end SquareFactorial

/-! The power-sum model follows the formalization of A202367 by @max-otc, revision fc87227f81e05518c0cd94210471a53c7780adc5. -/

namespace Conjectures.SquareFactorialModel

/-- Polynomial with value sum_{i=0}^{n-1} i^k at n (valid for k ≥ 1), from Bernoulli numbers. -/
noncomputable def powSumPoly (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (bernoulli i * ((k + 1).choose i : ℚ) / ((k : ℚ) + 1)) * Polynomial.X ^ (k + 1 - i)

/-- Polynomial with value sum_{i=1}^{n} i^k at n (valid for k ≥ 1). -/
noncomputable def powSumPoly1 (k : ℕ) : Polynomial ℚ := (powSumPoly k).comp (Polynomial.X + 1)

/-- The operator P ↦ (n ↦ sum_{i=1}^n i^2 P(i)) on polynomials; exponents k+2 are at least 2. -/
noncomputable def sumOp (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k) * powSumPoly1 (k + 2)

/-- qpoly m is Q^(2)_m. -/
noncomputable def qpoly : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => sumOp (qpoly m)

open Finset

private lemma eval_powSumPoly1 (k n : ℕ) (hk : 0 < k) :
    (powSumPoly1 k).eval (n : ℚ) = ∑ i ∈ Icc 1 n, (i : ℚ)^k := by
  rw [powSumPoly1, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hset : Icc 1 n = (range (n+1)).erase 0 := by
    ext i
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  have hs := Finset.sum_erase_add (range (n+1)) (fun i : ℕ => (i : ℚ)^k)
    (mem_range.mpr (by omega : 0<n+1))
  simp only [Nat.cast_zero,zero_pow hk.ne',add_zero] at hs
  rw [hset,hs]
  rw [sum_range_pow]
  simp only [powSumPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.cast_add,Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma qpoly_eval (m n : ℕ) :
    (qpoly (m+1)).eval (n : ℚ) = ∑ i ∈ Icc 1 n, (i : ℚ)^2 * (qpoly m).eval (i : ℚ) := by
  rw [qpoly,sumOp]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have he : (∑ k ∈ (qpoly m).support, (qpoly m).coeff k * (powSumPoly1 (k+2)).eval (n : ℚ)) =
      ∑ k ∈ (qpoly m).support, (qpoly m).coeff k * ∑ i ∈ Icc 1 n, (i : ℚ)^(k+2) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [eval_powSumPoly1 (k+2) n (by omega)]
  rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rw [←(qpoly m).sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_add]
  ring


end Conjectures.SquareFactorialModel

/-!
# Prime rows of generalized binomial triangles

A factorial with superadditive prime valuations gives integral binomial
quotients. If a prime first divides the factorial at index d, every interior
entry in row d is a multiple of this prime. The endpoints contribute 2 to
the row sum. For the square-power factorial the first occurrence is at index (p−1)/2.
-/

namespace Conjectures.PrimeRow
open Finset

def quotient (D : ℕ → ℕ) (n k : ℕ) : ℚ :=
  (D n : ℚ) / ((D k : ℚ) * (D (n-k) : ℚ))

theorem interior_multiple (D : ℕ → ℕ) (hnz : ∀ n, D n ≠ 0)
    (hadd : ∀ q : ℕ, q.Prime → ∀ a b,
      (D a).factorization q + (D b).factorization q ≤ (D (a+b)).factorization q)
    {p d : ℕ} (hp : p.Prime) (hd : 0 < (D d).factorization p)
    (hsmall : ∀ k < d, (D k).factorization p = 0)
    {k : ℕ} (hk : 0 < k) (hkd : k < d) :
    ∃ t : ℤ, quotient D d k = (p : ℚ) * t := by
  let b := d-k
  have hb : b < d := by dsimp [b]; omega
  have htotal : k+b = d := by dsimp [b]; omega
  have hden : D k * D b ≠ 0 := mul_ne_zero (hnz _) (hnz _)
  have hdiv : p*(D k * D b) ∣ D d := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hden) (hnz _)).mp
    intro q
    rw [Nat.factorization_mul hp.ne_zero hden, Nat.factorization_mul (hnz _) (hnz _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases heq : q = p
    · subst q
      simpa [hsmall k hkd, hsmall b hb, hp.factorization_self] using (show 1 ≤ (D d).factorization p from hd)
    · by_cases hq : q.Prime
      · simpa [hp.factorization, Finsupp.single_eq_of_ne heq, htotal] using hadd q hq k b
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨(t : ℤ), ?_⟩
  unfold quotient
  change (D d : ℚ) / ((D k : ℚ) * (D b : ℚ)) = _
  apply (div_eq_iff (by exact_mod_cast hden)).mpr
  simpa only [Nat.cast_mul, Int.cast_natCast] using
    (show (D d : ℚ) = (p:ℚ) * (t : ℚ) * ((D k : ℚ) * (D b : ℚ)) by
      have e : D d = p*t*(D k * D b) := by rw [ht]; ring
      exact_mod_cast e)

theorem endpoints (D : ℕ → ℕ) (hz : D 0 = 1) (hnz : ∀ n, D n ≠ 0) (d : ℕ) :
    quotient D d 0 = 1 ∧ quotient D d d = 1 := by
  simp [quotient, hz, hnz]

theorem sum_congruent {E : ℕ → ℚ} {d p : ℕ} (hd : 0 < d)
    (h0 : E 0 = 1) (he : E d = 1)
    (hm : ∀ k, 0 < k → k < d → ∃ t : ℤ, E k = (p : ℚ) * t) :
    ∃ t : ℤ, (∑ j ∈ range (d+1), E j) = 2 + (p : ℚ)*t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hterm (k : ℕ) : ∃ t : ℤ, k < r → E (k+1) = (p : ℚ)*t := by
    by_cases h : k < r
    · obtain ⟨t,ht⟩ := hm (k+1) (by omega) (by omega)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hk => False.elim (h hk)⟩
  choose t ht using hterm
  refine ⟨∑ k ∈ range r, t k, ?_⟩
  rw [sum_range_succ, he, sum_range_succ', h0]
  push_cast
  rw [mul_sum]
  have hs : (∑ k ∈ range r, E (k+1)) = ∑ k ∈ range r, (p : ℚ)*(t k : ℚ) :=
    sum_congr rfl fun k hk => ht k (mem_range.mp hk)
  linarith

end Conjectures.PrimeRow

/-!
# The prime rows of the square-power generalized binomial triangle

For each odd prime p the first factor p enters the generalized factorial at
row d = (p-1)/2. The exponents in the factorial denominator formula are
superadditive, so all generalized binomial quotients are ordinary integers.
At d each interior quotient retains the factor p. Both endpoints equal one.

The denominator theorem is due to RoaringRagnar (LeftToSolve #91381).
-/

namespace Conjectures.SquarePrimeRows
open Finset
open SquareFactorial
open Conjectures.SquareFactorialModel
open Conjectures.PrimeRow

noncomputable def factorial (n : ℕ) : ℕ := coeffDen (qpoly n)

lemma factorial_ne_zero (n : ℕ) : factorial n ≠ 0 := coeffDen_ne_zero _

lemma factorial_zero : factorial 0 = 1 := by
  simp [factorial, qpoly, coeffDen]

lemma exponent (q : ℕ) (hq : q.Prime) (n : ℕ) :
    (factorial n).factorization q = poleBudget q (q/2) n :=
  square_denom_at_prime qpoly rfl qpoly_eval n q hq

lemma superadditive (q : ℕ) (hq : q.Prime) (a b : ℕ) :
    (factorial a).factorization q + (factorial b).factorization q ≤
    (factorial (a+b)).factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  simpa only [exponent q hq] using poleBudget_add q (q/2) a b

theorem prime_row (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    let d := (p-1)/2
    quotient factorial d 0 = 1 ∧ quotient factorial d d = 1 ∧
      ∀ k : ℕ, 0 < k → k < d → ∃ t : ℤ, quotient factorial d k = (p : ℚ) * t := by
  dsimp only
  obtain ⟨u,hu⟩ := ho
  have hp2 := hp.two_le
  have heq : (p-1)/2 = p/2 := by omega
  have hpos : 0 < p/2 := by omega
  rw [heq]
  obtain ⟨hfirst,hlast⟩ := endpoints factorial factorial_zero factorial_ne_zero (p/2)
  refine ⟨hfirst, hlast, fun k hk hkd => ?_⟩
  apply interior_multiple factorial factorial_ne_zero superadditive hp _ _ hk hkd
  · rw [exponent p hp]
    simp [poleBudget, Nat.div_self hpos]
  · intro l hl
    rw [exponent p hp]
    simp [poleBudget, Nat.div_eq_of_lt hl]

/-- Full conjecture in the original iterated-polynomial formulation. -/
theorem prime_row_from_polynomials :
    ∃ q : ℕ → Polynomial ℚ,
      (q 0 = 1 ∧ ∀ m n : ℕ, (q (m+1)).eval (n : ℚ) =
        ∑ i ∈ Icc 1 n, (i : ℚ)^2 * (q m).eval (i : ℚ)) ∧
      ∀ p : ℕ, p.Prime → Odd p →
        let n := (p-1)/2
        quotient (fun j => coeffDen (q j)) n 0 = 1 ∧
        quotient (fun j => coeffDen (q j)) n n = 1 ∧
        ∀ k : ℕ, 0 < k → k < n → ∃ t : ℤ,
          quotient (fun j => coeffDen (q j)) n k = (p : ℚ)*t :=
  ⟨qpoly, ⟨rfl, qpoly_eval⟩, prime_row⟩

end Conjectures.SquarePrimeRows

/-!
# Row sums modulo an odd prime

At index (p-1)/2 the two endpoints of the generalized binomial row equal
one. All other terms are integral multiples of p by the prime-row theorem.
Their sum is therefore an ordinary integer congruent to two modulo p.
-/

namespace Conjectures.SquarePrimeRows
open Finset SquareFactorial Conjectures.SquareFactorialModel Conjectures.PrimeRow

theorem prime_row_sum :
    ∃ q : ℕ → Polynomial ℚ,
      (q 0 = 1 ∧ ∀ m n : ℕ, (q (m+1)).eval (n : ℚ) =
        ∑ i ∈ Icc 1 n, (i : ℚ)^2 * (q m).eval (i : ℚ)) ∧
      ∀ p : ℕ, p.Prime → Odd p → ∃ t : ℤ,
        (∑ k ∈ range ((p-1)/2+1), quotient (fun j => coeffDen (q j)) ((p-1)/2) k)
          = 2 + (p : ℚ)*t := by
  refine ⟨qpoly, ⟨rfl, qpoly_eval⟩, ?_⟩
  intro p hp ho
  obtain ⟨h0, he, hi⟩ := prime_row p hp ho
  have h2 := hp.two_le
  obtain ⟨u,hu⟩ := ho
  exact sum_congruent (by omega) h0 he hi

end Conjectures.SquarePrimeRows

theorem OMA.solution : type_of% @OMA.S_oeis_a203278.main :=
  Conjectures.SquarePrimeRows.prime_row_sum
