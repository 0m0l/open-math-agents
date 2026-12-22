import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H1_R1

/-!
Proof of `OeisA115257.conjecture.R1.H1.R1.H1.R1.H1`: for every `n ≥ 3` and every monic quadratic
factor `A : ℤ[X]` of `F n = ∑ i ∈ range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i`,
we have `|A.coeff 1| < 32` and `|A.coeff 0| < 256`.

Using the central binomial recurrence `(k + 1) * C(2k+2, k+1) = (4k + 2) * C(2k, k)`, consecutive
coefficients of `F n` satisfy `a_i / a_{i+1} ≤ R := (4 - 2 / n)^2 < 16`. Applying the
Enestrom-Kakeya telescoping identity to `F_n(R * w)` shows every complex root `z` of `F n`
satisfies `‖z‖ ≤ R < 16`, and Vieta's formulas for the two complex roots of `A` yield
`|A.coeff 1| < 32` and `|A.coeff 0| < 256`.
-/

namespace OMA.P_OeisA115257_conjecture_R1_H1_R1_H1_R1_H1

open Finset Polynomial

private lemma centralBinom_sq_ratio (n i : ℕ) (hi : i < n) :
    ((Nat.centralBinom (n - i) : ℝ) ^ 2) ≤
      (4 - 2 / (n : ℝ)) ^ 2 * ((Nat.centralBinom (n - (i + 1)) : ℝ) ^ 2) := by
  let k := n - (i + 1)
  have hni : n - i = k + 1 := by omega
  have hkn : k + 1 ≤ n := by omega
  have hrec : ((k + 1 : ℝ)) * (Nat.centralBinom (k + 1) : ℝ) =
      (2 * (2 * (k : ℝ) + 1)) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hknR : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hdiv : 2 / (n : ℝ) ≤ 2 / (k + 1 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hkpos hknR
  have hratio : (Nat.centralBinom (k + 1) : ℝ) =
      (4 - 2 / (k + 1 : ℝ)) * (Nat.centralBinom k : ℝ) := by
    have h1 : (2 * (2 * (k : ℝ) + 1)) / (k + 1 : ℝ) = 4 - 2 / (k + 1 : ℝ) := by
      field_simp [hkpos.ne']
      ring
    rw [← h1, div_mul_eq_mul_div, ← hrec, mul_div_cancel_left₀ _ hkpos.ne']
  have hle : (Nat.centralBinom (k + 1) : ℝ) ≤ (4 - 2 / (n : ℝ)) * (Nat.centralBinom k : ℝ) := by
    rw [hratio]
    have hc : (0 : ℝ) ≤ (Nat.centralBinom k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnonneg : (0 : ℝ) ≤ (Nat.centralBinom (k + 1) : ℝ) := Nat.cast_nonneg _
  rw [hni]
  calc
    (Nat.centralBinom (k + 1) : ℝ) ^ 2
        ≤ ((4 - 2 / (n : ℝ)) * (Nat.centralBinom k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hle 2
    _ = (4 - 2 / (n : ℝ)) ^ 2 * (Nat.centralBinom k : ℝ) ^ 2 := by ring

private lemma telescope_complex (b : ℕ → ℝ) (w : ℂ) (n : ℕ) :
    (w - 1) * (∑ i ∈ range (n + 1), (b i : ℂ) * w ^ i) =
      (b n : ℂ) * w ^ (n + 1) -
        ((b 0 : ℂ) + ∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma telescope_real (b : ℕ → ℝ) (n : ℕ) :
    b 0 + ∑ i ∈ range n, (b (i + 1) - b i) = b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

private lemma root_norm_lt_16 (n : ℕ) (hn : 3 ≤ n) (z : ℂ)
    (hroot : Polynomial.eval₂ (Int.castRingHom ℂ) z
      (∑ i ∈ range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i) = 0) :
    ‖z‖ < 16 := by
  let R : ℝ := (4 - 2 / (n : ℝ)) ^ 2
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have h2n_le : 2 / (n : ℝ) ≤ 2 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
  have hRpos : 0 < R := by
    dsimp only [R]
    nlinarith
  have hRlt : R < 16 := by
    dsimp only [R]
    nlinarith
  suffices hle : ‖z‖ ≤ R from lt_of_le_of_lt hle hRlt
  by_contra hgt
  push Not at hgt
  let w : ℂ := z / (R : ℂ)
  have hw_norm : 1 < ‖w‖ := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    exact (one_lt_div hRpos).mpr hgt
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  let b : ℕ → ℝ := fun i => (Nat.centralBinom (n - i) : ℝ) ^ 2 * R ^ i
  have hb_mono : ∀ i < n, b i ≤ b (i + 1) := by
    intro i hi
    dsimp only [b]
    have hr := centralBinom_sq_ratio n i hi
    have hRp : 0 ≤ R ^ i := pow_nonneg hRpos.le i
    have hmul := mul_le_mul_of_nonneg_right hr hRp
    calc
      (Nat.centralBinom (n - i) : ℝ) ^ 2 * R ^ i
          ≤ R * (Nat.centralBinom (n - (i + 1)) : ℝ) ^ 2 * R ^ i := hmul
      _ = (Nat.centralBinom (n - (i + 1)) : ℝ) ^ 2 * R ^ (i + 1) := by
        rw [pow_succ']
        ring
  have hb0_pos : 0 < b 0 := by
    dsimp only [b]
    have hc : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
    positivity
  have hbn_pos : 0 < b n := by
    dsimp only [b]
    rw [Nat.sub_self]
    have hc : (0 : ℝ) < (Nat.centralBinom 0 : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos 0)
    positivity
  have hsum_zero : ∑ i ∈ range (n + 1), (b i : ℂ) * w ^ i = 0 := by
    have hev : Polynomial.eval₂ (Int.castRingHom ℂ) z
        (∑ i ∈ range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i) =
        ∑ i ∈ range (n + 1), (b i : ℂ) * w ^ i := by
      change Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
        (∑ i ∈ range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i) = _
      rw [map_sum]
      refine sum_congr rfl ?_
      intro i _
      change Polynomial.eval₂ (Int.castRingHom ℂ) z
          (C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i) = (b i : ℂ) * w ^ i
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      dsimp only [b, w]
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      simp only [eq_intCast]
      push_cast
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero i hRC)]
    rw [← hev]
    exact hroot
  have htel := telescope_complex b w n
  rw [hsum_zero, mul_zero] at htel
  have heq : (b n : ℂ) * w ^ (n + 1) =
      (b 0 : ℂ) + ∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1) :=
    (sub_eq_zero.mp htel.symm)
  have hnorm_lhs : ‖(b n : ℂ) * w ^ (n + 1)‖ = b n * ‖w‖ ^ (n + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hbn_pos.le]
  have hnorm_rhs :
      ‖(b 0 : ℂ) + ∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
        b n * ‖w‖ ^ n := by
    have htri1 :
        ‖(b 0 : ℂ) + ∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
          ‖(b 0 : ℂ)‖ + ‖∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ :=
      norm_add_le _ _
    have htri2 :
        ‖∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
          ∑ i ∈ range n, ‖((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ :=
      norm_sum_le _ _
    have hb0_norm : ‖(b 0 : ℂ)‖ = b 0 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hb0_pos.le]
    have h1wn : (1 : ℝ) ≤ ‖w‖ ^ n := one_le_pow₀ hw_norm.le
    have hterm : ∑ i ∈ range n, ‖((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖ ≤
        ∑ i ∈ range n, (b (i + 1) - b i) * ‖w‖ ^ n := by
      apply sum_le_sum
      intro i hi
      have hin : i < n := mem_range.mp hi
      have hdiff : 0 ≤ b (i + 1) - b i := sub_nonneg.mpr (hb_mono i hin)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw_norm.le (by omega)) hdiff
    calc
      ‖(b 0 : ℂ) + ∑ i ∈ range n, ((b (i + 1) - b i : ℝ) : ℂ) * w ^ (i + 1)‖
          ≤ b 0 + ∑ i ∈ range n, (b (i + 1) - b i) * ‖w‖ ^ n := by linarith
      _ ≤ b 0 * ‖w‖ ^ n + ∑ i ∈ range n, (b (i + 1) - b i) * ‖w‖ ^ n := by
        have : b 0 ≤ b 0 * ‖w‖ ^ n := by nlinarith
        linarith
      _ = (b 0 + ∑ i ∈ range n, (b (i + 1) - b i)) * ‖w‖ ^ n := by
        rw [← Finset.sum_mul, add_mul]
      _ = b n * ‖w‖ ^ n := by rw [telescope_real]
  have hineq : b n * ‖w‖ ^ (n + 1) ≤ b n * ‖w‖ ^ n := by
    rw [← hnorm_lhs, heq]
    exact hnorm_rhs
  have hwn_pos : 0 < ‖w‖ ^ n := pow_pos (by linarith) n
  have hstrict : b n * ‖w‖ ^ n < b n * ‖w‖ ^ (n + 1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right hwn_pos hw_norm) hbn_pos
  linarith

private lemma quadratic_decomp (A : ℤ[X]) (hmonic : A.Monic) (hdeg : A.natDegree = 2) :
    A = X ^ 2 + C (A.coeff 1) * X + C (A.coeff 0) := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hlead : A.coeff 2 = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  rw [hlead]
  simp only [pow_zero, mul_one, pow_one, map_one, one_mul]
  ring

end OMA.P_OeisA115257_conjecture_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro n hn A hmonic hdeg hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  dsimp only at hQ
  have hA := OMA.P_OeisA115257_conjecture_R1_H1_R1_H1_R1_H1.quadratic_decomp A hmonic hdeg
  let b : ℤ := A.coeff 1
  let c : ℤ := A.coeff 0
  let D : ℂ := (b : ℂ) ^ 2 - 4 * (c : ℂ)
  have hDdeg : (Polynomial.X ^ 2 - Polynomial.C D : Polynomial ℂ).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
    decide
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C D) hDdeg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hδ
  let r1 : ℂ := (-(b : ℂ) + δ) / 2
  let r2 : ℂ := (-(b : ℂ) - δ) / 2
  have hrootA : ∀ r : ℂ, r ^ 2 + (b : ℂ) * r + (c : ℂ) = 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) r
        (∑ i ∈ Finset.range (n + 1), Polynomial.C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * Polynomial.X ^ i) = 0 := by
    intro r hr
    rw [hQ, Polynomial.eval₂_mul, hA]
    have hAr : Polynomial.eval₂ (Int.castRingHom ℂ) r
        (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) = 0 := by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      simpa only [eq_intCast] using hr
    rw [hAr, zero_mul]
  have hr1_eq : r1 ^ 2 + (b : ℂ) * r1 + (c : ℂ) = 0 := by
    dsimp only [r1, D] at hδ ⊢
    linear_combination (1 / 4 : ℂ) * hδ
  have hr2_eq : r2 ^ 2 + (b : ℂ) * r2 + (c : ℂ) = 0 := by
    dsimp only [r2, D] at hδ ⊢
    linear_combination (1 / 4 : ℂ) * hδ
  have hr1_norm : ‖r1‖ < 16 :=
    OMA.P_OeisA115257_conjecture_R1_H1_R1_H1_R1_H1.root_norm_lt_16 n hn r1 (hrootA r1 hr1_eq)
  have hr2_norm : ‖r2‖ < 16 :=
    OMA.P_OeisA115257_conjecture_R1_H1_R1_H1_R1_H1.root_norm_lt_16 n hn r2 (hrootA r2 hr2_eq)
  have hsum : (b : ℂ) = -(r1 + r2) := by
    dsimp only [r1, r2]
    ring
  have hprod : (c : ℂ) = r1 * r2 := by
    dsimp only [r1, r2, D] at hδ ⊢
    linear_combination (1 / 4 : ℂ) * hδ
  have hb_real : |(b : ℝ)| < 32 := by
    have hnorm : ‖(b : ℂ)‖ = |(b : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hsum, norm_neg]
    exact (norm_add_le r1 r2).trans_lt (by linarith)
  have hc_real : |(c : ℝ)| < 256 := by
    have hnorm : ‖(c : ℂ)‖ = |(c : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hprod, norm_mul]
    nlinarith [norm_nonneg r1, norm_nonneg r2]
  constructor
  · exact_mod_cast hb_real
  · exact_mod_cast hc_real
