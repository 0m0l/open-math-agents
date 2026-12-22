import OMAReductions.R_arxiv_2611_12152_R1

namespace Arxiv261112152R1H1Proof

open Classical Complex Real Finset Matrix
open scoped BigOperators

/-! ### Helper lemmas on `cpow`, `legendreSym`, and quadratic characters -/

private lemma nat_cpow_half (n : ℕ) : ((n : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt (n : ℝ) : ℂ) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma cpow_half_mul (a b : ℕ) :
    (((a * b : ℕ) : ℂ) ^ (1 / 2 : ℂ)) = ((a : ℂ) ^ (1 / 2 : ℂ)) * ((b : ℂ) ^ (1 / 2 : ℂ)) := by
  rw [nat_cpow_half, nat_cpow_half, nat_cpow_half, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a),
    Complex.ofReal_mul]

private lemma cpow_half_ne_zero {n : ℕ} (hn : 0 < n) : ((n : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := by
  rw [nat_cpow_half]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))

private lemma exp_two_pi_I_mul_nat (k : ℕ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  exact Complex.exp_nat_mul_two_pi_mul_I k

private lemma chi_ne_zero_of_isUnit {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hsq : χ * χ = 1) {x : ZMod N} (hx : IsUnit x) : χ x ≠ 0 := by
  intro h0
  have h1 := congrArg (fun φ => φ x) hsq
  rw [MulChar.mul_apply, MulChar.one_apply hx, h0, mul_zero] at h1
  exact one_ne_zero h1.symm

private lemma legendreSym_congr {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

/-! ### Part 1: Schur's DFT trace & Vandermonde determinant for odd prime `p` -/

private noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma zeta_pow (p k : ℕ) :
    zeta p ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma zeta_pow_self {p : ℕ} (hp : 0 < p) : zeta p ^ p = 1 := by
  rw [zeta_pow]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [mul_div_cancel_right₀ _ hpC]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_pow_eq_one_iff {p : ℕ} (hp : 0 < p) (k : ℕ) :
    zeta p ^ k = 1 ↔ p ∣ k := by
  rw [zeta_pow, Complex.exp_eq_one_iff]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (k : ℂ) = (m : ℂ) * (p : ℂ) := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
            = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (p : ℂ)) * (p : ℂ) :=
                (div_mul_cancel₀ _ hpC).symm
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) := by rw [hm]
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (p : ℂ)) := by
        rw [h1]; ring
      exact mul_left_cancel₀ h2piI h2
    have hmZ : (k : ℤ) = m * (p : ℤ) := by exact_mod_cast hm'
    have hm_nonneg : 0 ≤ m := by
      by_contra hneg
      have hm_lt : m < 0 := lt_of_not_ge hneg
      have hpZ : (0 : ℤ) < (p : ℤ) := by omega
      have : m * (p : ℤ) < 0 := mul_neg_of_neg_of_pos hm_lt hpZ
      omega
    refine ⟨m.toNat, ?_⟩
    have hEq : (k : ℤ) = ((p * m.toNat : ℕ) : ℤ) := by
      rw [hmZ, Nat.cast_mul, Int.toNat_of_nonneg hm_nonneg]; ring
    exact_mod_cast hEq
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ), ?_⟩
    push_cast
    field_simp [hpC]

private lemma sum_zeta_pow {p : ℕ} (hp : 0 < p) (s : ℕ) :
    ∑ r : Fin p, zeta p ^ (r.val * s) = if p ∣ s then (p : ℂ) else 0 := by
  have h1 : ∀ r : Fin p, zeta p ^ (r.val * s) = (zeta p ^ s) ^ r.val := fun r => by
    rw [← pow_mul, mul_comm]
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun r => (zeta p ^ s) ^ r) p]
  by_cases hps : p ∣ s
  · rw [if_pos hps, (zeta_pow_eq_one_iff hp s).mpr hps]
    simp
  · rw [if_neg hps]
    have hne : zeta p ^ s ≠ 1 := fun h => hps ((zeta_pow_eq_one_iff hp s).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm s p, pow_mul, zeta_pow_self hp, one_pow, sub_self,
      zero_div]

private noncomputable def dftV (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.vandermonde (fun i : Fin p => zeta p ^ i.val)

private noncomputable def dftW (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  ((Real.sqrt (p : ℝ) : ℂ)⁻¹) • dftV p

private def reflJ (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p => if p ∣ (i.val + j.val) then 1 else 0

private lemma dftW_mul_dftW {p : ℕ} (hp : 0 < p) : dftW p * dftW p = reflJ p := by
  ext i k
  simp only [dftW, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dftV,
    Matrix.vandermonde_apply, reflJ, Matrix.of_apply]
  have hsqrt : (Real.sqrt (p : ℝ) : ℂ)⁻¹ * (Real.sqrt (p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hterm : ∀ r : Fin p,
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * (zeta p ^ i.val) ^ r.val) *
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * (zeta p ^ r.val) ^ k.val) =
      (p : ℂ)⁻¹ * zeta p ^ (r.val * (i.val + k.val)) := by
    intro r
    calc ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * (zeta p ^ i.val) ^ r.val) *
          ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * (zeta p ^ r.val) ^ k.val)
        = ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * (Real.sqrt (p : ℝ) : ℂ)⁻¹) *
          ((zeta p ^ i.val) ^ r.val * (zeta p ^ r.val) ^ k.val) := by ring
      _ = (p : ℂ)⁻¹ * zeta p ^ (r.val * (i.val + k.val)) := by
          rw [hsqrt, ← pow_mul, ← pow_mul, ← pow_add]
          congr 2
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_zeta_pow hp (i.val + k.val)]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  split_ifs
  · exact inv_mul_cancel₀ hpC
  · ring

private lemma reflJ_mul_reflJ {p : ℕ} (hp : 0 < p) : reflJ p * reflJ p = 1 := by
  ext i k
  simp only [Matrix.mul_apply, reflJ, Matrix.of_apply, Matrix.one_apply]
  let r0 : Fin p := ⟨(p - i.val) % p, Nat.mod_lt _ hp⟩
  have hr0 : p ∣ (i.val + r0.val) := by
    by_cases hi0 : i.val = 0
    · simp [r0, hi0]
    · have hlt : p - i.val < p := by omega
      have hmod : (p - i.val) % p = p - i.val := Nat.mod_eq_of_lt hlt
      simp only [r0, hmod]
      rw [show i.val + (p - i.val) = p by omega]
  have hr_uniq : ∀ r : Fin p, p ∣ (i.val + r.val) ↔ r = r0 := by
    intro r
    constructor
    · intro hdvd
      apply Fin.ext
      rcases hdvd with ⟨m, hm⟩
      have hm_le : m ≤ 1 := by
        have : i.val + r.val < 2 * p := by omega
        nlinarith
      interval_cases m
      · have hi0 : i.val = 0 := by omega
        have hr0' : r.val = 0 := by omega
        simp [r0, hi0, hr0']
      · have hi_pos : 0 < i.val := by omega
        have hlt : p - i.val < p := by omega
        have hmod : (p - i.val) % p = p - i.val := Nat.mod_eq_of_lt hlt
        simp only [r0, hmod]
        omega
    · rintro rfl; exact hr0
  rw [Finset.sum_eq_single r0]
  · rw [if_pos hr0, one_mul]
    have hiff : p ∣ (r0.val + k.val) ↔ i = k := by
      constructor
      · intro hdvd
        rcases hr0 with ⟨m1, hm1⟩
        rcases hdvd with ⟨m2, hm2⟩
        apply Fin.ext
        have : i.val < p := i.isLt
        have : k.val < p := k.isLt
        have : r0.val < p := r0.isLt
        have hm1_le : m1 ≤ 1 := by nlinarith
        have hm2_le : m2 ≤ 1 := by nlinarith
        interval_cases m1 <;> interval_cases m2 <;> omega
      · rintro rfl
        rw [add_comm]
        exact hr0
    by_cases hik : i = k
    · rw [if_pos (hiff.mpr hik), if_pos hik]
    · rw [if_neg (fun h => hik (hiff.mp h)), if_neg hik]
  · intro r _ hne
    rw [if_neg (fun h => hne ((hr_uniq r).mp h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ r0) h

private lemma dftW_pow_four {p : ℕ} (hp : 0 < p) : dftW p ^ 4 = 1 := by
  calc dftW p ^ 4 = (dftW p * dftW p) * (dftW p * dftW p) := by
        simp only [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    _ = reflJ p * reflJ p := by rw [dftW_mul_dftW hp]
    _ = 1 := reflJ_mul_reflJ hp

private lemma trace_reflJ {p : ℕ} (hp : Odd p) : (reflJ p).trace = 1 := by
  have hp0 : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, reflJ, Matrix.of_apply]
  let z0 : Fin p := ⟨0, hp0⟩
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro i _ hne
    have hndvd : ¬ p ∣ (i.val + i.val) := by
      rintro ⟨m, hm⟩
      have hi_pos : 0 < i.val := by
        by_contra h0
        apply hne; apply Fin.ext; simp [z0]; omega
      have hlt : i.val + i.val < 2 * p := by omega
      have hm1 : m = 1 := by nlinarith
      subst hm1
      rcases hp with ⟨k, rfl⟩
      omega
    rw [if_neg hndvd]
  · intro h; exact absurd (Finset.mem_univ z0) h

private lemma sum_range_rev (p : ℕ) :
    ∑ i ∈ Finset.range p, (p - 1 - i) = ∑ k ∈ Finset.range p, k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hshift : ∀ k ∈ Finset.range n, n - (k + 1) = n - 1 - k := by intro k _; omega
    rw [Finset.sum_congr rfl hshift, ih, Finset.sum_range_succ, add_comm]

private lemma sum_Ioi_card (p : ℕ) :
    ∑ i : Fin p, (Finset.Ioi i).card = p * (p - 1) / 2 := by
  have h1 : ∀ i : Fin p, (Finset.Ioi i).card = p - 1 - i.val := by
    intro i
    have hbij : (Finset.Ioi i).card = (Finset.Ioo i.val p).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ioi] at hj
        rw [Finset.mem_Ioo]
        exact ⟨hj, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro b hb
        rw [Finset.mem_Ioo] at hb
        exact ⟨⟨b, hb.2⟩, Finset.mem_Ioi.mpr hb.1, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => p - 1 - i) p, sum_range_rev, Finset.sum_range_id]

private lemma sum_Ioi_add (p : ℕ) :
    2 * (∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val)) = p * (p - 1) ^ 2 := by
  have hdouble :
      2 * (∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val)) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) := by
    have hsplit : ∀ i : Fin p,
        ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
        (∑ j ∈ Finset.Ioi i, (j.val + i.val)) + (∑ j ∈ Finset.Iio i, (j.val + i.val)) := by
      intro i
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Ioi] at hj1
        rw [Finset.mem_Iio] at hj2
        exact lt_asymm hj1 hj2
    have hswap :
        ∑ i : Fin p, ∑ j ∈ Finset.Iio i, (j.val + i.val) =
        ∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) := by
      trans (∑ x ∈ (Finset.univ : Finset (Fin p)).sigma (fun i => Finset.Iio i),
          (x.2.val + x.1.val))
      · rw [Finset.sum_sigma]
      trans (∑ x ∈ (Finset.univ : Finset (Fin p)).sigma (fun i => Finset.Ioi i),
          (x.2.val + x.1.val))
      · refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio,
            Finset.mem_Ioi] at hx ⊢
          exact hx
        · intro x1 _ x2 _ h
          cases x1; cases x2; simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩; subst h1; simp_all
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at hy
          refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
          simp [hy]
        · intro x _; ring
      · rw [Finset.sum_sigma]
    calc 2 * (∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val))
        = (∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val)) +
          (∑ i : Fin p, ∑ j ∈ Finset.Iio i, (j.val + i.val)) := by rw [hswap, two_mul]
      _ = ∑ i : Fin p, ((∑ j ∈ Finset.Ioi i, (j.val + i.val)) +
          (∑ j ∈ Finset.Iio i, (j.val + i.val))) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) :=
          Finset.sum_congr rfl fun i _ => (hsplit i).symm
  rw [hdouble]
  have hall :
      ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
      (∑ i : Fin p, ∑ j : Fin p, (j.val + i.val)) - ∑ i : Fin p, (i.val + i.val) := by
    have h1 : ∀ i : Fin p,
        ∑ j : Fin p, (j.val + i.val) =
        (∑ j ∈ Finset.univ.erase i, (j.val + i.val)) + (i.val + i.val) := fun i =>
      (Finset.sum_erase_add Finset.univ (fun j : Fin p => j.val + i.val) (Finset.mem_univ i)).symm
    have h2 : ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) =
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val)) +
        ∑ i : Fin p, (i.val + i.val) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h1 i
    omega
  rw [hall]
  have hS : 2 * (∑ i : Fin p, i.val) = p * (p - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) p, Finset.sum_range_id]
    have heven : 2 ∣ p * (p - 1) := by
      rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    omega
  have hsum1 : ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) = 2 * p * (∑ i : Fin p, i.val) := by
    have hA : ∑ i : Fin p, ∑ j : Fin p, j.val = p * ∑ j : Fin p, j.val := by
      simp [Finset.sum_const, Fintype.card_fin]
    have hB : ∑ i : Fin p, ∑ _j : Fin p, i.val = p * ∑ i : Fin p, i.val := by
      simp [Finset.sum_const, Fintype.card_fin, ← Finset.mul_sum]
    calc ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val)
        = (∑ i : Fin p, ∑ j : Fin p, j.val) + (∑ i : Fin p, ∑ _j : Fin p, i.val) := by
            simp_rw [Finset.sum_add_distrib]
      _ = p * (∑ j : Fin p, j.val) + p * (∑ i : Fin p, i.val) := by rw [hA, hB]
      _ = 2 * p * (∑ i : Fin p, i.val) := by ring
  have hsum2 : ∑ i : Fin p, (i.val + i.val) = 2 * (∑ i : Fin p, i.val) := by
    simp_rw [← two_mul, ← Finset.mul_sum]
  rw [hsum1, hsum2]
  have hsub : 2 * p * (∑ i : Fin p, i.val) - 2 * (∑ i : Fin p, i.val) =
      (p - 1) * (2 * ∑ i : Fin p, i.val) := by
    cases p with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have : 2 * (n + 1) * ∑ i : Fin (n + 1), i.val =
          n * (2 * ∑ i : Fin (n + 1), i.val) + 2 * ∑ i : Fin (n + 1), i.val := by ring
      omega
  rw [hsub, hS]
  ring

private lemma zeta_sub_eq {p : ℕ} (hp : 0 < p) {i j : Fin p} (hij : i < j) :
    zeta p ^ j.val - zeta p ^ i.val =
      Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ)) *
        (Complex.I * ((2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ)) := by
  rw [zeta_pow, zeta_pow]
  set A : ℂ := Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ)
  set B : ℂ := Real.pi * Complex.I * ((j.val - i.val : ℕ) : ℂ) / (p : ℂ)
  have hle : i.val ≤ j.val := le_of_lt hij
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (p : ℂ) = A + B := by
    simp only [A, B, Nat.cast_add, Nat.cast_sub hle]
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (i.val : ℂ) / (p : ℂ) = A + (-B) := by
    simp only [A, B, Nat.cast_add, Nat.cast_sub hle]
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
  congr 1
  have hB : B = ((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [B, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [hB, Complex.ofReal_mul, Complex.ofReal_sin]
  have hsin' : Complex.exp (((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin ((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
    rw [Complex.sin]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hmul : -(((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by ring
    rw [hmul]
    field_simp [hne]
    simp only [Complex.I_sq]
    ring
  rw [hsin']
  push_cast
  ring

private lemma det_dftW {p : ℕ} (hp : Odd p) :
    (dftW p).det = Complex.I ^ (p * (p - 1) / 2) := by
  have hp0 : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  have hdet_smul : (dftW p).det = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) ^ p * (dftV p).det := by
    rw [dftW, Matrix.det_smul, Fintype.card_fin]
  rw [hdet_smul, dftV, Matrix.det_vandermonde]
  have hprod_eq :
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (zeta p ^ j.val - zeta p ^ i.val) =
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ))) *
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, Complex.I) *
      ((∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        (2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ))) : ℝ) : ℂ) := by
    have hstep : ∀ i : Fin p,
        ∏ j ∈ Finset.Ioi i, (zeta p ^ j.val - zeta p ^ i.val) =
        (∏ j ∈ Finset.Ioi i,
          Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ))) *
        ((∏ j ∈ Finset.Ioi i, Complex.I) *
         (∏ j ∈ Finset.Ioi i,
          ((2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ))) := by
      intro i
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      exact zeta_sub_eq hp0 (Finset.mem_Ioi.mp hj)
    rw [Finset.prod_congr rfl fun i _ => hstep i]
    conv_lhs => simp only [Finset.prod_mul_distrib]
    have hofReal :
        (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          ((2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ)) =
        ((∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
          (2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ))) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_prod]
    rw [hofReal, ← mul_assoc]
  rw [hprod_eq]
  have hexp1 :
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    have hinner : ∀ i : Fin p,
        ∏ j ∈ Finset.Ioi i,
          Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((∑ j ∈ Finset.Ioi i, (j.val + i.val) : ℕ) : ℂ) / (p : ℂ)) := by
      intro i
      rw [← Complex.exp_sum]
      congr 1
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    simp_rw [hinner]
    rw [← Complex.exp_sum]
    have harg_sum :
        ∑ i : Fin p,
          Real.pi * Complex.I * ((∑ j ∈ Finset.Ioi i, (j.val + i.val) : ℕ) : ℂ) / (p : ℂ) =
        Real.pi * Complex.I * ((∑ i : Fin p, ∑ j ∈ Finset.Ioi i, (j.val + i.val) : ℕ) : ℂ) / (p : ℂ) := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    rw [harg_sum]
    rcases hp with ⟨k, rfl⟩
    have hsum : ∑ i : Fin (2 * k + 1), ∑ j ∈ Finset.Ioi i, (j.val + i.val) =
        (2 * k + 1) * (2 * k ^ 2) := by
      have h := sum_Ioi_add (2 * k + 1)
      simp only [Nat.add_sub_cancel] at h
      have hsq : (2 * k + 1) * (2 * k) ^ 2 = 2 * ((2 * k + 1) * (2 * k ^ 2)) := by ring
      omega
    rw [hsum]
    have hpC : (2 * (k : ℂ) + 1) ≠ 0 := by
      have : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    have harg : (Real.pi : ℂ) * Complex.I * (((2 * k + 1) * (2 * k ^ 2) : ℕ) : ℂ) /
        ((2 * k + 1 : ℕ) : ℂ) = ((k ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hpC]
    rw [harg]
    exact exp_two_pi_I_mul_nat (k ^ 2)
  have hIpow : ∏ i : Fin p, ∏ _j ∈ Finset.Ioi i, Complex.I = Complex.I ^ (p * (p - 1) / 2) := by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_Ioi_card]
  set R : ℝ := ((Real.sqrt (p : ℝ))⁻¹) ^ p *
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        (2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ)))
  have hR_pos : 0 < R := by
    apply mul_pos
    · exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp0))) p
    · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hij' : i.val < j.val := hij
      have hlt : j.val < p := j.isLt
      apply mul_pos (by norm_num)
      apply Real.sin_pos_of_pos_of_lt_pi
      · apply div_pos
        · exact mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
        · exact Nat.cast_pos.mpr hp0
      · rw [div_lt_iff₀ (Nat.cast_pos.mpr hp0)]
        have hcast : ((j.val - i.val : ℕ) : ℝ) < (p : ℝ) := by
          exact_mod_cast (show j.val - i.val < p by omega)
        nlinarith [Real.pi_pos]
  have hdet_eq : ((Real.sqrt (p : ℝ) : ℂ)⁻¹) ^ p *
      ((∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        Complex.exp (Real.pi * Complex.I * ((j.val + i.val : ℕ) : ℂ) / (p : ℂ))) *
      (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, Complex.I) *
      ((∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        (2 * Real.sin (Real.pi * ((j.val - i.val : ℕ) : ℝ) / (p : ℝ))) : ℝ) : ℂ)) =
      (R : ℂ) * Complex.I ^ (p * (p - 1) / 2) := by
    rw [hexp1, hIpow, one_mul]
    simp only [R, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    ring
  rw [hdet_eq]
  have hdet4 : ((R : ℂ) * Complex.I ^ (p * (p - 1) / 2)) ^ 4 = 1 := by
    have h1 : (dftW p).det ^ 4 = 1 := by
      rw [← Matrix.det_pow, dftW_pow_four hp0, Matrix.det_one]
    rwa [hdet_smul, dftV, Matrix.det_vandermonde, hprod_eq, hdet_eq] at h1
  have hnorm : ‖(R : ℂ) * Complex.I ^ (p * (p - 1) / 2)‖ = 1 := by
    have h4 : ‖(R : ℂ) * Complex.I ^ (p * (p - 1) / 2)‖ ^ 4 = 1 := by
      rw [← norm_pow, hdet4, norm_one]
    have hnn : 0 ≤ ‖(R : ℂ) * Complex.I ^ (p * (p - 1) / 2)‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖(R : ℂ) * Complex.I ^ (p * (p - 1) / 2)‖ ^ 2 - 1),
      sq_nonneg (‖(R : ℂ) * Complex.I ^ (p * (p - 1) / 2)‖ - 1)]
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR_pos.le] at hnorm
  rw [hnorm, Complex.ofReal_one, one_mul]

/-! ### Eigenvalue multiplicities of `dftW p` via the 4 explicit idempotents -/

private noncomputable def eigVal : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

private noncomputable def eigProj (p : ℕ) (k : Fin 4) : Matrix (Fin p) (Fin p) ℂ :=
  let W := dftW p
  let l := eigVal k
  ((4 : ℂ)⁻¹) • (1 + l⁻¹ • W + (l⁻¹ ^ 2) • W ^ 2 + (l⁻¹ ^ 3) • W ^ 3)

private lemma eigVal_pow_four (k : Fin 4) : eigVal k ^ 4 = 1 := by
  fin_cases k <;> simp [eigVal]
  · norm_num
  · rw [show (-Complex.I) ^ 4 = (-1 : ℂ) ^ 4 * Complex.I ^ 4 by ring]
    simp; norm_num

private lemma eigVal_ne_zero (k : Fin 4) : eigVal k ≠ 0 := by
  fin_cases k <;> simp [eigVal, Complex.I_ne_zero]

private lemma eigVal_inv_mul_self (k : Fin 4) : (eigVal k)⁻¹ * eigVal k = 1 :=
  inv_mul_cancel₀ (eigVal_ne_zero k)

private lemma sum_eigProj (p : ℕ) : ∑ k : Fin 4, eigProj p k = 1 := by
  simp only [Fin.sum_univ_four, eigProj, eigVal]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    inv_one, inv_neg, Complex.inv_I, neg_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma dftW_mul_eigProj {p : ℕ} (hp : 0 < p) (k : Fin 4) :
    dftW p * eigProj p k = eigVal k • eigProj p k := by
  simp only [eigProj]
  have h4 : dftW p ^ 4 = 1 := dftW_pow_four hp
  have hl4 : (eigVal k)⁻¹ ^ 4 = 1 := by rw [inv_pow, eigVal_pow_four, inv_one]
  have hlinv : eigVal k * (eigVal k)⁻¹ = 1 := mul_inv_cancel₀ (eigVal_ne_zero k)
  rw [Matrix.mul_smul, smul_smul, mul_comm (eigVal k), ← smul_smul]
  congr 1
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul]
  have hw2 : dftW p * dftW p ^ 2 = dftW p ^ 3 := by rw [← pow_succ']
  have hw3 : dftW p * dftW p ^ 3 = 1 := by rw [← pow_succ', h4]
  have hw1 : dftW p * dftW p = dftW p ^ 2 := (pow_two _).symm
  rw [hw1, hw2, hw3]
  have hc0 : eigVal k * (eigVal k)⁻¹ ^ 3 = (eigVal k)⁻¹ ^ 2 := by
    calc eigVal k * (eigVal k)⁻¹ ^ 3 = (eigVal k * (eigVal k)⁻¹) * (eigVal k)⁻¹ ^ 2 := by ring
      _ = (eigVal k)⁻¹ ^ 2 := by rw [hlinv, one_mul]
  have hc1 : eigVal k * (eigVal k)⁻¹ ^ 2 = (eigVal k)⁻¹ := by
    calc eigVal k * (eigVal k)⁻¹ ^ 2 = (eigVal k * (eigVal k)⁻¹) * (eigVal k)⁻¹ := by ring
      _ = (eigVal k)⁻¹ := by rw [hlinv, one_mul]
  have hc2 : (eigVal k)⁻¹ ^ 3 = eigVal k := by
    have : eigVal k * (eigVal k)⁻¹ ^ 4 = eigVal k := by rw [hl4, mul_one]
    calc (eigVal k)⁻¹ ^ 3 = (eigVal k * (eigVal k)⁻¹) * (eigVal k)⁻¹ ^ 3 := by rw [hlinv, one_mul]
      _ = eigVal k * (eigVal k)⁻¹ ^ 4 := by ring
      _ = eigVal k := this
  rw [hc0, hc1, hlinv, one_smul, hc2]
  abel

private lemma eigProj_mul_eigProj {p : ℕ} (hp : 0 < p) (k l : Fin 4) :
    eigProj p k * eigProj p l = if k = l then eigProj p k else 0 := by
  have hpow : ∀ n : ℕ, dftW p ^ n * eigProj p l = (eigVal l ^ n) • eigProj p l := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, dftW_mul_eigProj hp l,
        smul_smul, pow_succ']
      ring_nf
  have hcalc : eigProj p k * eigProj p l =
      (((4 : ℂ)⁻¹) * (1 + (eigVal k)⁻¹ * eigVal l +
        (eigVal k)⁻¹ ^ 2 * eigVal l ^ 2 + (eigVal k)⁻¹ ^ 3 * eigVal l ^ 3)) • eigProj p l := by
    change (((4 : ℂ)⁻¹) • (1 + (eigVal k)⁻¹ • dftW p + (eigVal k)⁻¹ ^ 2 • dftW p ^ 2 +
      (eigVal k)⁻¹ ^ 3 • dftW p ^ 3)) * eigProj p l = _
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
    rw [dftW_mul_eigProj hp l, hpow 2, hpow 3]
    simp only [smul_smul]
    conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [← one_smul ℂ (eigProj p l)]
    rw [← add_smul, ← add_smul, ← add_smul, smul_smul]
  rw [hcalc]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have h1 : (eigVal k)⁻¹ * eigVal k = 1 := eigVal_inv_mul_self k
    have hcoeff : ((4 : ℂ)⁻¹) * (1 + (eigVal k)⁻¹ * eigVal k +
        (eigVal k)⁻¹ ^ 2 * eigVal k ^ 2 + (eigVal k)⁻¹ ^ 3 * eigVal k ^ 3) = 1 := by
      have h2 : (eigVal k)⁻¹ ^ 2 * eigVal k ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
      have h3 : (eigVal k)⁻¹ ^ 3 * eigVal k ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
      rw [h1, h2, h3]; norm_num
    rw [hcoeff, one_smul]
  · rw [if_neg hkl]
    have hcoeff : 1 + (eigVal k)⁻¹ * eigVal l +
        (eigVal k)⁻¹ ^ 2 * eigVal l ^ 2 + (eigVal k)⁻¹ ^ 3 * eigVal l ^ 3 = 0 := by
      set r := (eigVal k)⁻¹ * eigVal l
      have hr4 : r ^ 4 = 1 := by
        simp only [r, mul_pow, inv_pow, eigVal_pow_four, inv_one, one_mul]
      have hr_ne : r ≠ 1 := by
        intro hr1
        have heq : eigVal k = eigVal l := by
          calc eigVal k = eigVal k * 1 := (mul_one _).symm
            _ = eigVal k * ((eigVal k)⁻¹ * eigVal l) := by rw [← hr1]
            _ = (eigVal k * (eigVal k)⁻¹) * eigVal l := by ring
            _ = eigVal l := by rw [mul_inv_cancel₀ (eigVal_ne_zero k), one_mul]
        apply hkl
        have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        fin_cases k <;> fin_cases l <;> simp [eigVal] at hre him ⊢
        all_goals linarith
      have hfac : (r - 1) * (1 + r + r ^ 2 + r ^ 3) = r ^ 4 - 1 := by ring
      rw [hr4, sub_self] at hfac
      have h0 : 1 + r + r ^ 2 + r ^ 3 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hr_ne)
      convert h0 using 1
      simp only [r, mul_pow]
    rw [hcoeff, mul_zero, zero_smul]

private lemma eigProj_zero_add_one {p : ℕ} (hp : 0 < p) :
    eigProj p 0 + eigProj p 1 = ((2 : ℂ)⁻¹) • (1 + reflJ p) := by
  simp only [eigProj, eigVal, inv_one, inv_neg]
  have hw2 : dftW p ^ 2 = reflJ p := by rw [pow_two, dftW_mul_dftW hp]
  rw [hw2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private lemma schur_multiplicities {p : ℕ} (hp : Odd p) :
    ∃ m : Fin 4 → ℕ,
      m 0 + m 1 = (p + 1) / 2 ∧
      m 2 + m 3 = (p - 1) / 2 ∧
      (dftW p).trace = (m 0 : ℂ) - (m 1 : ℂ) + Complex.I * ((m 2 : ℂ) - (m 3 : ℂ)) ∧
      (dftW p).det = (-1 : ℂ) ^ m 1 * Complex.I ^ m 2 * (-Complex.I) ^ m 3 := by
  have hp0 : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  let V := Fin p → ℂ
  let f : V →ₗ[ℂ] V := Matrix.toLin' (dftW p)
  let P : Fin 4 → (V →ₗ[ℂ] V) := fun k => Matrix.toLin' (eigProj p k)
  let E : Fin 4 → Submodule ℂ V := fun k => LinearMap.range (P k)
  let m : Fin 4 → ℕ := fun k => Module.finrank ℂ (E k)
  let bk : ∀ k : Fin 4, Module.Basis (Fin (m k)) ℂ (E k) := fun k => Module.finBasis ℂ (E k)
  let idx := Σ k : Fin 4, Fin (m k)
  let vec : idx → V := fun s => (bk s.1 s.2 : V)
  have hP_comp : ∀ k l : Fin 4, (P k).comp (P l) = if k = l then P k else 0 := by
    intro k l
    change Matrix.toLin' (eigProj p k) ∘ₗ Matrix.toLin' (eigProj p l) = _
    rw [← Matrix.toLin'_mul, eigProj_mul_eigProj hp0 k l]
    split_ifs
    · rfl
    · simp
  have hP_apply : ∀ k l : Fin 4, ∀ x ∈ E l, P k x = if k = l then x else 0 := by
    intro k l x hx
    rcases hx with ⟨y, rfl⟩
    change ((P k).comp (P l)) y = _
    rw [hP_comp k l]
    split_ifs with h
    · rw [h]
    · exact LinearMap.zero_apply y
  have hP_sum : ∀ x : V, ∑ k : Fin 4, P k x = x := by
    intro x
    have h1 : (∑ k : Fin 4, P k) = LinearMap.id := by
      simp only [P, ← map_sum, sum_eigProj, Matrix.toLin'_one]
    have h2 := LinearMap.congr_fun h1 x
    simpa [LinearMap.sum_apply] using h2
  have hf_on_E : ∀ k : Fin 4, ∀ x ∈ E k, f x = eigVal k • x := by
    intro k x hx
    rcases hx with ⟨y, rfl⟩
    change (f.comp (P k)) y = _
    have hcomp : f.comp (P k) = eigVal k • P k := by
      change Matrix.toLin' (dftW p) ∘ₗ Matrix.toLin' (eigProj p k) = _
      rw [← Matrix.toLin'_mul, dftW_mul_eigProj hp0 k, map_smul]
    rw [hcomp, LinearMap.smul_apply]
  have hli : LinearIndependent ℂ vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hPs : P s.1 (∑ t : idx, g t • vec t) = 0 := by rw [hg, map_zero]
    rw [map_sum] at hPs
    have hterm : ∀ t : idx, P s.1 (g t • vec t) = if s.1 = t.1 then g t • vec t else 0 := by
      intro t
      rw [map_smul, hP_apply s.1 t.1 (vec t) (bk t.1 t.2).2]
      split_ifs <;> simp
    simp_rw [hterm] at hPs
    rw [Fintype.sum_sigma] at hPs
    rw [Finset.sum_eq_single s.1] at hPs
    · simp only [ite_true] at hPs
      have hsub : ∑ j : Fin (m s.1), g ⟨s.1, j⟩ • bk s.1 j = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, vec] using hPs
      exact Fintype.linearIndependent_iff.mp (bk s.1).linearIndependent
        (fun j => g ⟨s.1, j⟩) hsub s.2
    · intro k _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ s.1) h
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vec) := by
    intro x _
    rw [← hP_sum x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hx : (⟨P k x, LinearMap.mem_range_self (P k) x⟩ : E k) =
        ∑ j : Fin (m k), (bk k).repr ⟨P k x, LinearMap.mem_range_self (P k) x⟩ j • bk k j :=
      ((bk k).sum_repr _).symm
    have hxV : P k x =
        ∑ j : Fin (m k), (bk k).repr ⟨P k x, LinearMap.mem_range_self (P k) x⟩ j • vec ⟨k, j⟩ := by
      have hcoe := congrArg Subtype.val hx
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hcoe
    rw [hxV]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  let B : Module.Basis idx ℂ V := Module.Basis.mk hli hspan
  have hB : ∀ s : idx, B s = vec s := fun s => by simp [B]
  have hf_mat : LinearMap.toMatrix B B f = Matrix.diagonal (fun s : idx => eigVal s.1) := by
    ext t s
    rw [LinearMap.toMatrix_apply, hB s, hf_on_E s.1 (vec s) (bk s.1 s.2).2, ← hB s,
      map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  have htrace_W : (dftW p).trace = (m 0 : ℂ) - (m 1 : ℂ) + Complex.I * ((m 2 : ℂ) - (m 3 : ℂ)) := by
    have htr1 : LinearMap.trace ℂ V f = (dftW p).trace := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin p)) f]
      congr 1
      ext i j
      simp [f]
    rw [← htr1, LinearMap.trace_eq_matrix_trace ℂ B f, hf_mat, Matrix.trace_diagonal,
      Fintype.sum_sigma]
    simp [Fin.sum_univ_four, eigVal]
    ring
  have hdet_W : (dftW p).det = (-1 : ℂ) ^ m 1 * Complex.I ^ m 2 * (-Complex.I) ^ m 3 := by
    rw [← LinearMap.det_toLin' (dftW p)]
    change LinearMap.det f = _
    rw [← LinearMap.det_toMatrix B f, hf_mat, Matrix.det_diagonal, Fintype.prod_sigma]
    simp [Fin.prod_univ_four, eigVal]
  have hmat_01 : LinearMap.toMatrix B B (P 0 + P 1) =
      Matrix.diagonal (fun s : idx => if s.1 = 0 ∨ s.1 = 1 then (1 : ℂ) else 0) := by
    ext t s
    rw [LinearMap.toMatrix_apply, hB s, LinearMap.add_apply,
      hP_apply 0 s.1 (vec s) (bk s.1 s.2).2, hP_apply 1 s.1 (vec s) (bk s.1 s.2).2,
      Matrix.diagonal_apply]
    have hval : (if (0 : Fin 4) = s.1 then vec s else 0) + (if (1 : Fin 4) = s.1 then vec s else 0) =
        (if s.1 = 0 ∨ s.1 = 1 then (1 : ℂ) else 0) • B s := by
      rw [hB s]
      rcases s with ⟨k, j⟩
      fin_cases k <;> simp
    rw [hval, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  have htr_01 : ((m 0 + m 1 : ℕ) : ℂ) = ((p : ℂ) + 1) / 2 := by
    have h1 : LinearMap.trace ℂ V (P 0 + P 1) = (eigProj p 0 + eigProj p 1).trace := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin p))]
      congr 1
      ext i j
      simp [P]
    have h2 : LinearMap.trace ℂ V (P 0 + P 1) = ((m 0 + m 1 : ℕ) : ℂ) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ B, hmat_01, Matrix.trace_diagonal, Fintype.sum_sigma]
      simp [Fin.sum_univ_four]
    rw [← h2, h1, eigProj_zero_add_one hp0, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      trace_reflJ hp, Fintype.card_fin, smul_eq_mul]
    ring
  have hm01 : m 0 + m 1 = (p + 1) / 2 := by
    have h2 : ((2 * (m 0 + m 1) : ℕ) : ℂ) = ((p + 1 : ℕ) : ℂ) := by
      push_cast at htr_01 ⊢
      linear_combination 2 * htr_01
    have hnat : 2 * (m 0 + m 1) = p + 1 := Nat.cast_injective h2
    omega
  have htot : m 0 + m 1 + m 2 + m 3 = p := by
    have hcard : Fintype.card idx = p := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_pi, Fintype.card_fin] at h1
      exact h1.symm
    simp only [idx, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_four] at hcard
    omega
  have hm23 : m 2 + m 3 = (p - 1) / 2 := by
    rcases hp with ⟨k, rfl⟩
    omega
  exact ⟨m, hm01, hm23, htrace_W, hdet_W⟩

/-! ### Part 1b: Connecting odd prime primitive quadratic character to `dftW p` -/

private lemma chi_eq_legendreSym_of_prime {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {χ : DirichletCharacter ℂ p} (hne : χ ≠ 1) (hsq : χ * χ = 1) (a : ZMod p) :
    χ a = (legendreSym p a.val : ℂ) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hp_ne1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
    rw [χ.map_zero' hp_ne1, ZMod.val_zero]
    simp [legendreSym.at_zero]
  · have ha_unit : IsUnit a := isUnit_iff_ne_zero.mpr ha0
    have hsq_one : ∀ x : ZMod p, x ≠ 0 → IsSquare x → χ x = 1 := by
      rintro x hx ⟨y, rfl⟩
      have h1 : (χ * χ) y = (1 : DirichletCharacter ℂ p) y := congrArg (fun φ => φ y) hsq
      have hy : IsUnit y := isUnit_iff_ne_zero.mpr fun hy0 => hx (by simp [hy0])
      rw [MulChar.mul_apply, MulChar.one_apply hy] at h1
      simpa [map_mul] using h1
    have hleg_eq : (legendreSym p a.val : ℂ) = if IsSquare a then 1 else -1 := by
      have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
      by_cases hsqa : IsSquare a
      · rw [if_pos hsqa]
        have h1 : legendreSym p (a.val : ℤ) = 1 :=
          (legendreSym.eq_one_iff p (by rwa [hcast])).mpr (by rwa [hcast])
        rw [h1]; norm_num
      · rw [if_neg hsqa]
        have hm1 : legendreSym p (a.val : ℤ) = -1 :=
          (legendreSym.eq_neg_one_iff p).mpr (by rwa [hcast])
        rw [hm1]; norm_num
    rw [hleg_eq]
    by_cases hsqa : IsSquare a
    · rw [if_pos hsqa]
      exact hsq_one a ha0 hsqa
    · rw [if_neg hsqa]
      have hex : ∃ u : ZMod p, u ≠ 0 ∧ χ u = -1 := by
        by_contra hall
        push Not at hall
        apply hne
        ext x
        have hx0 : (x : ZMod p) ≠ 0 := Units.ne_zero x
        have hval := OMA.R_arxiv_2611_12152_R1.chi_mul_self_values hsq (x : ZMod p)
        rcases hval with h0 | h1 | hm1
        · exact absurd h0 (chi_ne_zero_of_isUnit hsq x.isUnit)
        · rw [h1, MulChar.one_apply x.isUnit]
        · exact absurd hm1 (hall x hx0)
      rcases hex with ⟨u, hu0, hχu⟩
      have hnsqu : ¬ IsSquare u := fun h => by
        have := hsq_one u hu0 h
        rw [hχu] at this
        norm_num at this
      have hau_sq : IsSquare (a * u⁻¹) := by
        have ha_cast : ((a.val : ℤ) : ZMod p) = a := by simp
        have hu_cast : ((u.val : ℤ) : ZMod p) = u := by simp
        have hleg_u : legendreSym p u.val = -1 :=
          (legendreSym.eq_neg_one_iff p).mpr (by rwa [hu_cast])
        have hleg_a : legendreSym p a.val = -1 :=
          (legendreSym.eq_neg_one_iff p).mpr (by rwa [ha_cast])
        have hprod : legendreSym p ((a * u⁻¹).val : ℤ) = 1 := by
          have hu_inv : (((a * u⁻¹).val : ℤ) * (u.val : ℤ) : ZMod p) = ((a.val : ℤ) : ZMod p) := by
            simp [mul_assoc, inv_mul_cancel₀ hu0]
          have hmul : legendreSym p ((a * u⁻¹).val : ℤ) * legendreSym p u.val =
              legendreSym p a.val := by
            rw [← legendreSym.mul]
            exact legendreSym_congr (by simpa using hu_inv)
          rw [hleg_u, hleg_a] at hmul
          omega
        have hne0 : (((a * u⁻¹).val : ℤ) : ZMod p) ≠ 0 := by simp [ha0, hu0]
        have := (legendreSym.eq_one_iff p hne0).mp hprod
        simpa using this
      have hau_ne : a * u⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hu0)
      have hχau : χ (a * u⁻¹) = 1 := hsq_one (a * u⁻¹) hau_ne hau_sq
      calc χ a = χ ((a * u⁻¹) * u) := by rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
        _ = χ (a * u⁻¹) * χ u := map_mul χ _ _
        _ = 1 * (-1) := by rw [hχau, hχu]
        _ = -1 := by ring

private lemma gaussSum_eq_sq_sum_of_prime {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {χ : DirichletCharacter ℂ p} (hne : χ ≠ 1) (hsq : χ * χ = 1) :
    gaussSum χ ZMod.stdAddChar = ∑ k : ZMod p, ZMod.stdAddChar (k ^ 2) := by
  have hp_ne1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hsum_add : ∑ a : ZMod p, ZMod.stdAddChar a = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ))
    intro h1
    have hinj := ZMod.injective_stdAddChar (N := p)
    have h01 : (1 : ZMod p) = 0 := hinj (by
      have := congrArg (fun φ : AddChar (ZMod p) ℂ => φ 1) h1
      simpa using this)
    have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp_ne1
    exact one_ne_zero h01
  have hfiber : ∀ a : ZMod p,
      ((Finset.univ.filter fun k : ZMod p => k ^ 2 = a).card : ℂ) = 1 + χ a := by
    intro a
    rw [chi_eq_legendreSym_of_prime hp2 hne hsq a]
    by_cases ha0 : a = 0
    · subst ha0
      have hset : (Finset.univ.filter fun k : ZMod p => k ^ 2 = (0 : ZMod p)) = {0} := by
        ext k; simp
      rw [hset, Finset.card_singleton, ZMod.val_zero]
      simp [legendreSym.at_zero]
    · have ha_cast : ((a.val : ℤ) : ZMod p) = a := by simp
      by_cases hsqa : IsSquare a
      · rcases hsqa with ⟨b, rfl⟩
        have hb0 : b ≠ 0 := fun h => ha0 (by simp [h])
        have hnb : b ≠ -b := by
          intro h
          have h2b : (2 : ZMod p) * b = 0 := by
            calc (2 : ZMod p) * b = b + b := by ring
              _ = b + (-b) := by conv_rhs => rw [← h]
              _ = 0 := add_neg_cancel b
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
            have hle := Nat.le_of_dvd (by decide) hdvd
            have hge := (Fact.out : p.Prime).two_le
            omega
          exact hb0 ((mul_eq_zero.mp h2b).resolve_left h2ne)
        have hset : (Finset.univ.filter fun k : ZMod p => k ^ 2 = b * b) = {b, -b} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hnb]
        have hleg : legendreSym p ((b * b).val : ℤ) = 1 :=
          (legendreSym.eq_one_iff p (by rwa [ha_cast])).mpr (by rw [ha_cast]; exact ⟨b, rfl⟩)
        rw [hleg]; norm_num
      · have hset : (Finset.univ.filter fun k : ZMod p => k ^ 2 = a) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hk
          exact hsqa ⟨k, by rw [← pow_two, hk]⟩
        rw [hset, Finset.card_empty]
        have hleg : legendreSym p (a.val : ℤ) = -1 :=
          (legendreSym.eq_neg_one_iff p).mpr (by rwa [ha_cast])
        rw [hleg]; norm_num
  calc gaussSum χ ZMod.stdAddChar
      = ∑ a : ZMod p, χ a * ZMod.stdAddChar a := rfl
    _ = ∑ a : ZMod p, (1 + χ a) * ZMod.stdAddChar a := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hsum_add, zero_add]
    _ = ∑ a : ZMod p, ((Finset.univ.filter fun k : ZMod p => k ^ 2 = a).card : ℂ) *
          ZMod.stdAddChar a := by
        refine Finset.sum_congr rfl fun a _ => by rw [hfiber a]
    _ = ∑ a : ZMod p, ∑ k ∈ Finset.univ.filter (fun k : ZMod p => k ^ 2 = a),
          ZMod.stdAddChar (k ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])]
        simp
    _ = ∑ k : ZMod p, ZMod.stdAddChar (k ^ 2) :=
        Finset.sum_fiberwise_of_maps_to (g := fun k : ZMod p => k ^ 2)
          (fun _ _ => Finset.mem_univ _) _

private lemma trace_dftW_eq_sq_sum {p : ℕ} [NeZero p] :
    (dftW p).trace = (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ k : ZMod p, ZMod.stdAddChar (k ^ 2) := by
  rw [dftW, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, dftV, Matrix.vandermonde_apply]
  refine Finset.sum_bij (fun (i : Fin p) _ => (i.val : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i1 _ i2 _ h
    apply Fin.ext
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt i1.isLt, ZMod.val_natCast_of_lt i2.isLt] at h1
    exact h1
  · intro b _
    exact ⟨⟨b.val, ZMod.val_lt b⟩, Finset.mem_univ _, ZMod.natCast_zmod_val b⟩
  · intro i _
    rw [← pow_mul, ← pow_two, zeta_pow]
    have hcast : ((i.val : ZMod p) ^ 2 : ZMod p) = (((i.val ^ 2 : ℕ) : ℤ) : ZMod p) := by
      push_cast; rfl
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    rfl

private lemma rootNumber_of_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : DirichletCharacter ℂ p} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (hsq : χ * χ = 1) :
    DirichletCharacter.rootNumber χ = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp0 : 0 < p := hp_prime.pos
  have hrn_sq : DirichletCharacter.rootNumber χ ^ 2 = 1 :=
    OMA.R_arxiv_2611_12152_R1.rootNumber_sq_eq_one hprim hsq
  have htr : (dftW p).trace =
      DirichletCharacter.rootNumber χ * Complex.I ^ (if χ.Even then 0 else 1) := by
    rw [trace_dftW_eq_sq_sum, ← gaussSum_eq_sq_sum_of_prime hp2 hne hsq]
    unfold DirichletCharacter.rootNumber
    rw [nat_cpow_half]
    have hsqrt_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp0))
    have hI_ne : Complex.I ^ (if χ.Even then 0 else 1) ≠ 0 := by
      split_ifs <;> simp [Complex.I_ne_zero]
    field_simp [hsqrt_ne, hI_ne]
  have hneg1 : χ (-1) = if p % 4 = 1 then 1 else -1 := by
    have h1 := chi_eq_legendreSym_of_prime hp2 hne hsq (-1 : ZMod p)
    have hleg : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1) :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four] at h1
    rw [h1]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1 | h3
    · rw [h1]; simp [ZMod.χ₄]
    · rw [h3]; simp [ZMod.χ₄]
  have heven_iff : χ.Even ↔ p % 4 = 1 := by
    unfold DirichletCharacter.Even
    rw [hneg1]
    split_ifs with h
    · simp [h]
    · constructor
      · intro heq; norm_num at heq
      · intro h'; exact absurd h' h
  obtain ⟨m, hm01, hm23, htr_m, hdet_m⟩ := schur_multiplicities hp_odd
  have hdet_v := det_dftW hp_odd
  have hdet_eq : (-1 : ℂ) ^ m 1 * Complex.I ^ m 2 * (-Complex.I) ^ m 3 =
      Complex.I ^ (p * (p - 1) / 2) := by
    rw [← hdet_m, hdet_v]
  rcases sq_eq_one_iff.mp hrn_sq with hrn1 | hrnm1
  · exact hrn1
  · exfalso
    rw [hrnm1] at htr
    rw [htr_m] at htr
    by_cases hmod1 : p % 4 = 1
    · have hev : χ.Even := heven_iff.mpr hmod1
      rw [if_pos hev] at htr
      simp only [pow_zero, mul_one] at htr
      have hre := congrArg Complex.re htr
      have him := congrArg Complex.im htr
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.natCast_im,
        Complex.neg_re, Complex.one_re, zero_mul, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im, one_mul, zero_add] at hre him
      have h23 : m 2 = m 3 := by
        have : (m 2 : ℝ) = (m 3 : ℝ) := by linarith
        exact Nat.cast_injective this
      have h01 : m 1 = m 0 + 1 := by
        have : (m 1 : ℝ) = (m 0 : ℝ) + 1 := by linarith
        exact_mod_cast this
      obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
      have hm1 : m 1 = k + 1 := by omega
      have hm2 : m 2 = k := by omega
      have hm3 : m 3 = k := by omega
      have hpow : p * (p - 1) / 2 = 2 * k * (4 * k + 1) := by
        rw [hk]
        have : (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * k * (4 * k + 1)) := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hm1, hm2, hm3, hpow] at hdet_eq
      have hLHS : (-1 : ℂ) ^ (k + 1) * Complex.I ^ k * (-Complex.I) ^ k = -((-1 : ℂ) ^ k) := by
        rw [mul_assoc, ← mul_pow, show Complex.I * (-Complex.I) = 1 by simp, one_pow, mul_one,
          pow_succ]
        ring
      have hRHS : Complex.I ^ (2 * k * (4 * k + 1)) = (-1 : ℂ) ^ k := by
        rw [show 2 * k * (4 * k + 1) = 2 * (k * (4 * k + 1)) by ring, pow_mul, Complex.I_sq,
          show k * (4 * k + 1) = 4 * k ^ 2 + k by ring, pow_add,
          show 4 * k ^ 2 = 2 * (2 * k ^ 2) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hLHS, hRHS] at hdet_eq
      have hne0 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h2eq : (2 : ℂ) * (-1 : ℂ) ^ k = 0 := by linear_combination -hdet_eq
      exact (mul_eq_zero.mp h2eq).elim (by norm_num) hne0
    · have hev : ¬ χ.Even := fun h => hmod1 (heven_iff.mp h)
      rw [if_neg hev] at htr
      simp only [pow_one] at htr
      have hre := congrArg Complex.re htr
      have him := congrArg Complex.im htr
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.natCast_im,
        Complex.neg_re, Complex.one_re, zero_mul, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im, one_mul, zero_add] at hre him
      have h01 : m 0 = m 1 := by
        have : (m 0 : ℝ) = (m 1 : ℝ) := by linarith
        exact Nat.cast_injective this
      have h23 : m 3 = m 2 + 1 := by
        have : (m 3 : ℝ) = (m 2 : ℝ) + 1 := by linarith
        exact_mod_cast this
      obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := by
        rcases hp_odd with ⟨j, rfl⟩
        exact ⟨j / 2, by omega⟩
      have hm1 : m 1 = k + 1 := by omega
      have hm2 : m 2 = k := by omega
      have hm3 : m 3 = k + 1 := by omega
      have hpow : p * (p - 1) / 2 = 4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3 := by
        rw [hk]
        have : (4 * k + 3) * (4 * k + 3 - 1) = 2 * (4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3) := by
          simp only [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; ring
        omega
      rw [hm1, hm2, hm3, hpow] at hdet_eq
      have hLHS : (-1 : ℂ) ^ (k + 1) * Complex.I ^ k * (-Complex.I) ^ (k + 1) =
          (-1 : ℂ) ^ (k + 1) * (-Complex.I) := by
        rw [pow_succ (-Complex.I) k, ← mul_assoc, mul_assoc ((-1 : ℂ) ^ (k + 1)),
          ← mul_pow, show Complex.I * (-Complex.I) = 1 by simp, one_pow, mul_one]
      have hRHS : Complex.I ^ (4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3) =
          (-1 : ℂ) ^ (k + 1) * Complex.I := by
        rw [pow_add, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul,
          pow_mul, Complex.I_sq, show Complex.I ^ 3 = -Complex.I by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring,
          pow_succ]
        ring
      rw [hLHS, hRHS] at hdet_eq
      have hne0 : (-1 : ℂ) ^ (k + 1) * Complex.I ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero
      have h2eq : (2 : ℂ) * ((-1 : ℂ) ^ (k + 1) * Complex.I) = 0 := by linear_combination -hdet_eq
      exact (mul_eq_zero.mp h2eq).elim (by norm_num) hne0

/-! ### Part 2: Explicit evaluation for conductors 4 and 8 -/

private lemma rootNumber_mod_four {χ : DirichletCharacter ℂ 4}
    (hne : χ ≠ 1) (hsq : χ * χ = 1) :
    DirichletCharacter.rootNumber χ = 1 ∧ χ.Odd ∧
      ∀ a : ℕ, Odd a → χ (a : ZMod 4) = if a % 4 = 1 then 1 else -1 := by
  have hχ0 : χ 0 = 0 := χ.map_zero' (by decide)
  have hχ1 : χ 1 = 1 := map_one χ
  have hχ2 : χ 2 = 0 := MulChar.map_nonunit χ (by decide)
  have hχ3 : χ 3 = -1 := by
    rcases OMA.R_arxiv_2611_12152_R1.chi_mul_self_values hsq 3 with h0 | h1 | hm1
    · exfalso; exact chi_ne_zero_of_isUnit hsq (by decide) h0
    · exfalso
      apply hne
      ext x
      rw [MulChar.one_apply x.isUnit]
      fin_cases x
      · exact hχ1
      · exact h1
    · exact hm1
  have hodd : χ.Odd := by
    unfold DirichletCharacter.Odd
    change χ (3 : ZMod 4) = -1
    exact hχ3
  have hneven : ¬ χ.Even := by
    unfold DirichletCharacter.Even
    rw [show (-1 : ZMod 4) = 3 by decide, hχ3]
    norm_num
  have hgs : gaussSum χ ZMod.stdAddChar = 2 * Complex.I := by
    unfold gaussSum
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hχ0, hχ1, hχ2, hχ3]
    have h1 : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) = Complex.I := by
      rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by rfl, ZMod.stdAddChar_coe]
      have : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (4 : ℕ) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    have h3 : (ZMod.stdAddChar (3 : ZMod 4) : ℂ) = -Complex.I := by
      rw [show (3 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe]
      have : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) / (4 : ℕ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [h1, h3]
    ring
  have hrn : DirichletCharacter.rootNumber χ = 1 := by
    unfold DirichletCharacter.rootNumber
    rw [if_neg hneven, pow_one, hgs, nat_cpow_half]
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Nat.cast_ofNat, hsqrt4]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    norm_num
  refine ⟨hrn, hodd, fun a ha => ?_⟩
  have hmod : a % 4 = 1 ∨ a % 4 = 3 := by rcases ha with ⟨k, rfl⟩; omega
  have hcast : (a : ZMod 4) = ((a % 4 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_mod]
  rw [hcast]
  rcases hmod with h1 | h3
  · rw [h1, if_pos rfl]; exact hχ1
  · rw [h3, if_neg (by omega)]; exact hχ3

private lemma rootNumber_mod_eight {χ : DirichletCharacter ℂ 8}
    (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) :
    DirichletCharacter.rootNumber χ = 1 ∧
      ∀ a : ℕ, Odd a →
        χ (a : ZMod 8) =
          (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℂ) else -1) *
            (if χ.Odd then (if a % 4 = 1 then (1 : ℂ) else -1) else 1) := by
  have hχ0 : χ 0 = 0 := χ.map_zero' (by decide)
  have hχ1 : χ 1 = 1 := map_one χ
  have hχ2 : χ 2 = 0 := MulChar.map_nonunit χ (by decide)
  have hχ4 : χ 4 = 0 := MulChar.map_nonunit χ (by decide)
  have hχ6 : χ 6 = 0 := MulChar.map_nonunit χ (by decide)
  have hval : ∀ u : ZMod 8, IsUnit u → χ u = 1 ∨ χ u = -1 := fun u hu => by
    rcases OMA.R_arxiv_2611_12152_R1.chi_mul_self_values hsq u with h0 | h1 | hm1
    · exact absurd h0 (chi_ne_zero_of_isUnit hsq hu)
    · exact Or.inl h1
    · exact Or.inr hm1
  have hχ5 : χ 5 = -1 := by
    rcases hval 5 (by decide) with h1 | hm1
    · exfalso
      have hfac : χ.FactorsThrough 4 := by
        rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (by decide : 4 ∣ 8)]
        intro x hx
        have hker : ZMod.unitsMap (by decide : 4 ∣ 8) x = 1 := hx
        have hx15 : (x : ZMod 8) = 1 ∨ (x : ZMod 8) = 5 := by
          fin_cases x
          · left; rfl
          · exfalso; revert hker; decide
          · right; rfl
          · exfalso; revert hker; decide
        apply Units.ext
        rw [Units.val_one]
        change χ (x : ZMod 8) = 1
        rcases hx15 with hx1 | hx5
        · rw [hx1, hχ1]
        · rw [hx5, h1]
      have hle : χ.conductor ≤ 4 := Nat.sInf_le (s := χ.conductorSet) hfac
      rw [hprim] at hle
      omega
    · exact hm1
  have hχ7_eq : χ 7 = -χ 3 := by
    have : (7 : ZMod 8) = 3 * 5 := by decide
    rw [this, map_mul, hχ5]; ring
  have hpi4 : Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hmpi4 : Complex.exp ((-Real.pi / 4 : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (-Real.pi / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hs1 : (ZMod.stdAddChar (1 : ZMod 8) : ℂ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (1 : ZMod 8) = ((1 : ℤ) : ZMod 8) by rfl, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (8 : ℕ) = (Real.pi / 4 : ℂ) * Complex.I by
      push_cast; ring, hpi4]
  have hs7 : (ZMod.stdAddChar (7 : ZMod 8) : ℂ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (7 : ZMod 8) = ((-1 : ℤ) : ZMod 8) by decide, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) / (8 : ℕ) = (-Real.pi / 4 : ℂ) * Complex.I by
      push_cast; ring, hmpi4]
  have hs3 : (ZMod.stdAddChar (3 : ZMod 8) : ℂ) =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (3 : ZMod 8) = ((3 : ℤ) : ZMod 8) by rfl, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (3 : ℤ) / (8 : ℕ) =
        (Real.pi / 2 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, hpi4]
    ring_nf; simp [Complex.I_sq]; ring
  have hs5 : (ZMod.stdAddChar (5 : ZMod 8) : ℂ) =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (5 : ZMod 8) = ((-3 : ℤ) : ZMod 8) by decide, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-3 : ℤ) / (8 : ℕ) =
        -((Real.pi / 2 : ℂ) * Complex.I) + (-Real.pi / 4 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, hmpi4]
    ring_nf; simp [Complex.I_sq]; ring
  have hsqrt8 : (Real.sqrt (8 : ℝ) : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Complex.ofReal_mul]
    norm_num
  have hgs_expand : gaussSum χ ZMod.stdAddChar =
      ZMod.stdAddChar (1 : ZMod 8) + χ 3 * ZMod.stdAddChar (3 : ZMod 8) -
        ZMod.stdAddChar (5 : ZMod 8) + χ 7 * ZMod.stdAddChar (7 : ZMod 8) := by
    unfold gaussSum
    rw [show (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hχ0, hχ1, hχ2, hχ4, hχ5, hχ6]
    ring
  rcases hval 3 (by decide) with hχ3 | hχ3
  · have hχ7 : χ 7 = -1 := by rw [hχ7_eq, hχ3]
    have hodd : χ.Odd := by
      unfold DirichletCharacter.Odd; rw [show (-1 : ZMod 8) = 7 by decide, hχ7]
    have hneven : ¬ χ.Even := by
      unfold DirichletCharacter.Even; rw [show (-1 : ZMod 8) = 7 by decide, hχ7]; norm_num
    have hgs : gaussSum χ ZMod.stdAddChar = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by
      rw [hgs_expand, hχ3, hχ7, hs1, hs3, hs5, hs7]; push_cast; ring
    have hrn : DirichletCharacter.rootNumber χ = 1 := by
      unfold DirichletCharacter.rootNumber
      rw [if_neg hneven, pow_one, hgs, nat_cpow_half]
      simp only [Nat.cast_ofNat, hsqrt8]
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      field_simp [hs2, Complex.I_ne_zero]
    refine ⟨hrn, fun a ha => ?_⟩
    rw [if_pos hodd]
    have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      rcases ha with ⟨k, rfl⟩; omega
    rw [show (a : ZMod 8) = ((a % 8 : ℕ) : ZMod 8) by rw [← ZMod.natCast_mod]]
    rcases hmod with h1 | h3 | h5 | h7
    · rw [h1, show a % 4 = 1 by omega]; simp [hχ1]
    · rw [h3, show a % 4 = 3 by omega]; simp [hχ3]
    · rw [h5, show a % 4 = 1 by omega]; simp [hχ5]
    · rw [h7, show a % 4 = 3 by omega]; simp [hχ7]
  · have hχ7 : χ 7 = 1 := by rw [hχ7_eq, hχ3]; ring
    have heven : χ.Even := by
      unfold DirichletCharacter.Even; rw [show (-1 : ZMod 8) = 7 by decide, hχ7]
    have hnodd : ¬ χ.Odd := by
      unfold DirichletCharacter.Odd; rw [show (-1 : ZMod 8) = 7 by decide, hχ7]; norm_num
    have hgs : gaussSum χ ZMod.stdAddChar = 2 * (Real.sqrt 2 : ℂ) := by
      rw [hgs_expand, hχ3, hχ7, hs1, hs3, hs5, hs7]; push_cast; ring
    have hrn : DirichletCharacter.rootNumber χ = 1 := by
      unfold DirichletCharacter.rootNumber
      rw [if_pos heven, pow_zero, div_one, hgs, nat_cpow_half]
      simp only [Nat.cast_ofNat, hsqrt8]
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      field_simp [hs2]
    refine ⟨hrn, fun a ha => ?_⟩
    rw [if_neg hnodd, mul_one]
    have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      rcases ha with ⟨k, rfl⟩; omega
    rw [show (a : ZMod 8) = ((a % 8 : ℕ) : ZMod 8) by rw [← ZMod.natCast_mod]]
    rcases hmod with h1 | h3 | h5 | h7
    · rw [h1]; simp [hχ1]
    · rw [h3]; simp [hχ3]
    · rw [h5]; simp [hχ5]
    · rw [h7]; simp [hχ7]

/-! ### Part 3: Prime-power classification of primitive quadratic characters -/

private lemma pow_prime_mod_succ {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {a : ℕ}
    (ha : a ≡ 1 [MOD p ^ m]) : a ^ p ≡ 1 [MOD p ^ (m + 1)] := by
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have hp2 : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
    have h1' : 1 % p ^ m = 1 := Nat.mod_eq_of_lt hp2
    have h0' : 0 % p ^ m = 0 := Nat.zero_mod _
    change 0 % p ^ m = 1 % p ^ m at ha
    omega
  obtain ⟨t, ht⟩ : p ^ m ∣ (a - 1) := (Nat.modEq_iff_dvd' ha1).mp ha.symm
  have ha_eq : a = 1 + t * p ^ m := by
    rw [mul_comm] at ht
    omega
  rw [ha_eq, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [add_pow]
  have hsum : ∑ i ∈ Finset.range (p + 1), (1 : ZMod (p ^ (m + 1))) ^ i *
      ((t : ZMod (p ^ (m + 1))) * (p : ZMod (p ^ (m + 1))) ^ m) ^ (p - i) *
      (p.choose i : ZMod (p ^ (m + 1))) = 1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hilt : i < p := by omega
      by_cases h1 : p - i = 1
      · have hi_eq : i = p - 1 := by omega
        subst hi_eq
        rw [h1, pow_one, ← Nat.choose_symm (by omega : p - 1 ≤ p),
          show p - (p - 1) = 1 by omega, Nat.choose_one_right]
        have hzero : ((p : ZMod (p ^ (m + 1))) ^ m) * (p : ZMod (p ^ (m + 1))) = 0 := by
          rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
        calc (1 : ZMod (p ^ (m + 1))) ^ (p - 1) *
              ((t : ZMod (p ^ (m + 1))) * (p : ZMod (p ^ (m + 1))) ^ m) *
              (p : ZMod (p ^ (m + 1)))
            = (t : ZMod (p ^ (m + 1))) *
              ((p : ZMod (p ^ (m + 1))) ^ m * (p : ZMod (p ^ (m + 1)))) := by ring
          _ = 0 := by rw [hzero, mul_zero]
      · have hge2 : 2 ≤ p - i := by omega
        have hpow0 : ((p : ZMod (p ^ (m + 1))) ^ m) ^ (p - i) = 0 := by
          rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact Nat.pow_dvd_pow p (by nlinarith)
        rw [mul_pow, hpow0, mul_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) h
  simpa using hsum

private lemma pow_prime_tower {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {a : ℕ}
    (ha : a ≡ 1 [MOD p]) : a ^ (p ^ (k - 1)) ≡ 1 [MOD p ^ k] := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using ha
    | succ m' =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [show a ^ p ^ (m' + 1) = (a ^ p ^ m') ^ p by rw [pow_succ, pow_mul]]
      exact pow_prime_mod_succ hp (by omega) hprev

private lemma odd_prime_pow_primitive_eq_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    [NeZero (p ^ k)] {χ : DirichletCharacter ℂ (p ^ k)}
    (hprim : χ.IsPrimitive) (hsq : χ * χ = 1) : k = 1 := by
  by_contra hk1
  have hk2 : 2 ≤ k := by omega
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hfac : χ.FactorsThrough p := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd]
    intro x hx
    have hker : ZMod.unitsMap hdvd x = 1 := hx
    have hx_mod : (x : ZMod (p ^ k)).val ≡ 1 [MOD p] := by
      have hcast : ((x : ZMod (p ^ k)).val : ZMod p) = 1 := by
        have hval := congrArg Units.val hker
        simpa [ZMod.unitsMap_val] using hval
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hcast
    have hpow := pow_prime_tower hp hk hx_mod
    have hpow_zmod : (x : ZMod (p ^ k)) ^ (p ^ (k - 1)) = 1 := by
      have h1 : (((x : ZMod (p ^ k)).val ^ (p ^ (k - 1)) : ℕ) : ZMod (p ^ k)) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
      simpa [Nat.cast_pow] using h1
    have hodd : Odd (p ^ (k - 1)) := (hp.odd_of_ne_two hp2).pow
    rcases hodd with ⟨m, hm⟩
    have hχ_sq : χ (x : ZMod (p ^ k)) ^ 2 = 1 := by
      have h1 := congrArg (fun φ => φ (x : ZMod (p ^ k))) hsq
      rw [MulChar.mul_apply, MulChar.one_apply x.isUnit, ← pow_two] at h1
      exact h1
    have hχ_pow : χ (x : ZMod (p ^ k)) ^ (p ^ (k - 1)) = 1 := by
      rw [← map_pow, hpow_zmod, map_one]
    rw [hm, pow_add, pow_mul, hχ_sq, one_pow, one_mul, pow_one] at hχ_pow
    apply Units.ext
    rw [Units.val_one]
    exact hχ_pow
  have hle : χ.conductor ≤ p := Nat.sInf_le (s := χ.conductorSet) hfac
  rw [hprim] at hle
  have hlt : p < p ^ k := lt_self_pow₀ hp.one_lt (by omega)
  omega

private lemma exists_sq_mod_two_pow {m : ℕ} (hm : 3 ≤ m) {a : ℕ} (ha : a ≡ 1 [MOD 8]) :
    ∃ y : ℕ, y ^ 2 ≡ a [MOD 2 ^ m] := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      exact ⟨1, by simpa using ha.symm⟩
    · obtain ⟨y, hy⟩ := ih (by omega)
      have hy_odd : Odd y := by
        have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have h1 : y ^ 2 ≡ a [MOD 2] := hy.of_dvd h2
        have ha2 : a ≡ 1 [MOD 2] := ha.of_dvd (by decide)
        have hsq1 : y ^ 2 ≡ 1 [MOD 2] := h1.trans ha2
        rcases Nat.even_or_odd y with ⟨r, rfl⟩ | h
        · exfalso
          change (r + r) ^ 2 % 2 = 1 % 2 at hsq1
          have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
          rw [this, Nat.mul_mod_right] at hsq1
          norm_num at hsq1
        · exact h
      by_cases hcase : y ^ 2 ≡ a [MOD 2 ^ (k + 1)]
      · exact ⟨y, hcase⟩
      · refine ⟨y + 2 ^ (k - 1), ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff] at hy hcase ⊢
        have hdvd_diff : (((2 ^ k : ℕ) : ℤ)) ∣ ((y : ℤ) ^ 2 - (a : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr (by simpa using hy)
        rcases hdvd_diff with ⟨t, ht⟩
        have ht' : (y : ℤ) ^ 2 - (a : ℤ) = (2 ^ k : ℤ) * t := by simpa using ht
        have ht_odd : ¬ (2 : ℤ) ∣ t := by
          intro h2t
          rcases h2t with ⟨s, rfl⟩
          apply hcase
          have hdvd2 : (((2 ^ (k + 1) : ℕ) : ℤ)) ∣ ((y : ℤ) ^ 2 - (a : ℤ)) :=
            ⟨s, by push_cast; rw [ht', pow_succ]; ring⟩
          have hz : (((y : ℤ) ^ 2 - (a : ℤ) : ℤ) : ZMod (2 ^ (k + 1))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
          push_cast at hz
          exact sub_eq_zero.mp (by simpa using hz)
        have h2k_dvd : (((2 ^ (k + 1) : ℕ) : ℤ)) ∣ (((y + 2 ^ (k - 1) : ℕ) : ℤ) ^ 2 - (a : ℤ)) := by
          rcases hy_odd with ⟨u, rfl⟩
          have h2km2 : (2 ^ (k + 1) : ℤ) ∣ (2 ^ (k - 1) : ℤ) ^ 2 := by
            rw [← pow_mul]
            exact pow_dvd_pow 2 (by omega)
          rcases h2km2 with ⟨w, hw⟩
          have hexp : (((2 * u + 1 + 2 ^ (k - 1) : ℕ) : ℤ) ^ 2 - (a : ℤ)) =
              ((2 * u + 1 : ℕ) : ℤ) ^ 2 - (a : ℤ) +
                2 * ((2 * u + 1 : ℕ) : ℤ) * (2 ^ (k - 1) : ℤ) + (2 ^ (k - 1) : ℤ) ^ 2 := by
            push_cast; ring
          rw [hexp, ht', hw]
          have hpow_eq : (2 : ℤ) * (2 ^ (k - 1) : ℤ) = (2 ^ k : ℤ) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          have hcomb : (2 ^ k : ℤ) * t + 2 * ((2 * u + 1 : ℕ) : ℤ) * (2 ^ (k - 1) : ℤ) =
              (2 ^ k : ℤ) * (t + 2 * (u : ℤ) + 1) := by
            push_cast
            calc (2 ^ k : ℤ) * t + 2 * (2 * (u : ℤ) + 1) * (2 ^ (k - 1) : ℤ)
                = (2 ^ k : ℤ) * t + (2 * (2 ^ (k - 1) : ℤ)) * (2 * (u : ℤ) + 1) := by ring
              _ = (2 ^ k : ℤ) * t + (2 ^ k : ℤ) * (2 * (u : ℤ) + 1) := by rw [hpow_eq]
              _ = (2 ^ k : ℤ) * (t + 2 * (u : ℤ) + 1) := by ring
          rw [hcomb]
          have heven_sum : (2 : ℤ) ∣ (t + 2 * (u : ℤ) + 1) := by
            rcases Int.even_or_odd t with ⟨v, hv⟩ | ⟨v, hv⟩
            · exfalso; exact ht_odd ⟨v, by omega⟩
            · exact ⟨v + u + 1, by omega⟩
          rcases heven_sum with ⟨z, hz⟩
          refine ⟨z + w, ?_⟩
          push_cast
          rw [hz, pow_succ]
          ring
        have hz : ((((y + 2 ^ (k - 1) : ℕ) : ℤ) ^ 2 - (a : ℤ) : ℤ) : ZMod (2 ^ (k + 1))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2k_dvd
        push_cast at hz
        exact sub_eq_zero.mp (by simpa using hz)

private lemma two_pow_primitive_le_three {k : ℕ} [NeZero (2 ^ k)]
    {χ : DirichletCharacter ℂ (2 ^ k)} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (hsq : χ * χ = 1) :
    k = 2 ∨ k = 3 := by
  have hge3 : 3 ≤ 2 ^ k := OMA.R_arxiv_2611_12152_R1.three_le_of_nontrivial hne
  have hk2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k <;> omega
  by_contra hnot
  have hk4 : 4 ≤ k := by omega
  have hdvd : 8 ∣ 2 ^ k := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hfac : χ.FactorsThrough 8 := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd]
    intro x hx
    have hker : ZMod.unitsMap hdvd x = 1 := hx
    have hx_mod : (x : ZMod (2 ^ k)).val ≡ 1 [MOD 8] := by
      have hcast : ((x : ZMod (2 ^ k)).val : ZMod 8) = 1 := by
        have hval := congrArg Units.val hker
        simpa [ZMod.unitsMap_val] using hval
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hcast
    obtain ⟨y, hy⟩ := exists_sq_mod_two_pow (by omega : 3 ≤ k) hx_mod
    have hy_zmod : ((y : ZMod (2 ^ k))) ^ 2 = (x : ZMod (2 ^ k)) := by
      have h1 : (((y ^ 2 : ℕ) : ZMod (2 ^ k))) = ((x : ZMod (2 ^ k)).val : ZMod (2 ^ k)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
      simpa [Nat.cast_pow] using h1
    have hχ_sq : χ (y : ZMod (2 ^ k)) ^ 2 = 1 := by
      have hyu : IsUnit (y : ZMod (2 ^ k)) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨(y : ZMod (2 ^ k)) * ((x⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)), ?_⟩
        calc (y : ZMod (2 ^ k)) * ((y : ZMod (2 ^ k)) * ((x⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)))
            = (y : ZMod (2 ^ k)) ^ 2 * ((x⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) := by ring
          _ = (x : ZMod (2 ^ k)) * ((x⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) := by rw [hy_zmod]
          _ = 1 := Units.mul_inv x
      have h1 := congrArg (fun φ => φ (y : ZMod (2 ^ k))) hsq
      rw [MulChar.mul_apply, MulChar.one_apply hyu, ← pow_two] at h1
      exact h1
    have hχx : χ (x : ZMod (2 ^ k)) = 1 := by
      rw [← hy_zmod, map_pow, hχ_sq]
    apply Units.ext
    rw [Units.val_one]
    exact hχx
  have hle : χ.conductor ≤ 8 := Nat.sInf_le (s := χ.conductorSet) hfac
  rw [hprim] at hle
  have hlt : 8 < 2 ^ k := by
    calc 8 = 2 ^ 3 := by decide
      _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-! ### Part 4: CRT Factorization, Gauss Sum Multiplicativity, and Reciprocity Sign -/

private noncomputable def crtUnitsEquiv {M K : ℕ} (hcop : M.Coprime K) :
    (ZMod (M * K))ˣ ≃* (ZMod M)ˣ × (ZMod K)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

private noncomputable def crtFactorLeft {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) : DirichletCharacter ℂ M :=
  MulChar.ofUnitHom (χ.toUnitHom.comp
    ((crtUnitsEquiv hcop).symm.toMonoidHom.comp (MonoidHom.inl (ZMod M)ˣ (ZMod K)ˣ)))

private noncomputable def crtFactorRight {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) : DirichletCharacter ℂ K :=
  MulChar.ofUnitHom (χ.toUnitHom.comp
    ((crtUnitsEquiv hcop).symm.toMonoidHom.comp (MonoidHom.inr (ZMod M)ˣ (ZMod K)ˣ)))

private lemma crtUnitsEquiv_fst {M K : ℕ} (hcop : M.Coprime K) (x : (ZMod (M * K))ˣ) :
    (crtUnitsEquiv hcop x).1 = ZMod.unitsMap (dvd_mul_right M K) x := by
  apply Units.ext
  simp [crtUnitsEquiv, MulEquiv.prodUnits, ZMod.chineseRemainder, ZMod.unitsMap_val]

private lemma crtUnitsEquiv_snd {M K : ℕ} (hcop : M.Coprime K) (x : (ZMod (M * K))ˣ) :
    (crtUnitsEquiv hcop x).2 = ZMod.unitsMap (dvd_mul_left K M) x := by
  apply Units.ext
  simp [crtUnitsEquiv, MulEquiv.prodUnits, ZMod.chineseRemainder, ZMod.unitsMap_val]

private lemma crtFactorLeft_apply_unit {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) (u : (ZMod M)ˣ) :
    crtFactorLeft hcop χ (u : ZMod M) = χ ((crtUnitsEquiv hcop).symm (u, 1) : ZMod (M * K)) := by
  simp [crtFactorLeft]

private lemma crtFactorRight_apply_unit {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) (v : (ZMod K)ˣ) :
    crtFactorRight hcop χ (v : ZMod K) = χ ((crtUnitsEquiv hcop).symm (1, v) : ZMod (M * K)) := by
  simp [crtFactorRight]

private lemma crtFactor_mul {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) :
    χ = (crtFactorLeft hcop χ).changeLevel (dvd_mul_right M K) *
        (crtFactorRight hcop χ).changeLevel (dvd_mul_left K M) := by
  ext u
  have hsplit : u = (crtUnitsEquiv hcop).symm (ZMod.unitsMap (dvd_mul_right M K) u, 1) *
      (crtUnitsEquiv hcop).symm (1, ZMod.unitsMap (dvd_mul_left K M) u) := by
    rw [← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, one_mul]
    rw [← crtUnitsEquiv_fst hcop u, ← crtUnitsEquiv_snd hcop u, Prod.mk.eta,
      (crtUnitsEquiv hcop).symm_apply_apply]
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hu1 : (ZMod.cast (u : ZMod (M * K)) : ZMod M) =
      ((ZMod.unitsMap (dvd_mul_right M K) u : (ZMod M)ˣ) : ZMod M) := by
    simp [ZMod.unitsMap_val]
  have hu2 : (ZMod.cast (u : ZMod (M * K)) : ZMod K) =
      ((ZMod.unitsMap (dvd_mul_left K M) u : (ZMod K)ˣ) : ZMod K) := by
    simp [ZMod.unitsMap_val]
  rw [hu1, hu2, crtFactorLeft_apply_unit, crtFactorRight_apply_unit]
  conv_lhs => rw [hsplit]
  rw [Units.val_mul, map_mul]

private lemma crtFactor_apply_prod {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) (x : ZMod (M * K)) :
    χ x = crtFactorLeft hcop χ (ZMod.cast x) * crtFactorRight hcop χ (ZMod.cast x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    conv_lhs => rw [crtFactor_mul hcop χ]
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      DirichletCharacter.changeLevel_eq_cast_of_dvd]
  · have hnot : ¬ IsUnit (ZMod.cast x : ZMod M) ∨ ¬ IsUnit (ZMod.cast x : ZMod K) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
      let u : (ZMod (M * K))ˣ := (crtUnitsEquiv hcop).symm (u1, u2)
      have hux : (u : ZMod (M * K)) = x := by
        apply (ZMod.chineseRemainder hcop).injective
        ext
        · have h1 := congrArg Units.val (crtUnitsEquiv_fst hcop u)
          simp only [u, (crtUnitsEquiv hcop).apply_symm_apply] at h1
          simpa [ZMod.chineseRemainder, ZMod.unitsMap_val] using h1.symm.trans hu1
        · have h2 := congrArg Units.val (crtUnitsEquiv_snd hcop u)
          simp only [u, (crtUnitsEquiv hcop).apply_symm_apply] at h2
          simpa [ZMod.chineseRemainder, ZMod.unitsMap_val] using h2.symm.trans hu2
      exact hx ⟨u, hux⟩
    rw [MulChar.map_nonunit _ hx]
    rcases hnot with h1 | h2
    · rw [MulChar.map_nonunit _ h1, zero_mul]
    · rw [MulChar.map_nonunit _ h2, mul_zero]

private lemma crtFactor_sq_one {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) {χ : DirichletCharacter ℂ (M * K)} (hsq : χ * χ = 1) :
    crtFactorLeft hcop χ * crtFactorLeft hcop χ = 1 ∧
      crtFactorRight hcop χ * crtFactorRight hcop χ = 1 := by
  constructor
  · ext u
    let w : (ZMod (M * K))ˣ := (crtUnitsEquiv hcop).symm (u, 1)
    have h1 := congrArg (fun φ => φ (w : ZMod (M * K))) hsq
    rw [MulChar.mul_apply, MulChar.one_apply w.isUnit] at h1
    rw [MulChar.mul_apply, MulChar.one_apply u.isUnit, crtFactorLeft_apply_unit]
    exact h1
  · ext v
    let w : (ZMod (M * K))ˣ := (crtUnitsEquiv hcop).symm (1, v)
    have h1 := congrArg (fun φ => φ (w : ZMod (M * K))) hsq
    rw [MulChar.mul_apply, MulChar.one_apply w.isUnit] at h1
    rw [MulChar.mul_apply, MulChar.one_apply v.isUnit, crtFactorRight_apply_unit]
    exact h1

private lemma crtFactor_isPrimitive {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) {χ : DirichletCharacter ℂ (M * K)} (hprim : χ.IsPrimitive) :
    (crtFactorLeft hcop χ).IsPrimitive ∧ (crtFactorRight hcop χ).IsPrimitive := by
  have : NeZero (M * K) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne K)⟩
  constructor
  · set χ₁ := crtFactorLeft hcop χ
    set χ₂ := crtFactorRight hcop χ
    set d := χ₁.conductor
    have hfac1 : χ₁.FactorsThrough d := DirichletCharacter.conductor_mem_conductorSet χ₁
    have hdvd1 : d ∣ M := hfac1.dvd
    have hle1 : d ≤ M := Nat.le_of_dvd (NeZero.pos M) hdvd1
    have hfac_prod : χ.FactorsThrough (d * K) := by
      have hdvd_prod : d * K ∣ M * K := Nat.mul_dvd_mul_right hdvd1 K
      rcases hfac1 with ⟨hd1, ψ₁, hψ₁⟩
      refine ⟨hdvd_prod,
        ψ₁.changeLevel (dvd_mul_right d K) *
        χ₂.changeLevel (dvd_mul_left K d), ?_⟩
      rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
      rw [crtFactor_mul hcop χ]
      congr 1
      have hψ₁' : crtFactorLeft hcop χ = (DirichletCharacter.changeLevel hd1) ψ₁ := hψ₁
      rw [hψ₁', ← DirichletCharacter.changeLevel_trans]
    have hle_prod : M * K ≤ d * K := by
      have hcond : χ.conductor ≤ d * K := Nat.sInf_le (s := χ.conductorSet) hfac_prod
      rwa [hprim] at hcond
    have hge1 : M ≤ d := Nat.le_of_mul_le_mul_right hle_prod (NeZero.pos K)
    exact le_antisymm hle1 hge1
  · set χ₁ := crtFactorLeft hcop χ
    set χ₂ := crtFactorRight hcop χ
    set d := χ₂.conductor
    have hfac2 : χ₂.FactorsThrough d := DirichletCharacter.conductor_mem_conductorSet χ₂
    have hdvd2 : d ∣ K := hfac2.dvd
    have hle2 : d ≤ K := Nat.le_of_dvd (NeZero.pos K) hdvd2
    have hfac_prod : χ.FactorsThrough (M * d) := by
      have hdvd_prod : M * d ∣ M * K := Nat.mul_dvd_mul_left M hdvd2
      rcases hfac2 with ⟨hd2, ψ₂, hψ₂⟩
      refine ⟨hdvd_prod,
        χ₁.changeLevel (dvd_mul_right M d) *
        ψ₂.changeLevel (dvd_mul_left d M), ?_⟩
      rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
      rw [crtFactor_mul hcop χ]
      congr 1
      have hψ₂' : crtFactorRight hcop χ = (DirichletCharacter.changeLevel hd2) ψ₂ := hψ₂
      rw [hψ₂', ← DirichletCharacter.changeLevel_trans]
    have hle_prod : M * K ≤ M * d := by
      have hcond : χ.conductor ≤ M * d := Nat.sInf_le (s := χ.conductorSet) hfac_prod
      rwa [hprim] at hcond
    have hge2 : K ≤ d := Nat.le_of_mul_le_mul_left hle_prod (NeZero.pos M)
    exact le_antisymm hle2 hge2

private lemma gaussSum_crt_mul {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) :
    gaussSum χ ZMod.stdAddChar =
      crtFactorLeft hcop χ (K : ZMod M) * crtFactorRight hcop χ (M : ZMod K) *
        gaussSum (crtFactorLeft hcop χ) ZMod.stdAddChar *
        gaussSum (crtFactorRight hcop χ) ZMod.stdAddChar := by
  have : NeZero (M * K) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne K)⟩
  set χ₁ := crtFactorLeft hcop χ
  set χ₂ := crtFactorRight hcop χ
  let φ : ZMod M × ZMod K → ZMod (M * K) := fun ab =>
    (K : ZMod (M * K)) * (ab.1.val : ZMod (M * K)) +
    (M : ZMod (M * K)) * (ab.2.val : ZMod (M * K))
  have hcastM : ∀ ab : ZMod M × ZMod K, (ZMod.cast (φ ab) : ZMod M) = (K : ZMod M) * ab.1 := by
    intro ⟨a, b⟩
    change (ZMod.castHom (dvd_mul_right M K) (ZMod M)) (φ (a, b)) = (K : ZMod M) * a
    simp only [φ, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hcastK : ∀ ab : ZMod M × ZMod K, (ZMod.cast (φ ab) : ZMod K) = (M : ZMod K) * ab.2 := by
    intro ⟨a, b⟩
    change (ZMod.castHom (dvd_mul_left K M) (ZMod K)) (φ (a, b)) = (M : ZMod K) * b
    simp only [φ, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hφ_inj : Function.Injective φ := by
    intro p1 p2 h
    have hM := congrArg (ZMod.cast (R := ZMod M)) h
    have hK := congrArg (ZMod.cast (R := ZMod K)) h
    rw [hcastM, hcastM] at hM
    rw [hcastK, hcastK] at hK
    have huK : IsUnit (K : ZMod M) := (ZMod.isUnit_iff_coprime K M).mpr hcop.symm
    have huM : IsUnit (M : ZMod K) := (ZMod.isUnit_iff_coprime M K).mpr hcop
    exact Prod.ext (huK.mul_left_cancel hM) (huM.mul_left_cancel hK)
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    simp [ZMod.card]
  have hstd : ∀ ab : ZMod M × ZMod K,
      ZMod.stdAddChar (φ ab) = ZMod.stdAddChar ab.1 * ZMod.stdAddChar ab.2 := by
    intro ⟨a, b⟩
    have hφ_coe : φ (a, b) = (((K * a.val + M * b.val : ℕ) : ℤ) : ZMod (M * K)) := by
      simp [φ]
    rw [hφ_coe, ZMod.stdAddChar_coe]
    have ha_coe : a = ((a.val : ℤ) : ZMod M) := by simp
    have hb_coe : b = ((b.val : ℤ) : ZMod K) := by simp
    conv_rhs => rw [ha_coe, hb_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    rw [← Complex.exp_add]
    congr 1
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    push_cast
    field_simp [hM0, hK0]
  unfold gaussSum
  rw [← Equiv.sum_comp (Equiv.ofBijective φ hφ_bij)]
  simp only [Equiv.ofBijective_apply]
  have hterm : ∀ ab : ZMod M × ZMod K,
      χ (φ ab) * ZMod.stdAddChar (φ ab) =
      (χ₁ (K : ZMod M) * χ₂ (M : ZMod K)) *
        ((χ₁ ab.1 * ZMod.stdAddChar ab.1) * (χ₂ ab.2 * ZMod.stdAddChar ab.2)) := by
    intro ab
    rw [crtFactor_apply_prod hcop χ (φ ab), hcastM ab, hcastK ab, map_mul, map_mul, hstd ab]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma odd_iff_not_even {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.Odd ↔ ¬ χ.Even := by
  have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  rcases χ.even_or_odd with he | ho
  · constructor
    · intro ho'; exact absurd (he.symm.trans ho') h1m1
    · intro hne; exact absurd he hne
  · constructor
    · intro _ he'; exact absurd (he'.symm.trans ho) h1m1
    · intro _; exact ho

private lemma odd_crt_iff {M K : ℕ} [NeZero M] [NeZero K]
    (hcop : M.Coprime K) (χ : DirichletCharacter ℂ (M * K)) :
    χ.Odd ↔ Xor (crtFactorLeft hcop χ).Odd (crtFactorRight hcop χ).Odd := by
  have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  have h1 := crtFactor_apply_prod hcop χ (-1 : ZMod (M * K))
  have hm1M : (ZMod.cast (-1 : ZMod (M * K)) : ZMod M) = (-1 : ZMod M) := by
    change (ZMod.castHom (dvd_mul_right M K) (ZMod M)) (-1) = -1
    rw [map_neg, map_one]
  have hm1K : (ZMod.cast (-1 : ZMod (M * K)) : ZMod K) = (-1 : ZMod K) := by
    change (ZMod.castHom (dvd_mul_left K M) (ZMod K)) (-1) = -1
    rw [map_neg, map_one]
  rw [hm1M, hm1K] at h1
  rcases (crtFactorLeft hcop χ).even_or_odd with he1 | ho1 <;>
  rcases (crtFactorRight hcop χ).even_or_odd with he2 | ho2
  · have he : χ.Even := by unfold DirichletCharacter.Even; rw [h1, he1, he2, one_mul]
    have hno : ¬ χ.Odd := fun ho => h1m1 (he.symm.trans ho)
    have hno1 : ¬ (crtFactorLeft hcop χ).Odd := fun ho => h1m1 (he1.symm.trans ho)
    have hno2 : ¬ (crtFactorRight hcop χ).Odd := fun ho => h1m1 (he2.symm.trans ho)
    simp [Xor, hno, hno1, hno2]
  · have ho : χ.Odd := by unfold DirichletCharacter.Odd; rw [h1, he1, ho2, one_mul]
    have hno1 : ¬ (crtFactorLeft hcop χ).Odd := fun h => h1m1 (he1.symm.trans h)
    simp [Xor, ho, ho2, hno1]
  · have ho : χ.Odd := by unfold DirichletCharacter.Odd; rw [h1, ho1, he2, mul_one]
    have hno2 : ¬ (crtFactorRight hcop χ).Odd := fun h => h1m1 (he2.symm.trans h)
    simp [Xor, ho, ho1, hno2]
  · have he : χ.Even := by unfold DirichletCharacter.Even; rw [h1, ho1, ho2]; ring
    have hno : ¬ χ.Odd := fun ho => h1m1 (he.symm.trans ho)
    simp [Xor, hno, ho1, ho2]

/-! ### Part 4b: Reciprocity sign for coprime primitive quadratic characters -/

private lemma reciprocity_prime_pair {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    {χ₁ : DirichletCharacter ℂ p} {χ₂ : DirichletCharacter ℂ q}
    (hne1 : χ₁ ≠ 1) (hsq1 : χ₁ * χ₁ = 1) (hne2 : χ₂ ≠ 1) (hsq2 : χ₂ * χ₂ = 1) :
    χ₁ (q : ZMod p) * χ₂ (p : ZMod q) = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  rw [chi_eq_legendreSym_of_prime hp2 hne1 hsq1 (q : ZMod p),
    chi_eq_legendreSym_of_prime hq2 hne2 hsq2 (p : ZMod q)]
  have hleg1 : legendreSym p ((q : ZMod p).val : ℤ) = legendreSym p (q : ℤ) :=
    legendreSym_congr (by simp)
  have hleg2 : legendreSym q ((p : ZMod q).val : ℤ) = legendreSym q (p : ℤ) :=
    legendreSym_congr (by simp)
  rw [hleg1, hleg2]
  have hodd1 : χ₁.Odd ↔ p % 4 = 3 := by
    unfold DirichletCharacter.Odd
    rw [chi_eq_legendreSym_of_prime hp2 hne1 hsq1 (-1 : ZMod p)]
    have hleg : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1) :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1 | h3
    · rw [h1]; simp [ZMod.χ₄]; norm_num
    · rw [h3]; simp [ZMod.χ₄]
  have hodd2 : χ₂.Odd ↔ q % 4 = 3 := by
    unfold DirichletCharacter.Odd
    rw [chi_eq_legendreSym_of_prime hq2 hne2 hsq2 (-1 : ZMod q)]
    have hleg : legendreSym q ((-1 : ZMod q).val : ℤ) = legendreSym q (-1) :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_neg_one hq2, ZMod.χ₄_nat_mod_four]
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1 | h3
    · rw [h1]; simp [ZMod.χ₄]; norm_num
    · rw [h3]; simp [ZMod.χ₄]
  rw [hodd1, hodd2]
  have hqr := legendreSym.quadratic_reciprocity' hp2 hq2 (p := p) (q := q)
  have hlpq_sq : legendreSym p (q : ℤ) * legendreSym p (q : ℤ) = 1 := by
    have hq_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using h0)
      have h1 := ((Fact.out : q.Prime).eq_one_or_self_of_dvd p hdvd).resolve_left (Fact.out : p.Prime).ne_one
      exact hpq h1
    rcases legendreSym.eq_one_or_neg_one p hq_ne with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hqr_mul : legendreSym q (p : ℤ) * legendreSym p (q : ℤ) =
      (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
    rw [hqr, mul_assoc, hlpq_sq, mul_one]
  have hqrC : (legendreSym q p : ℂ) * (legendreSym p q : ℂ) =
      ((-1 : ℤ) ^ (p / 2 * (q / 2)) : ℂ) := by
    have : ((legendreSym q p * legendreSym p q : ℤ) : ℂ) =
        (((-1 : ℤ) ^ (p / 2 * (q / 2)) : ℤ) : ℂ) := congrArg Int.cast hqr_mul
    simpa using this
  rw [mul_comm, hqrC]
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq_odd with ⟨k, rfl⟩; omega
  rcases hp_mod with hp1 | hp3 <;> rcases hq_mod with hq1 | hq3
  · rw [if_neg (by omega)]
    have hp2' : p / 2 = 2 * (p / 4) := by omega
    have hev : Even (p / 2 * (q / 2)) := ⟨(p / 4) * (q / 2), by rw [hp2']; ring⟩
    simp [hev.neg_one_pow]
  · rw [if_neg (by omega)]
    have hp2' : p / 2 = 2 * (p / 4) := by omega
    have hev : Even (p / 2 * (q / 2)) := ⟨(p / 4) * (q / 2), by rw [hp2']; ring⟩
    simp [hev.neg_one_pow]
  · rw [if_neg (by omega)]
    have hq2' : q / 2 = 2 * (q / 4) := by omega
    have hev : Even (p / 2 * (q / 2)) := ⟨(p / 2) * (q / 4), by rw [hq2']; ring⟩
    simp [hev.neg_one_pow]
  · rw [if_pos ⟨hp3, hq3⟩]
    have hodd_prod : Odd (p / 2 * (q / 2)) :=
      Odd.mul ⟨p / 4, by omega⟩ ⟨q / 4, by omega⟩
    simp [hodd_prod.neg_one_pow]

private lemma reciprocity_odd_prime_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ₁ : DirichletCharacter ℂ p} {χ₂ : DirichletCharacter ℂ 4}
    (hne1 : χ₁ ≠ 1) (hsq1 : χ₁ * χ₁ = 1) (hne2 : χ₂ ≠ 1) (hsq2 : χ₂ * χ₂ = 1) :
    χ₁ (4 : ZMod p) * χ₂ (p : ZMod 4) = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨_, hodd2, hval2⟩ := rootNumber_mod_four hne2 hsq2
  have h1 : χ₁ (4 : ZMod p) = 1 := by
    have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
    have h2u : IsUnit (2 : ZMod p) := isUnit_iff_ne_zero.mpr (by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      have := (Fact.out : p.Prime).two_le
      omega)
    rw [h4, map_pow]
    have hs := congrArg (fun φ => φ (2 : ZMod p)) hsq1
    rw [MulChar.mul_apply, MulChar.one_apply h2u, ← pow_two] at hs
    exact hs
  rw [h1, one_mul, hval2 p hp_odd]
  have hodd1 : χ₁.Odd ↔ p % 4 = 3 := by
    unfold DirichletCharacter.Odd
    rw [chi_eq_legendreSym_of_prime hp2 hne1 hsq1 (-1 : ZMod p)]
    have hleg : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1) :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1' | h3'
    · rw [h1']; simp [ZMod.χ₄]; norm_num
    · rw [h3']; simp [ZMod.χ₄]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
  rcases hmod with h1' | h3'
  · rw [if_pos h1', if_neg (fun h => by have := hodd1.mp h.1; omega)]
  · rw [if_neg (by omega), if_pos ⟨hodd1.mpr h3', hodd2⟩]

private lemma reciprocity_odd_prime_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ₁ : DirichletCharacter ℂ p} {χ₂ : DirichletCharacter ℂ 8}
    (hne1 : χ₁ ≠ 1) (hsq1 : χ₁ * χ₁ = 1) (hprim2 : χ₂.IsPrimitive) (hsq2 : χ₂ * χ₂ = 1) :
    χ₁ (8 : ZMod p) * χ₂ (p : ZMod 8) = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨_, hval2⟩ := rootNumber_mod_eight hprim2 hsq2
  have h1 : χ₁ (8 : ZMod p) = if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℂ) else -1 := by
    have h8 : (8 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) ^ 2 := by ring
    have h2u : IsUnit (2 : ZMod p) := isUnit_iff_ne_zero.mpr (by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      have := (Fact.out : p.Prime).two_le
      omega)
    have hχ2sq : χ₁ (2 : ZMod p) ^ 2 = 1 := by
      have hs := congrArg (fun φ => φ (2 : ZMod p)) hsq1
      rw [MulChar.mul_apply, MulChar.one_apply h2u, ← pow_two] at hs
      exact hs
    rw [h8, map_mul, map_pow, hχ2sq, mul_one, chi_eq_legendreSym_of_prime hp2 hne1 hsq1 (2 : ZMod p)]
    have hleg : legendreSym p ((2 : ZMod p).val : ℤ) = legendreSym p 2 :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight]
    have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
      rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1' | h3' | h5' | h7'
    · rw [h1']; simp [ZMod.χ₈]
    · rw [h3']; simp [ZMod.χ₈]
    · rw [h5']; simp [ZMod.χ₈]
    · rw [h7']; simp [ZMod.χ₈]
  rw [h1, hval2 p hp_odd, ← mul_assoc]
  have hsq_sign : (if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℂ) else -1) *
      (if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℂ) else -1) = 1 := by
    split_ifs <;> ring
  rw [hsq_sign, one_mul]
  have hodd1 : χ₁.Odd ↔ p % 4 = 3 := by
    unfold DirichletCharacter.Odd
    rw [chi_eq_legendreSym_of_prime hp2 hne1 hsq1 (-1 : ZMod p)]
    have hleg : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1) :=
      legendreSym_congr (by simp)
    rw [hleg, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
    rcases hmod with h1' | h3'
    · rw [h1']; simp [ZMod.χ₄]; norm_num
    · rw [h3']; simp [ZMod.χ₄]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
  by_cases ho2 : χ₂.Odd
  · rw [if_pos ho2]
    rcases hmod with h1' | h3'
    · rw [if_pos h1', if_neg (fun h => by have := hodd1.mp h.1; omega)]
    · rw [if_neg (by omega), if_pos ⟨hodd1.mpr h3', ho2⟩]
  · rw [if_neg ho2, if_neg (fun h => ho2 h.2)]

private lemma exists_coprime_split {N : ℕ} (hN : 1 < N) (hnotpp : ¬ IsPrimePow N) :
    ∃ A B : ℕ, 1 < A ∧ 1 < B ∧ A.Coprime B ∧ N = A * B := by
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hN0 : N ≠ 0 := by omega
  let k := N.factorization p
  have hk : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hN0 (Nat.minFac_dvd N)
  let A := p ^ k
  let B := N / A
  have hAdvd : A ∣ N := Nat.ordProj_dvd N p
  have hmul : A * B = N := Nat.mul_div_cancel' hAdvd
  have hA1 : 1 < A := one_lt_pow₀ hp.one_lt (by omega)
  have hB1 : 1 < B := by
    by_contra hle
    have hB0 : B ≠ 0 := by
      intro hb0; rw [hb0, mul_zero] at hmul; omega
    have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero hB0
    have hB_eq1 : B = 1 := by omega
    rw [hB_eq1, mul_one] at hmul
    apply hnotpp
    rw [← hmul]
    exact hp.isPrimePow.pow (by omega)
  have hcop : A.Coprime B := by
    rw [Nat.coprime_comm]
    have hnotdvd : ¬ p ∣ B := by
      intro hdvd
      have hdvd2 : p ^ (k + 1) ∣ N := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left A hdvd
      have hle := (hp.pow_dvd_iff_le_factorization hN0).mp hdvd2
      omega
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right k
  exact ⟨A, B, hA1, hB1, hcop, hmul.symm⟩

private lemma reciprocity_general :
    ∀ s : ℕ, ∀ M K : ℕ, M + K ≤ s →
      ∀ [NeZero M] [NeZero K] (_hcop : M.Coprime K)
        (χ₁ : DirichletCharacter ℂ M) (χ₂ : DirichletCharacter ℂ K),
        χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₂.IsPrimitive → χ₂ ≠ 1 → χ₂ * χ₂ = 1 →
        χ₁ (K : ZMod M) * χ₂ (M : ZMod K) = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
  intro s
  induction s with
  | zero =>
    intro M K hs _ _ _ _ _ _ _ _ _ _ _
    have : 0 < M := NeZero.pos M
    omega
  | succ s ih =>
    intro M K hs _ _ hcop χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2
    have hM3 : 3 ≤ M := OMA.R_arxiv_2611_12152_R1.three_le_of_nontrivial hne1
    have hK3 : 3 ≤ K := OMA.R_arxiv_2611_12152_R1.three_le_of_nontrivial hne2
    by_cases hMpp : IsPrimePow M
    · by_cases hKpp : IsPrimePow K
      · rw [isPrimePow_nat_iff] at hMpp hKpp
        rcases hMpp with ⟨p, k1, hp, hk1, rfl⟩
        rcases hKpp with ⟨q, k2, hq, hk2, rfl⟩
        by_cases hp2 : p = 2
        · subst hp2
          have hq2 : q ≠ 2 := by
            intro hq2; subst hq2
            have h2d : 2 ∣ Nat.gcd (2 ^ k1) (2 ^ k2) :=
              Nat.dvd_gcd (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
            rw [hcop.gcd_eq_one] at h2d
            omega
          have hk2_1 : k2 = 1 := odd_prime_pow_primitive_eq_one hq hq2 (by omega) hprim2 hsq2
          subst hk2_1
          have : Fact q.Prime := ⟨hq⟩
          rcases two_pow_primitive_le_three hprim1 hne1 hsq1 with rfl | rfl
          · revert χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2 hcop
            rw [pow_one, show (2 : ℕ) ^ 2 = 4 by rfl]
            intro χ₂ _ hne2 hsq2 χ₁ _ hne1 hsq1 _
            rw [Nat.cast_ofNat, mul_comm, reciprocity_odd_prime_four hq2 hne2 hsq2 hne1 hsq1]
            simp only [and_comm]
          · revert χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2 hcop
            rw [pow_one, show (2 : ℕ) ^ 3 = 8 by rfl]
            intro χ₂ _ hne2 hsq2 χ₁ hprim1 _ hsq1 _
            rw [Nat.cast_ofNat, mul_comm, reciprocity_odd_prime_eight hq2 hne2 hsq2 hprim1 hsq1]
            simp only [and_comm]
        · have hk1_1 : k1 = 1 := odd_prime_pow_primitive_eq_one hp hp2 (by omega) hprim1 hsq1
          subst hk1_1
          have : Fact p.Prime := ⟨hp⟩
          by_cases hq2 : q = 2
          · subst hq2
            rcases two_pow_primitive_le_three hprim2 hne2 hsq2 with rfl | rfl
            · revert χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2 hcop
              rw [pow_one, show (2 : ℕ) ^ 2 = 4 by rfl]
              intro χ₁ _ hne1 hsq1 χ₂ _ hne2 hsq2 _
              exact reciprocity_odd_prime_four hp2 hne1 hsq1 hne2 hsq2
            · revert χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2 hcop
              rw [pow_one, show (2 : ℕ) ^ 3 = 8 by rfl]
              intro χ₁ _ hne1 hsq1 χ₂ hprim2 _ hsq2 _
              exact reciprocity_odd_prime_eight hp2 hne1 hsq1 hprim2 hsq2
          · have hk2_1 : k2 = 1 := odd_prime_pow_primitive_eq_one hq hq2 (by omega) hprim2 hsq2
            subst hk2_1
            have : Fact q.Prime := ⟨hq⟩
            have hpq : p ≠ q := by
              intro heq; subst heq
              have := hcop.gcd_eq_one
              rw [pow_one, Nat.gcd_self] at this
              exact hp.ne_one this
            revert χ₁ χ₂ hprim1 hne1 hsq1 hprim2 hne2 hsq2 hcop
            rw [pow_one, pow_one]
            intro χ₁ _ hne1 hsq1 χ₂ _ hne2 hsq2 _
            exact reciprocity_prime_pair hp2 hq2 hpq hne1 hsq1 hne2 hsq2
      · obtain ⟨A, B, hA1, hB1, hcopAB, rfl⟩ := exists_coprime_split (by omega) hKpp
        have : NeZero A := ⟨by omega⟩
        have : NeZero B := ⟨by omega⟩
        let χ₂a : DirichletCharacter ℂ A := crtFactorLeft hcopAB χ₂
        let χ₂b : DirichletCharacter ℂ B := crtFactorRight hcopAB χ₂
        have hprim2a : χ₂a.IsPrimitive := (crtFactor_isPrimitive hcopAB hprim2).1
        have hprim2b : χ₂b.IsPrimitive := (crtFactor_isPrimitive hcopAB hprim2).2
        have hsq2a : χ₂a * χ₂a = 1 := (crtFactor_sq_one hcopAB hsq2).1
        have hsq2b : χ₂b * χ₂b = 1 := (crtFactor_sq_one hcopAB hsq2).2
        have hne2a : χ₂a ≠ 1 := fun h => by
          have := hprim2a; unfold DirichletCharacter.IsPrimitive at this
          rw [h, DirichletCharacter.conductor_one] at this; omega
        have hne2b : χ₂b ≠ 1 := fun h => by
          have := hprim2b; unfold DirichletCharacter.IsPrimitive at this
          rw [h, DirichletCharacter.conductor_one] at this; omega
        have hcopMA : M.Coprime A := hcop.coprime_dvd_right (dvd_mul_right A B)
        have hcopMB : M.Coprime B := hcop.coprime_dvd_right (dvd_mul_left B A)
        have h1 := ih M A (by nlinarith) hcopMA χ₁ χ₂a hprim1 hne1 hsq1 hprim2a hne2a hsq2a
        have h2 := ih M B (by nlinarith) hcopMB χ₁ χ₂b hprim1 hne1 hsq1 hprim2b hne2b hsq2b
        have hcast : χ₂ (M : ZMod (A * B)) = χ₂a (M : ZMod A) * χ₂b (M : ZMod B) := by
          have := crtFactor_apply_prod hcopAB χ₂ (M : ZMod (A * B))
          simpa using this
        have hodd_iff : χ₂.Odd ↔ Xor χ₂a.Odd χ₂b.Odd := odd_crt_iff hcopAB χ₂
        rw [Nat.cast_mul, map_mul, hcast]
        calc χ₁ (A : ZMod M) * χ₁ (B : ZMod M) * (χ₂a (M : ZMod A) * χ₂b (M : ZMod B))
            = (χ₁ (A : ZMod M) * χ₂a (M : ZMod A)) * (χ₁ (B : ZMod M) * χ₂b (M : ZMod B)) := by ring
          _ = (if χ₁.Odd ∧ χ₂a.Odd then -1 else 1) * (if χ₁.Odd ∧ χ₂b.Odd then -1 else 1) := by
                rw [h1, h2]
          _ = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
                rw [hodd_iff]
                by_cases h1o : χ₁.Odd <;> by_cases h2ao : χ₂a.Odd <;> by_cases h2bo : χ₂b.Odd <;>
                  simp [Xor, h1o, h2ao, h2bo]
    · obtain ⟨A, B, hA1, hB1, hcopAB, rfl⟩ := exists_coprime_split (by omega) hMpp
      have : NeZero A := ⟨by omega⟩
      have : NeZero B := ⟨by omega⟩
      let χ₁a : DirichletCharacter ℂ A := crtFactorLeft hcopAB χ₁
      let χ₁b : DirichletCharacter ℂ B := crtFactorRight hcopAB χ₁
      have hprim1a : χ₁a.IsPrimitive := (crtFactor_isPrimitive hcopAB hprim1).1
      have hprim1b : χ₁b.IsPrimitive := (crtFactor_isPrimitive hcopAB hprim1).2
      have hsq1a : χ₁a * χ₁a = 1 := (crtFactor_sq_one hcopAB hsq1).1
      have hsq1b : χ₁b * χ₁b = 1 := (crtFactor_sq_one hcopAB hsq1).2
      have hne1a : χ₁a ≠ 1 := fun h => by
        have := hprim1a; unfold DirichletCharacter.IsPrimitive at this
        rw [h, DirichletCharacter.conductor_one] at this; omega
      have hne1b : χ₁b ≠ 1 := fun h => by
        have := hprim1b; unfold DirichletCharacter.IsPrimitive at this
        rw [h, DirichletCharacter.conductor_one] at this; omega
      have hcopAK : A.Coprime K := hcop.coprime_dvd_left (dvd_mul_right A B)
      have hcopBK : B.Coprime K := hcop.coprime_dvd_left (dvd_mul_left B A)
      have h1 := ih A K (by nlinarith) hcopAK χ₁a χ₂ hprim1a hne1a hsq1a hprim2 hne2 hsq2
      have h2 := ih B K (by nlinarith) hcopBK χ₁b χ₂ hprim1b hne1b hsq1b hprim2 hne2 hsq2
      have hcast : χ₁ (K : ZMod (A * B)) = χ₁a (K : ZMod A) * χ₁b (K : ZMod B) := by
        have := crtFactor_apply_prod hcopAB χ₁ (K : ZMod (A * B))
        simpa using this
      have hodd_iff : χ₁.Odd ↔ Xor χ₁a.Odd χ₁b.Odd := odd_crt_iff hcopAB χ₁
      rw [Nat.cast_mul, map_mul, hcast]
      calc χ₁a (K : ZMod A) * χ₁b (K : ZMod B) * (χ₂ (A : ZMod K) * χ₂ (B : ZMod K))
          = (χ₁a (K : ZMod A) * χ₂ (A : ZMod K)) * (χ₁b (K : ZMod B) * χ₂ (B : ZMod K)) := by ring
        _ = (if χ₁a.Odd ∧ χ₂.Odd then -1 else 1) * (if χ₁b.Odd ∧ χ₂.Odd then -1 else 1) := by
              rw [h1, h2]
        _ = if χ₁.Odd ∧ χ₂.Odd then -1 else 1 := by
              rw [hodd_iff]
              by_cases h1ao : χ₁a.Odd <;> by_cases h1bo : χ₁b.Odd <;> by_cases h2o : χ₂.Odd <;>
                simp [Xor, h1ao, h1bo, h2o]

/-! ### Part 5: Main induction on `N` -/

private lemma rootNumber_eq_one_strong :
    ∀ s : ℕ, ∀ N : ℕ, N ≤ s → ∀ (hN : NeZero N),
      letI := hN
      ∀ χ : DirichletCharacter ℂ N,
        χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 →
        DirichletCharacter.rootNumber χ = 1 := by
  intro s
  induction s with
  | zero =>
    intro N hle hN
    have : 0 < N := NeZero.pos N
    omega
  | succ s ih =>
    intro N hle hN χ hprim hne hsq
    have := hN
    have hN3 : 3 ≤ N := OMA.R_arxiv_2611_12152_R1.three_le_of_nontrivial hne
    by_cases hpp : IsPrimePow N
    · rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hk, rfl⟩
      by_cases hp2 : p = 2
      · subst hp2
        rcases two_pow_primitive_le_three hprim hne hsq with rfl | rfl
        · revert hN χ hprim hne hsq
          rw [show (2 : ℕ) ^ 2 = 4 by rfl]
          intro _ χ _ hne hsq
          exact (rootNumber_mod_four hne hsq).1
        · revert hN χ hprim hne hsq
          rw [show (2 : ℕ) ^ 3 = 8 by rfl]
          intro _ χ hprim _ hsq
          exact (rootNumber_mod_eight hprim hsq).1
      · have hk1 : k = 1 := odd_prime_pow_primitive_eq_one hp hp2 (by omega) hprim hsq
        subst hk1
        have : Fact p.Prime := ⟨hp⟩
        revert hN χ hprim hne hsq
        rw [pow_one]
        intro _ χ hprim hne hsq
        exact rootNumber_of_odd_prime hp2 hprim hne hsq
    · obtain ⟨A, B, hA1, hB1, hcop, rfl⟩ := exists_coprime_split (by omega) hpp
      have : NeZero A := ⟨by omega⟩
      have : NeZero B := ⟨by omega⟩
      let χ₁ : DirichletCharacter ℂ A := crtFactorLeft hcop χ
      let χ₂ : DirichletCharacter ℂ B := crtFactorRight hcop χ
      have hprim1 : χ₁.IsPrimitive := (crtFactor_isPrimitive hcop hprim).1
      have hprim2 : χ₂.IsPrimitive := (crtFactor_isPrimitive hcop hprim).2
      have hsq1 : χ₁ * χ₁ = 1 := (crtFactor_sq_one hcop hsq).1
      have hsq2 : χ₂ * χ₂ = 1 := (crtFactor_sq_one hcop hsq).2
      have hne1 : χ₁ ≠ 1 := fun h => by
        have := hprim1; unfold DirichletCharacter.IsPrimitive at this
        rw [h, DirichletCharacter.conductor_one] at this; omega
      have hne2 : χ₂ ≠ 1 := fun h => by
        have := hprim2; unfold DirichletCharacter.IsPrimitive at this
        rw [h, DirichletCharacter.conductor_one] at this; omega
      have hrn1 := ih A (by nlinarith) inferInstance χ₁ hprim1 hne1 hsq1
      have hrn2 := ih B (by nlinarith) inferInstance χ₂ hprim2 hne2 hsq2
      have hrec := reciprocity_general (A + B) A B le_rfl hcop χ₁ χ₂
        hprim1 hne1 hsq1 hprim2 hne2 hsq2
      have hgs := gaussSum_crt_mul hcop χ
      change gaussSum χ ZMod.stdAddChar =
        χ₁ (B : ZMod A) * χ₂ (A : ZMod B) * gaussSum χ₁ ZMod.stdAddChar *
        gaussSum χ₂ ZMod.stdAddChar at hgs
      rw [hrec] at hgs
      have hI_comb :
          (if χ₁.Odd ∧ χ₂.Odd then (-1 : ℂ) else 1) *
          Complex.I ^ (if χ₁.Even then 0 else 1) *
          Complex.I ^ (if χ₂.Even then 0 else 1) =
          Complex.I ^ (if χ.Even then 0 else 1) := by
        have hodd_iff : χ.Odd ↔ Xor χ₁.Odd χ₂.Odd := odd_crt_iff hcop χ
        have h1e := odd_iff_not_even χ₁
        have h2e := odd_iff_not_even χ₂
        have he := odd_iff_not_even χ
        by_cases h1 : χ₁.Even <;> by_cases h2 : χ₂.Even
        · have h1no : ¬ χ₁.Odd := fun h => (h1e.mp h) h1
          have h2no : ¬ χ₂.Odd := fun h => (h2e.mp h) h2
          have hno : ¬ χ.Odd := by rw [hodd_iff]; simp [Xor, h1no, h2no]
          have hce : χ.Even := by_contra fun hn => hno (he.mpr hn)
          simp [h1, h2, h1no, hce]
        · have h1no : ¬ χ₁.Odd := fun h => (h1e.mp h) h1
          have h2o : χ₂.Odd := h2e.mpr h2
          have ho : χ.Odd := by rw [hodd_iff]; exact Or.inr ⟨h2o, h1no⟩
          have hnce : ¬ χ.Even := he.mp ho
          simp [h1, h2, h1no, hnce]
        · have h1o : χ₁.Odd := h1e.mpr h1
          have h2no : ¬ χ₂.Odd := fun h => (h2e.mp h) h2
          have ho : χ.Odd := by rw [hodd_iff]; exact Or.inl ⟨h1o, h2no⟩
          have hnce : ¬ χ.Even := he.mp ho
          simp [h1, h2, h2no, hnce]
        · have h1o : χ₁.Odd := h1e.mpr h1
          have h2o : χ₂.Odd := h2e.mpr h2
          have hno : ¬ χ.Odd := by rw [hodd_iff]; simp [Xor, h1o, h2o]
          have hce : χ.Even := by_contra fun hn => hno (he.mpr hn)
          simp [h1, h2, h1o, h2o, hce]
      have hgs1 : gaussSum χ₁ ZMod.stdAddChar =
          Complex.I ^ (if χ₁.Even then 0 else 1) * ((A : ℂ) ^ (1 / 2 : ℂ)) := by
        unfold DirichletCharacter.rootNumber at hrn1
        have hI1 : Complex.I ^ (if χ₁.Even then 0 else 1) ≠ 0 := by
          split_ifs <;> simp [Complex.I_ne_zero]
        have hA0 : ((A : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := cpow_half_ne_zero (by omega)
        field_simp [hI1, hA0] at hrn1
        exact hrn1
      have hgs2 : gaussSum χ₂ ZMod.stdAddChar =
          Complex.I ^ (if χ₂.Even then 0 else 1) * ((B : ℂ) ^ (1 / 2 : ℂ)) := by
        unfold DirichletCharacter.rootNumber at hrn2
        have hI2 : Complex.I ^ (if χ₂.Even then 0 else 1) ≠ 0 := by
          split_ifs <;> simp [Complex.I_ne_zero]
        have hB0 : ((B : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := cpow_half_ne_zero (by omega)
        field_simp [hI2, hB0] at hrn2
        exact hrn2
      unfold DirichletCharacter.rootNumber
      rw [hgs, hgs1, hgs2, cpow_half_mul A B]
      have hI : Complex.I ^ (if χ.Even then 0 else 1) ≠ 0 := by
        split_ifs <;> simp [Complex.I_ne_zero]
      have hA0 : ((A : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := cpow_half_ne_zero (by omega)
      have hB0 : ((B : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := cpow_half_ne_zero (by omega)
      have hnum : (if χ₁.Odd ∧ χ₂.Odd then (-1 : ℂ) else 1) *
          (Complex.I ^ (if χ₁.Even then 0 else 1) * ((A : ℂ) ^ (1 / 2 : ℂ))) *
          (Complex.I ^ (if χ₂.Even then 0 else 1) * ((B : ℂ) ^ (1 / 2 : ℂ))) =
          Complex.I ^ (if χ.Even then 0 else 1) *
            (((A : ℂ) ^ (1 / 2 : ℂ)) * ((B : ℂ) ^ (1 / 2 : ℂ))) := by
        calc _ = ((if χ₁.Odd ∧ χ₂.Odd then (-1 : ℂ) else 1) *
              Complex.I ^ (if χ₁.Even then 0 else 1) *
              Complex.I ^ (if χ₂.Even then 0 else 1)) *
              (((A : ℂ) ^ (1 / 2 : ℂ)) * ((B : ℂ) ^ (1 / 2 : ℂ))) := by ring
          _ = _ := by rw [hI_comb]
      rw [hnum]
      field_simp [hI, hA0, hB0]

private theorem target_proof :
    ∀ (N : ℕ) (hN : NeZero N),
      letI := hN
      ∀ χ : DirichletCharacter ℂ N,
        χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 →
        DirichletCharacter.rootNumber χ = 1 :=
  fun N hN χ hprim hne hsq => rootNumber_eq_one_strong N N le_rfl hN χ hprim hne hsq

end Arxiv261112152R1H1Proof

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1.H1 :=
  Arxiv261112152R1H1Proof.target_proof
